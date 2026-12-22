//! Staging, building and replaying a port on the selected worker.

pub mod fake;
pub mod ssh;

use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail, ensure};

use crate::doctor::WorkerFacts;
use crate::manifest::{Checked, Manifest, WorkerConfig, WorkerKind};
use crate::model::{CONTRACTS_FILE, ContractSet, Outcome, ScalarType};
use crate::scaffold;

/// A replay result using the shared behavior comparison type.
pub use crate::model::Outcome as PortOutcome;

/// Selects the build target and the verification it can establish.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuildMode {
    /// Build the complete verified harness.
    Proved,
    /// Build the fast harness for behavioral comparison.
    Unproved,
    /// Check matching functions in the port's development target.
    Trial {
        /// Function prefix passed to Rattle.
        only: String,
    },
}

/// Output of a single build attempt.
#[derive(Debug)]
pub struct BuildReport {
    /// Process exit status interpreted as build success or failure.
    pub success: bool,
    /// Captured build output.
    pub log: String,
    /// Rattle's open-goal diagnostics as printed by the build.
    pub open_goals: String,
    /// True only on successful full harness builds on real workers that passed the doctor checks.
    pub real_proved: bool,
    /// Identifies the staged workspace used to build the harness.
    pub build_id: String,
    /// Bazel checked-proof setting, when Bazel was used.
    pub checked: Option<Checked>,
    /// Rattle revision verified by the doctor checks before a proved build.
    pub revision: Option<String>,
    /// sha256 of the worker's `build/rattle`, read by the doctor checks before a proved build.
    pub compiler: Option<String>,
    /// Count and sha256 of the prechecked proofs a `checked = "take"` proved build trusted.
    pub prechecked: Option<String>,
}

/// A configured backend used by compare, prove and gate.
pub trait Toolchain {
    /// Takes a fresh snapshot of the generated `rattle/` workspace.
    fn stage(&self, workspace: &Path) -> Result<Box<dyn Staged>>;
}

/// An isolated staged workspace. A failed build or trial clears any replay target.
pub trait Staged {
    /// Builds the requested target and captures its diagnostics.
    fn build(&mut self, mode: BuildMode) -> Result<BuildReport>;

    /// Replays newline-free decimal case lines through the most recent runnable build.
    ///
    /// `result` supplies the result type, including whether decimal 0/1 denotes a bool.
    /// A crash or case timeout consumes that case and restarts before the next one.
    /// Transport errors and malformed harness responses abort the replay.
    fn run_cases(&self, lines: &[String], result: ScalarType) -> Result<Vec<PortOutcome>>;
}

/// Validates a resolved worker configuration and constructs its backend.
pub fn for_worker(config: &WorkerConfig) -> Result<Box<dyn Toolchain>> {
    config.validate()?;
    Ok(match config.kind {
        WorkerKind::Fake => Box::new(fake::Fake::new(config)?),
        WorkerKind::Local => Box::new(Local::new(config)?),
        WorkerKind::Ssh => Box::new(ssh::Ssh::new(config)?),
    })
}

/// An unavailable worker, transport failure or command deadline.
///
/// CLI callers can downcast to this error to return `crate::cli::EXIT_WORKER`.
#[derive(Debug)]
pub struct WorkerUnavailable(pub(crate) String);

impl std::fmt::Display for WorkerUnavailable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for WorkerUnavailable {}

const BAZEL_UNAVAILABLE: i32 = 125;
/// Bazel disk cache shared by every stage under a worker's workdir.
const DISK_CACHE: &str = "rattle-anything-disk-cache";
/// Parent of each project's `RATTLE_DEV_STATE`, where a `.dev` trial keeps AnTT's cache
/// between runs. No build reads it, so no verdict rests on it.
const DEV_STATE: &str = "rattle-anything-dev-state";
const PORT: &str = "port/src/lib.rt";
const GUARD: &str = "guard/src/lib.rt";
const HARNESS: &str = "harness/src/main.rs";

impl BuildMode {
    fn bazel_args(&self, checked: Checked) -> Result<(&'static str, Vec<String>)> {
        let (verb, target) = match self {
            Self::Proved => ("build", "//harness:harness"),
            Self::Unproved => ("build", "//harness:harness.fast"),
            Self::Trial { only } => {
                // Rattle names `module::function` as `module-function` (`antt_name`).
                ensure!(
                    !only.is_empty()
                        && !only.starts_with('-')
                        && only.bytes().all(|byte| {
                            byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-'
                        }),
                    "invalid trial function prefix {only:?}"
                );
                ("run", "//port:port.dev")
            }
        };
        let mut args = vec![
            "--lockfile_mode=off".into(),
            "--color=no".into(),
            "--curses=no".into(),
            "--define".into(),
            format!("checked={}", checked.as_str()),
            target.into(),
        ];
        if let Self::Trial { only } = self {
            args.extend(["--".into(), "--only".into(), only.clone()]);
        }
        Ok((verb, args))
    }

    fn binary(&self, output: &Path) -> Option<PathBuf> {
        let target = match self {
            Self::Proved => "harness",
            Self::Unproved => "harness.fast",
            Self::Trial { .. } => return None,
        };
        Some(output.join("bazel-bin/harness").join(target))
    }
}

impl BuildReport {
    fn new(
        output: &Output,
        mode: &BuildMode,
        id: &str,
        checked: Option<Checked>,
        facts: Option<WorkerFacts>,
    ) -> Self {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let log = if !stdout.is_empty() && !stdout.ends_with('\n') && !stderr.is_empty() {
            format!("{stdout}\n{stderr}")
        } else {
            format!("{stdout}{stderr}")
        };
        let success = output.status.success();
        let (revision, compiler, prechecked) = match facts {
            Some(facts) => (Some(facts.revision), Some(facts.compiler), facts.prechecked),
            None => (None, None, None),
        };
        Self {
            success,
            open_goals: if checked.is_some() {
                open_goals(&log)
            } else {
                String::new()
            },
            log,
            real_proved: success
                && checked.is_some()
                && revision.is_some()
                && *mode == BuildMode::Proved,
            build_id: id.to_owned(),
            checked,
            revision,
            compiler,
            prechecked,
        }
    }
}

/// Exit code of the SSH build script when Bazel exited 0 but left no harness binary behind.
const HARNESS_MISSING: i32 = 123;
/// Exit code of the SSH build script when the compiler differs from the one the checks found.
const COMPILER_CHANGED: i32 = 122;
/// Exit code of the SSH build script when the worker stopped a build at `build_timeout_s`.
const BUILD_DEADLINE: i32 = 124;
/// Bazel startup options of every build. Only the workspace's own `.bazelrc` is read, and it
/// imports the checked `user.bazelrc`; `~/.bazelrc`, `/etc/bazel.bazelrc` and `BAZELRC` (which
/// the backends unset) could otherwise select another compiler or Rattle.
const BAZEL_STARTUP: [&str; 2] = ["--nohome_rc", "--nosystem_rc"];
/// Starts the line in which a worker script explains an exit code of its own.
const WORKER_NOTE: &str = "rattle-anything worker:";

// A build that exits 0 has built what it was asked to, so a harness binary missing afterwards
// was lost by the worker or its configuration; it says nothing about the port, and must not
// demote proved clauses as a failed build would.
fn require_harness(success: bool, binary: Option<&Path>) -> Result<(), WorkerUnavailable> {
    match binary {
        Some(binary) if success && !is_executable(binary) => Err(WorkerUnavailable(format!(
            "the build exited 0 but left no harness binary at {}; nothing about the port was decided",
            binary.display()
        ))),
        _ => Ok(()),
    }
}

// After a proved build, `build/rattle` and each copy of it the build left in `output_base` must
// still have the sha256 the doctor checks found before it, as the SSH build script checks.
fn check_compiler(
    rattle_root: &Path,
    output_base: &Path,
    expected: &str,
) -> Result<(), WorkerUnavailable> {
    let mut files = vec![rattle_root.join("build/rattle")];
    let outputs = output_base.join("execroot/_main/bazel-out");
    for config in fs::read_dir(&outputs).into_iter().flatten().flatten() {
        for repository in ["rattle+", "rattle~"] {
            let copy = config
                .path()
                .join("bin/external")
                .join(repository)
                .join("rattle");
            if copy.is_file() {
                files.push(copy);
            }
        }
    }
    for file in files {
        let found = fs::read(&file).map_or_else(
            |_| "unreadable".to_owned(),
            |bytes| crate::manifest::sha256(&bytes),
        );
        if !found.eq_ignore_ascii_case(expected) {
            return Err(WorkerUnavailable(format!(
                "{} has sha256 {found}, not the {expected} the checks found before the build; nothing about the port was decided",
                file.display()
            )));
        }
    }
    Ok(())
}

// A worker script's own failure, told by its exit code and the line it printed to explain it.
fn worker_script_failure(status: ExitStatus, log: &str) -> Option<WorkerUnavailable> {
    let code = status.code()?;
    if ![HARNESS_MISSING, COMPILER_CHANGED, BUILD_DEADLINE].contains(&code) {
        return None;
    }
    let note = log
        .lines()
        .find_map(|line| line.strip_prefix(WORKER_NOTE))?;
    Some(WorkerUnavailable(format!(
        "{}; nothing about the port was decided",
        note.trim()
    )))
}

/// Bazel's exit code when a target failed to build, a proof that does not check included.
const BAZEL_BUILD_FAILED: i32 = 1;
/// Lines of the build log kept in a worker failure's message.
const FAILURE_LOG_LINES: usize = 20;

// Only a failed target says something about the port. Bazel's other exit codes (2 a bad
// command line, 8 interrupted, 33 out of memory, 34, 36 and 37 its environment or itself) and
// a missing input, such as a `build/rattle` that the bootstrap has not installed, are the
// worker's fault, so they must not demote proved clauses. `bazel run` exits with the trial's
// own code, so a trial is judged by the missing input alone.
fn worker_failure(mode: &BuildMode, status: ExitStatus, log: &str) -> Option<WorkerUnavailable> {
    if status.success() {
        return None;
    }
    let reason = if log.contains("missing input file") {
        "a build input is missing on the worker".to_owned()
    } else if matches!(mode, BuildMode::Trial { .. }) {
        return None;
    } else {
        match status.code() {
            Some(BAZEL_BUILD_FAILED) => return None,
            Some(code) => format!("Bazel exited {code}, which is not a failed target"),
            None => format!("Bazel was stopped ({status})"),
        }
    };
    let lines: Vec<_> = log.lines().collect();
    let tail = lines[lines.len().saturating_sub(FAILURE_LOG_LINES)..].join("\n");
    Some(WorkerUnavailable(format!(
        "{reason}; nothing about the port was decided:\n{tail}"
    )))
}

// Keeps each run of indented lines that holds a goal, so Rattle's givens and the facts printed
// before a goal stay with it, as do the hints after it.
fn open_goals(log: &str) -> String {
    let mut goals = String::new();
    let mut run = String::new();
    let mut has_goal = false;
    for line in log.lines().chain([""]) {
        let text = line.trim_start();
        if !text.is_empty() && line.len() > text.len() {
            let lower = text.to_ascii_lowercase();
            has_goal |= ["goal ", "open goal", "unproved goal", "unsolved goal"]
                .iter()
                .any(|marker| lower.starts_with(marker) || lower.contains(&format!(" {marker}")));
            run.push_str(line);
            run.push('\n');
            continue;
        }
        if has_goal {
            goals.push_str(&run);
        }
        run.clear();
        has_goal = false;
    }
    goals
}

/// The real backend for an already bootstrapped Rattle checkout on this machine.
pub struct Local {
    config: WorkerConfig,
}

impl Local {
    /// Validates the configuration for the local backend.
    pub fn new(config: &WorkerConfig) -> Result<Self> {
        config.validate()?;
        ensure!(config.kind == WorkerKind::Local, "expected a local worker");
        Ok(Self {
            config: config.clone(),
        })
    }
}

impl Toolchain for Local {
    fn stage(&self, workspace: &Path) -> Result<Box<dyn Staged>> {
        let root = self
            .config
            .rattle_root
            .as_deref()
            .context("local worker needs rattle_root")?;
        if !root.join("MODULE.bazel").is_file() {
            return Err(
                WorkerUnavailable(format!("Rattle module missing at {}", root.display())).into(),
            );
        }
        let workdir = self
            .config
            .workdir
            .clone()
            .unwrap_or_else(std::env::temp_dir);
        let unusable = |error: anyhow::Error| {
            WorkerUnavailable(format!(
                "cannot use the workdir {}: {error:#}",
                workdir.display()
            ))
        };
        let stage = TempDir::new_in(Some(&workdir)).map_err(unusable)?;
        snapshot(workspace, &stage.path.join("source"), root)?;
        let output = stage.path.join("build");
        fs::create_dir(&output)
            .with_context(|| format!("creating {}", output.display()))
            .map_err(unusable)?;
        let shared = self.config.workdir.is_none();
        let parent = stage.path.parent().expect("stage directory has a parent");
        let disk_cache = private_dir(&stage.path, parent, DISK_CACHE, shared).map_err(unusable)?;
        let dev_state = private_dir(&stage.path, parent, DEV_STATE, shared).map_err(unusable)?;
        let dev_state = private_dir(
            &stage.path,
            &dev_state,
            &format!("dev-{}", project_slug(workspace)),
            false,
        )
        .map_err(unusable)?;
        Ok(Box::new(LocalStage {
            stage,
            output,
            disk_cache,
            dev_state,
            timeout: Duration::from_secs(self.config.timeout_s),
            build_timeout: Duration::from_secs(self.config.build_timeout_s),
            config: self.config.clone(),
            binary: None,
        }))
    }
}

// The project's name as it may appear in a worker path: at most 48 of `[A-Za-z0-9._-]`.
pub(crate) fn project_slug(workspace: &Path) -> String {
    let project = if workspace.file_name().is_some_and(|name| name == "rattle") {
        workspace.parent().and_then(Path::file_name)
    } else {
        workspace.file_name()
    };
    let slug: String = project
        .unwrap_or_default()
        .to_string_lossy()
        .chars()
        .take(48)
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || matches!(ch, '.' | '_' | '-') {
                ch
            } else {
                '-'
            }
        })
        .collect();
    if slug.is_empty() {
        "project".to_owned()
    } else {
        slug
    }
}

// The disk cache and the trials' state sit beside the stage. Under the shared temporary
// directory their names carry the user id. Either way each must be a directory of ours that no
// one else can write, so another local user cannot plant action-cache entries that a proved
// build would reuse.
fn private_dir(stage: &Path, parent: &Path, name: &str, shared_parent: bool) -> Result<PathBuf> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
        let owner = fs::metadata(stage)?.uid();
        let cache = if shared_parent {
            parent.join(format!("{name}-{owner}"))
        } else {
            parent.join(name)
        };
        match fs::DirBuilder::new().mode(0o700).create(&cache) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => {
                return Err(error).with_context(|| format!("creating {}", cache.display()));
            }
        }
        let metadata = fs::symlink_metadata(&cache)
            .with_context(|| format!("inspecting {}", cache.display()))?;
        ensure!(
            metadata.is_dir()
                && metadata.uid() == owner
                && metadata.permissions().mode() & 0o022 == 0,
            "{} must be a directory you own that others cannot write",
            cache.display()
        );
        Ok(cache)
    }
    #[cfg(not(unix))]
    {
        let _ = (stage, shared_parent);
        Ok(parent.join(name))
    }
}

struct LocalStage {
    stage: TempDir,
    output: PathBuf,
    disk_cache: PathBuf,
    dev_state: PathBuf,
    timeout: Duration,
    build_timeout: Duration,
    config: WorkerConfig,
    binary: Option<PathBuf>,
}

impl Staged for LocalStage {
    fn build(&mut self, mode: BuildMode) -> Result<BuildReport> {
        self.binary = None;
        let facts = match mode {
            BuildMode::Proved => Some(crate::doctor::preflight(&self.config)?),
            _ => None,
        };
        let checked = self.config.checked;
        let (verb, args) = mode.bazel_args(checked)?;
        let mut command = Command::new("bazel");
        command
            .env_remove("BAZELRC")
            .arg("--batch")
            .args(BAZEL_STARTUP)
            .arg(format!(
                "--output_base={}/bazel-output",
                self.output.display()
            ))
            .arg(verb)
            .arg(format!("--disk_cache={}", self.disk_cache.display()))
            .arg(format!("--symlink_prefix={}/bazel-", self.output.display()))
            .args(args)
            .current_dir(self.stage.path.join("source"));
        if let BuildMode::Trial { .. } = mode {
            command.env("RATTLE_DEV_STATE", &self.dev_state);
        }
        let output = capture(&mut command, self.build_timeout, None)?;
        let report = BuildReport::new(&output, &mode, &self.stage.id, Some(checked), facts);
        if let Some(failure) = worker_failure(&mode, output.status, &report.log) {
            return Err(failure.into());
        }
        let binary = mode.binary(&self.output);
        require_harness(report.success, binary.as_deref())?;
        if let (true, Some(compiler)) = (report.success, &report.compiler) {
            let root = self
                .config
                .rattle_root
                .as_deref()
                .context("local worker needs rattle_root")?;
            check_compiler(root, &self.output.join("bazel-output"), compiler)?;
        }
        if report.success {
            self.binary = binary;
        }
        Ok(report)
    }

    fn run_cases(&self, lines: &[String], result: ScalarType) -> Result<Vec<PortOutcome>> {
        let binary = self
            .binary
            .as_ref()
            .context("build a runnable harness first")?;
        replay(
            || Command::new(binary),
            lines,
            result,
            case_timeout(self.timeout),
            Runtime::Local,
        )
    }
}

// A harness the build left behind must be a regular file this user may execute, as the
// SSH worker's `test -x` requires.
fn is_executable(path: &Path) -> bool {
    let Ok(metadata) = fs::metadata(path) else {
        return false;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        metadata.is_file() && metadata.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        metadata.is_file()
    }
}

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

fn nonce() -> String {
    let time = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let counter = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    format!("{time:x}-{:x}-{counter:x}", std::process::id())
}

struct TempDir {
    path: PathBuf,
    id: String,
}

impl TempDir {
    fn new_in(parent: Option<&Path>) -> Result<Self> {
        let parent = parent.map_or_else(std::env::temp_dir, Path::to_path_buf);
        let parent = parent
            .canonicalize()
            .with_context(|| format!("resolving {}", parent.display()))?;
        let id = format!("rattle-anything-{}", nonce());
        let path = parent.join(&id);
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder
            .create(&path)
            .with_context(|| format!("creating {}", path.display()))?;
        Ok(Self { path, id })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

// Generated files are staged only when they equal what `scaffold` renders for the project's
// manifest and contracts, so a hand-edited BUILD, MODULE or harness cannot reach a real build.
fn snapshot(workspace: &Path, destination: &Path, rattle_root: &Path) -> Result<Vec<PathBuf>> {
    let workspace = workspace_root(workspace)?;
    let generated = generated_files(&workspace)?;
    let mut paths: Vec<PathBuf> = generated
        .keys()
        .map(PathBuf::from)
        .chain([PathBuf::from(PORT)])
        .collect();
    for (directory, extension) in [
        ("port/src", "rt"),
        ("port/specs", "antt"),
        ("port/proofs", "antt"),
    ] {
        let relative = Path::new(directory);
        checked_tree(&workspace, relative, extension, &mut paths)?;
    }
    paths.sort();
    paths.dedup();
    let rattle_root = rattle_root.to_str().context("Rattle root is not UTF-8")?;
    for path in &paths {
        let mut bytes = read_workspace_file(&workspace, path)?;
        if let Some(expected) = path.to_str().and_then(|key| generated.get(key)) {
            ensure!(
                bytes == expected.as_bytes(),
                "{} differs from the generated workspace; run `rattle-anything scaffold --force`",
                path.display()
            );
        }
        if path == Path::new("MODULE.bazel") || path == Path::new(".bazelrc") {
            bytes = String::from_utf8(bytes)?
                .replace(scaffold::RATTLE_ROOT, rattle_root)
                .into_bytes();
        }
        let target = destination.join(path);
        fs::create_dir_all(target.parent().expect("snapshot file has a parent"))?;
        fs::write(&target, bytes).with_context(|| format!("writing {}", target.display()))?;
    }
    Ok(paths)
}

// Renders the files `scaffold` owns from the manifest and contracts beside the workspace.
fn generated_files(workspace: &Path) -> Result<BTreeMap<String, String>> {
    let project = workspace
        .parent()
        .context("the workspace has no project directory")?;
    let manifest = Manifest::load(project)?;
    let contracts = if project.join(CONTRACTS_FILE).exists() {
        ContractSet::load(project)?
    } else {
        ContractSet::default()
    };
    let mut files = scaffold::render(&manifest.func, &manifest.sig, &manifest.port, &contracts)?;
    files.retain(|path, _| !scaffold::is_user_owned(path));
    Ok(files)
}

fn workspace_root(workspace: &Path) -> Result<PathBuf> {
    ensure!(
        !workspace
            .components()
            .any(|component| component == Component::ParentDir),
        "workspace path must not contain '..': {}",
        workspace.display()
    );
    let metadata = fs::symlink_metadata(workspace)
        .with_context(|| format!("inspecting workspace {}", workspace.display()))?;
    ensure!(
        metadata.is_dir(),
        "workspace is not a directory: {}",
        workspace.display()
    );
    Ok(workspace.canonicalize()?)
}

fn read_workspace_file(workspace: &Path, relative: &Path) -> Result<Vec<u8>> {
    let mut path = workspace.to_owned();
    let mut components = relative.components().peekable();
    while let Some(component) = components.next() {
        let Component::Normal(part) = component else {
            bail!("invalid workspace path {}", relative.display());
        };
        path.push(part);
        let metadata = fs::symlink_metadata(&path)
            .with_context(|| format!("inspecting {}", path.display()))?;
        if components.peek().is_some() {
            ensure!(
                metadata.is_dir(),
                "not a regular workspace directory: {}",
                path.display()
            );
        } else {
            ensure!(
                metadata.is_file(),
                "not a regular workspace file: {}",
                path.display()
            );
        }
    }
    ensure!(
        path.canonicalize()?.starts_with(workspace),
        "file escaped the workspace: {}",
        path.display()
    );
    fs::read(&path).with_context(|| format!("reading {}", path.display()))
}

fn checked_tree(
    workspace: &Path,
    relative: &Path,
    extension: &str,
    paths: &mut Vec<PathBuf>,
) -> Result<()> {
    let path = workspace.join(relative);
    let metadata = match fs::symlink_metadata(&path) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error).with_context(|| format!("inspecting {}", path.display())),
    };
    ensure!(
        metadata.is_dir() && path.canonicalize()?.starts_with(workspace),
        "not a regular workspace directory: {}",
        path.display()
    );
    for entry in fs::read_dir(&path)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        let child = relative.join(entry.file_name());
        if kind.is_dir() {
            checked_tree(workspace, &child, extension, paths)?;
        } else {
            ensure!(
                kind.is_file(),
                "not a regular workspace file: {}",
                entry.path().display()
            );
            if child.extension().is_some_and(|value| value == extension) {
                paths.push(child);
            }
        }
    }
    Ok(())
}

/// Most bytes kept from one output stream of a build or other command.
const MAX_CAPTURED: u64 = 64 * 1024 * 1024;
/// Most bytes kept from a replayed harness's stderr.
const MAX_HARNESS_STDERR: u64 = 64 * 1024;

// Keeps the first `limit` bytes and reads the rest to EOF without storing it.
fn drain(stream: impl Read + Send + 'static, limit: u64) -> Receiver<io::Result<Vec<u8>>> {
    let (sender, receiver) = mpsc::channel();
    thread::spawn(move || {
        let mut output = Vec::new();
        let mut stream = stream;
        let result = (&mut stream)
            .take(limit)
            .read_to_end(&mut output)
            .and_then(|_| io::copy(&mut stream, &mut io::sink()))
            .map(|_| output);
        let _ = sender.send(result);
    });
    receiver
}

fn receive<T>(receiver: &Receiver<io::Result<T>>, deadline: Instant) -> Result<T> {
    match receiver.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
        Ok(result) => Ok(result?),
        Err(RecvTimeoutError::Timeout) => {
            Err(WorkerUnavailable("command pipes timed out".into()).into())
        }
        Err(error) => Err(error.into()),
    }
}

fn spawn(command: &mut Command) -> Result<Child> {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    command.spawn().map_err(|error| {
        WorkerUnavailable(format!(
            "starting {}: {error}",
            command.get_program().to_string_lossy()
        ))
        .into()
    })
}

fn stop(child: &mut Child) {
    #[cfg(unix)]
    {
        let _ = Command::new("/bin/kill")
            .args(["-KILL", "--", &format!("-{}", child.id())])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    let _ = child.kill();
    let _ = child.wait();
}

fn wait_until(child: &mut Child, deadline: Instant) -> io::Result<Option<ExitStatus>> {
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(Some(status));
        }
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Ok(None);
        }
        thread::sleep(remaining.min(Duration::from_millis(5)));
    }
}

pub(crate) fn capture(
    command: &mut Command,
    timeout: Duration,
    input: Option<Vec<u8>>,
) -> Result<Output> {
    let program = command.get_program().to_string_lossy().into_owned();
    command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        });
    let deadline = Instant::now() + timeout;
    let mut child = spawn(command)?;
    let stdout = drain(child.stdout.take().expect("piped stdout"), MAX_CAPTURED);
    let stderr = drain(child.stderr.take().expect("piped stderr"), MAX_CAPTURED);
    let writer = input.map(|bytes| {
        let mut stdin = child.stdin.take().expect("piped stdin");
        let (sender, receiver) = mpsc::channel();
        thread::spawn(move || {
            let result = stdin.write_all(&bytes);
            drop(stdin);
            let _ = sender.send(result);
        });
        receiver
    });
    let result = (|| {
        let status = wait_until(&mut child, deadline)?
            .ok_or_else(|| WorkerUnavailable(format!("{program} timed out after {timeout:?}")))?;
        if status.success()
            && let Some(writer) = &writer
        {
            receive(writer, deadline)?;
        }
        Ok(Output {
            status,
            stdout: receive(&stdout, deadline)?,
            stderr: receive(&stderr, deadline)?,
        })
    })();
    if result.is_err() {
        stop(&mut child);
    }
    result
}

#[derive(Clone, Copy)]
enum Runtime {
    Local,
    Ssh,
    Fake,
}

/// Most cases sent to a harness ahead of their answers. A harness answers one line at a time,
/// so this changes no case's outcome, but over ssh one round trip then carries many cases
/// instead of one: 65,536 lock-step cases at 75 ms took over an hour.
const REPLAY_WINDOW: usize = 1024;

struct Harness {
    child: Child,
    // Lines for the writer thread, which never blocks this one on a full pipe.
    input: Option<mpsc::Sender<String>>,
    lines: Receiver<io::Result<String>>,
    stderr: Receiver<io::Result<Vec<u8>>>,
}

impl Harness {
    fn start(mut command: Command) -> Result<Self> {
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = spawn(&mut command)?;
        let stdin = child.stdin.take().expect("piped stdin");
        let stdout = child.stdout.take().expect("piped stdout");
        let stderr = drain(
            child.stderr.take().expect("piped stderr"),
            MAX_HARNESS_STDERR,
        );
        let (input, pending) = mpsc::channel::<String>();
        thread::spawn(move || {
            // Writes what is queued in one go. A harness that stopped reading ends this
            // thread; the reader sees it stop, and the outcome comes from there.
            let mut stdin = io::BufWriter::new(stdin);
            while let Ok(line) = pending.recv() {
                let mut ok = stdin.write_all(line.as_bytes()).is_ok();
                while let (true, Ok(line)) = (ok, pending.try_recv()) {
                    ok = stdin.write_all(line.as_bytes()).is_ok();
                }
                if !ok || stdin.flush().is_err() {
                    break;
                }
            }
        });
        let (sender, lines) = mpsc::sync_channel(REPLAY_WINDOW);
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            loop {
                let mut line = String::new();
                match reader.read_line(&mut line) {
                    Ok(0) => break,
                    Ok(_) if sender.send(Ok(line)).is_ok() => {}
                    Ok(_) => break,
                    Err(error) => {
                        let _ = sender.send(Err(error));
                        break;
                    }
                }
            }
        });
        Ok(Self {
            child,
            input: Some(input),
            lines,
            stderr,
        })
    }

    // Queues one case. A harness that has stopped is noticed when its answer is awaited.
    fn send(&mut self, line: &str) {
        if let Some(input) = &self.input
            && input.send(format!("{line}\n")).is_err()
        {
            self.input = None;
        }
    }

    // Awaits the answer to the oldest case sent and not yet answered, until `deadline`.
    fn receive(
        &mut self,
        result: ScalarType,
        deadline: Instant,
        runtime: Runtime,
    ) -> Result<Outcome> {
        match self
            .lines
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
        {
            Ok(Ok(response)) => decode_response(&response, result),
            Ok(Err(error)) => Err(error).context("reading harness response"),
            Err(RecvTimeoutError::Timeout) => Ok(Outcome::Timeout),
            Err(RecvTimeoutError::Disconnected) => self.stopped(deadline, runtime),
        }
    }

    fn stopped(&mut self, deadline: Instant, runtime: Runtime) -> Result<Outcome> {
        let Some(status) = wait_until(&mut self.child, deadline)? else {
            return Ok(Outcome::Timeout);
        };
        let stderr = receive(&self.stderr, deadline)?;
        let stderr = String::from_utf8_lossy(&stderr);
        let code = status.code();
        #[cfg(unix)]
        let signal = {
            use std::os::unix::process::ExitStatusExt;
            status.signal()
        };
        #[cfg(not(unix))]
        let signal = None;
        // Only the ways a port itself stops count as its outcome: on Rattle a panic is SIGILL
        // and a runtime overflow (stack, type depth or size, table space) SIGTRAP; the fake's
        // panic exits 101 and its stack overflow aborts with Rust's message. SIGBUS, SIGFPE
        // and SIGSEGV are a crash, which an unproved build may have on undefined behavior and
        // which matches nothing. Anything else, such as SIGKILL or a missing stage, is not an
        // answer from the port. Locally the signal itself is seen, so an ordinary exit 132 or
        // 133 is not one; through the SSH shell a signal arrives as 128 + signal and cannot be
        // told from such an exit, which the core-only port and generated harness have no way
        // to make.
        let outcome = match runtime {
            Runtime::Ssh => match code {
                Some(255) => {
                    return Err(WorkerUnavailable(format!(
                        "SSH connection lost: {}",
                        stderr.trim()
                    ))
                    .into());
                }
                // `CHECK_STAGED` in ssh.rs exits 125 when the stage directory is gone.
                Some(125) => {
                    return Err(WorkerUnavailable(format!(
                        "the staged workspace is gone: {}",
                        stderr.trim()
                    ))
                    .into());
                }
                Some(124) => Some(Outcome::Timeout),
                Some(132) => Some(Outcome::Abort),
                Some(133) => Some(Outcome::Overflow),
                Some(code @ (135 | 136 | 139)) => Some(Outcome::Crash(code - 128)),
                _ => None,
            },
            Runtime::Local => match signal {
                Some(4) => Some(Outcome::Abort),
                Some(5) => Some(Outcome::Overflow),
                Some(signal @ (7 | 8 | 11)) => Some(Outcome::Crash(signal)),
                _ => None,
            },
            Runtime::Fake => match (signal, code) {
                (_, Some(101)) => Some(Outcome::Abort),
                (Some(signal @ (7 | 8 | 11)), _) => Some(Outcome::Crash(signal)),
                (Some(6), _) if stderr.contains("has overflowed its stack") => {
                    Some(Outcome::Overflow)
                }
                _ => None,
            },
        };
        outcome.with_context(|| {
            format!(
                "harness ended without a response ({status}): {}",
                stderr.trim()
            )
        })
    }
}

impl Drop for Harness {
    fn drop(&mut self) {
        stop(&mut self.child);
    }
}

// Lines follow `model::wire_args` and `Outcome::from_wire_line`: decimals and `true`/`false`.
fn decode_response(response: &str, result: ScalarType) -> Result<Outcome> {
    ensure!(response.ends_with('\n'), "unterminated harness response");
    Outcome::from_wire_line(response, result)
}

/// Longest a port may take to answer one replayed case, whatever the worker's `timeout_s`.
pub(crate) const CASE_TIMEOUT: Duration = Duration::from_secs(10);

/// The per-case deadline for a worker whose invocation timeout is `timeout`.
pub(crate) fn case_timeout(timeout: Duration) -> Duration {
    timeout.min(CASE_TIMEOUT)
}

fn replay(
    command: impl Fn() -> Command,
    lines: &[String],
    result: ScalarType,
    timeout: Duration,
    runtime: Runtime,
) -> Result<Vec<Outcome>> {
    for line in lines {
        let tokens: Vec<_> = line.split(' ').collect();
        ensure!(
            (1..=3).contains(&tokens.len())
                && tokens.iter().all(|token| {
                    matches!(*token, "true" | "false")
                        || (!token.is_empty()
                            && token.len() <= 20
                            && token.bytes().all(|byte| byte.is_ascii_digit())
                            && token.parse::<u64>().is_ok())
                }),
            "invalid harness input {line:?}"
        );
    }
    let mut outcomes = Vec::with_capacity(lines.len());
    // A harness answers until a case stops it; cases sent after that one go to a new harness.
    while outcomes.len() < lines.len() {
        let mut harness = Harness::start(command())?;
        let mut sent = VecDeque::new();
        let mut next_line = outcomes.len();
        let mut answered = Instant::now();
        loop {
            while next_line < lines.len() && sent.len() < REPLAY_WINDOW {
                harness.send(&lines[next_line]);
                sent.push_back(Instant::now());
                next_line += 1;
            }
            // A case's time starts when the harness can read it: once it was sent and the case
            // before it was answered, as when cases went one at a time.
            let start = sent.pop_front().expect("a case in flight").max(answered);
            let index = outcomes.len();
            let outcome = harness
                .receive(result, start + timeout, runtime)
                .with_context(|| format!("replaying case {}", index + 1))?;
            answered = Instant::now();
            outcomes.push(outcome);
            if outcomes.len() == lines.len()
                || matches!(
                    outcome,
                    Outcome::Abort | Outcome::Overflow | Outcome::Timeout | Outcome::Crash(_)
                )
            {
                break;
            }
        }
    }
    Ok(outcomes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{Value, wire_args};

    fn facts() -> WorkerFacts {
        WorkerFacts {
            revision: "0".repeat(40),
            compiler: "1".repeat(64),
            prechecked: None,
        }
    }

    #[cfg(unix)]
    #[test]
    fn boolean_protocol_matches_the_model_wire_format() {
        assert_eq!(
            decode_response("ok true\n", ScalarType::Bool).unwrap(),
            Outcome::Ok(Value::Bool(true))
        );
        assert_eq!(
            decode_response("ok false\n", ScalarType::Bool).unwrap(),
            Outcome::Ok(Value::Bool(false))
        );
        for line in ["ok 1\n", "ok true", "ok\n", "skip true\n"] {
            assert!(decode_response(line, ScalarType::Bool).is_err(), "{line:?}");
        }
        let echo = || {
            let mut command = Command::new("sh");
            command.args(["-c", "while read -r x f; do echo \"ok $f\"; done"]);
            command
        };
        let lines = [wire_args(&[Value::UInt(42), Value::Bool(true)])];
        assert_eq!(
            replay(
                echo,
                &lines,
                ScalarType::Bool,
                Duration::from_secs(5),
                Runtime::Local
            )
            .unwrap(),
            [Outcome::Ok(Value::Bool(true))]
        );
        assert!(
            replay(
                echo,
                &["1 yes".into()],
                ScalarType::Bool,
                Duration::from_secs(5),
                Runtime::Local
            )
            .is_err()
        );
    }

    #[test]
    fn replayed_cases_get_a_short_deadline() {
        assert_eq!(case_timeout(Duration::from_secs(300)), CASE_TIMEOUT);
        assert_eq!(
            case_timeout(Duration::from_millis(400)),
            Duration::from_millis(400)
        );
    }

    #[cfg(unix)]
    #[test]
    fn reuses_a_live_harness_and_restarts_after_signals_and_timeout() {
        let script = r#"
count=0
while IFS= read -r input; do
    case "$input" in
        1) kill -ILL "$$";;
        2) kill -TRAP "$$";;
        3) sleep 5;;
    esac
    count=$((count + 1))
    printf 'ok %s\n' "$count"
done"#;
        let launch = || {
            let mut command = Command::new("sh");
            command.args(["-c", script]);
            command
        };
        let cases = ["0", "0", "1", "0", "2", "0", "3", "0"].map(str::to_owned);
        assert_eq!(
            replay(
                launch,
                &cases,
                ScalarType::U8,
                Duration::from_millis(400),
                Runtime::Local
            )
            .unwrap(),
            [
                Outcome::Ok(Value::UInt(1)),
                Outcome::Ok(Value::UInt(2)),
                Outcome::Abort,
                Outcome::Ok(Value::UInt(1)),
                Outcome::Overflow,
                Outcome::Ok(Value::UInt(1)),
                Outcome::Timeout,
                Outcome::Ok(Value::UInt(1)),
            ],
        );
    }

    // A harness that reads 300 cases before answering any only works if they are sent
    // without waiting for answers; one at a time, the first case would time out.
    #[cfg(unix)]
    #[test]
    fn cases_are_sent_ahead_of_their_answers_and_answered_in_order() {
        let script = r#"
i=0
while test "$i" -lt 300 && IFS= read -r input; do
    eval "case_$i=\$input"
    i=$((i + 1))
done
j=0
while test "$j" -lt "$i"; do
    eval "printf 'ok %s\n' \"\$case_$j\""
    j=$((j + 1))
done
while IFS= read -r input; do printf 'ok %s\n' "$input"; done"#;
        let launch = || {
            let mut command = Command::new("sh");
            command.args(["-c", script]);
            command
        };
        let lines: Vec<String> = (0..700).map(|n| (n % 256).to_string()).collect();
        let outcomes = replay(
            launch,
            &lines,
            ScalarType::U8,
            Duration::from_secs(5),
            Runtime::Local,
        )
        .unwrap();
        let expected: Vec<Outcome> = (0..700)
            .map(|n| Outcome::Ok(Value::UInt(n % 256)))
            .collect();
        assert_eq!(outcomes, expected);
    }

    #[cfg(unix)]
    #[test]
    fn the_disk_cache_must_be_private_to_the_user() {
        use std::os::unix::fs::PermissionsExt;
        let temp = tempfile::tempdir().unwrap();
        let stage = temp.path().join("stage");
        fs::create_dir(&stage).unwrap();
        let disk_cache = |shared| private_dir(&stage, temp.path(), DISK_CACHE, shared);
        let cache = disk_cache(true).unwrap();
        assert!(
            cache
                .file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with("rattle-anything-disk-cache-")
        );
        assert_eq!(
            fs::metadata(&cache).unwrap().permissions().mode() & 0o777,
            0o700
        );
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o777)).unwrap();
        assert!(disk_cache(true).is_err());
        let shared = temp.path().join(DISK_CACHE);
        fs::create_dir(&shared).unwrap();
        fs::set_permissions(&shared, fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(disk_cache(false).unwrap(), shared);
        // Each project's trial state is private too.
        let state = private_dir(&stage, &shared, "dev-max", false).unwrap();
        assert_eq!(
            fs::metadata(&state).unwrap().permissions().mode() & 0o777,
            0o700
        );
    }

    #[test]
    fn drain_keeps_only_the_first_bytes() {
        // Distinct head and tail, so keeping the last bytes instead would fail.
        let stream = io::repeat(b'h')
            .take(100)
            .chain(io::repeat(b't').take(10_000));
        let output = drain(stream, 100).recv().unwrap().unwrap();
        assert_eq!(output, vec![b'h'; 100]);
        let output = drain(
            io::repeat(b'h').take(60).chain(io::repeat(b't').take(80)),
            100,
        )
        .recv()
        .unwrap()
        .unwrap();
        assert_eq!(output, [vec![b'h'; 60], vec![b't'; 40]].concat());
    }

    #[cfg(unix)]
    #[test]
    fn only_port_failures_count_as_abort_or_overflow() {
        let run = |script: &str, runtime: Runtime| {
            let script = script.to_owned();
            replay(
                move || {
                    let mut command = Command::new("sh");
                    command.args(["-c", &script]);
                    command
                },
                &["1".to_owned()],
                ScalarType::U8,
                Duration::from_secs(5),
                runtime,
            )
        };
        let error =
            |script: &str, runtime: Runtime| format!("{:#}", run(script, runtime).unwrap_err());
        assert_eq!(
            run("read -r x; kill -ILL $$", Runtime::Local).unwrap(),
            [Outcome::Abort]
        );
        assert!(error("read -r x; kill -KILL $$", Runtime::Local).contains("without a response"));
        assert_eq!(
            run("read -r x; kill -SEGV $$", Runtime::Local).unwrap(),
            [Outcome::Crash(11)]
        );
        assert_eq!(
            run("read -r x; kill -FPE $$", Runtime::Local).unwrap(),
            [Outcome::Crash(8)]
        );
        assert_eq!(
            run("read -r x; exit 139", Runtime::Ssh).unwrap(),
            [Outcome::Crash(11)]
        );
        assert!(error("read -r x; kill -TERM $$", Runtime::Local).contains("without a response"));
        assert!(error("read -r x; exit 1", Runtime::Local).contains("without a response"));
        // Locally only the signal counts, not an exit code that looks like one.
        assert!(error("read -r x; exit 132", Runtime::Local).contains("without a response"));
        assert!(error("read -r x; exit 133", Runtime::Local).contains("without a response"));
        assert_eq!(
            run("read -r x; exit 132", Runtime::Ssh).unwrap(),
            [Outcome::Abort]
        );
        assert_eq!(
            run("read -r x; exit 133", Runtime::Ssh).unwrap(),
            [Outcome::Overflow]
        );
        let gone = run("read -r x; exit 125", Runtime::Ssh).unwrap_err();
        assert!(
            gone.chain().any(|cause| cause.is::<WorkerUnavailable>()),
            "{gone:#}"
        );
        assert!(error("read -r x; exit 137", Runtime::Ssh).contains("without a response"));
        assert_eq!(
            run("read -r x; exit 101", Runtime::Fake).unwrap(),
            [Outcome::Abort]
        );
        assert_eq!(
            run(
                "read -r x; echo \"thread 'main' has overflowed its stack\" >&2; kill -ABRT $$",
                Runtime::Fake
            )
            .unwrap(),
            [Outcome::Overflow]
        );
        assert!(error("read -r x; kill -ABRT $$", Runtime::Fake).contains("without a response"));
    }

    #[cfg(unix)]
    #[test]
    fn only_a_failed_target_is_the_ports_failure() {
        use std::os::unix::process::ExitStatusExt;
        let exit = |code: i32| ExitStatus::from_raw(code << 8);
        let trial = BuildMode::Trial { only: "max".into() };
        assert!(worker_failure(&BuildMode::Proved, exit(0), "").is_none());
        assert!(worker_failure(&BuildMode::Proved, exit(1), "ERROR: goal open").is_none());
        for code in [2, 8, 33, 34, 36, 37] {
            let failure = worker_failure(&BuildMode::Proved, exit(code), "log").unwrap();
            assert!(
                failure.0.contains(&format!("Bazel exited {code}")),
                "{failure}"
            );
            assert!(worker_failure(&BuildMode::Unproved, exit(code), "log").is_some());
            assert!(worker_failure(&trial, exit(code), "log").is_none());
        }
        assert!(worker_failure(&BuildMode::Proved, ExitStatus::from_raw(9), "").is_some());
        let missing = "ERROR: Executing genrule @@rattle+//:bootstrapped failed: missing input file '@@rattle+//:build/rattle'";
        for mode in [BuildMode::Proved, trial] {
            let failure = worker_failure(&mode, exit(1), missing).unwrap();
            assert!(failure.0.contains("build/rattle"), "{failure}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn failed_build_collects_open_goals() {
        use std::os::unix::process::ExitStatusExt;
        let output = Output {
            status: ExitStatus::from_raw(1 << 8),
            stdout: Vec::new(),
            stderr: b"INFO: building\n  goal returns, line 2 : result is bounded\n    where a = args.a\nERROR: Build failed\n".to_vec(),
        };
        let report = BuildReport::new(
            &output,
            &BuildMode::Proved,
            "build",
            Some(Checked::Off),
            Some(facts()),
        );
        assert_eq!(
            report.open_goals,
            "  goal returns, line 2 : result is bounded\n    where a = args.a\n"
        );
        let output = Output {
            status: ExitStatus::from_raw(1 << 8),
            stdout: Vec::new(),
            stderr: "error: `f` has goals\n    given x : ℕ\n     x≢0 : x ≢ 0\n    goal f-returns, line 3 : x ≡ 1\n      -- the guard passed\n\nINFO: done\n    unrelated detail\n".as_bytes().to_vec(),
        };
        let report = BuildReport::new(
            &output,
            &BuildMode::Proved,
            "build",
            Some(Checked::Off),
            Some(facts()),
        );
        assert_eq!(
            report.open_goals,
            "    given x : ℕ\n     x≢0 : x ≢ 0\n    goal f-returns, line 3 : x ≡ 1\n      -- the guard passed\n"
        );
        assert!(!report.real_proved && !report.success);
    }

    #[cfg(unix)]
    #[test]
    fn a_harness_must_be_an_executable_regular_file() {
        use std::os::unix::fs::PermissionsExt;
        let temp = tempfile::tempdir().unwrap();
        let harness = temp.path().join("harness");
        assert!(!is_executable(&harness));
        fs::write(&harness, "not a program").unwrap();
        fs::set_permissions(&harness, fs::Permissions::from_mode(0o644)).unwrap();
        assert!(!is_executable(&harness));
        fs::set_permissions(&harness, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(is_executable(&harness));
        assert!(!is_executable(temp.path()));
    }

    #[cfg(unix)]
    #[test]
    fn a_missing_harness_after_a_build_is_the_workers_failure() {
        use std::os::unix::fs::PermissionsExt;
        use std::os::unix::process::ExitStatusExt;
        let temp = tempfile::tempdir().unwrap();
        let harness = temp.path().join("harness");
        assert!(require_harness(false, Some(&harness)).is_ok());
        assert!(require_harness(true, None).is_ok());
        let error = require_harness(true, Some(&harness)).unwrap_err();
        assert!(error.0.contains("no harness binary"), "{error}");
        fs::write(&harness, "program").unwrap();
        fs::set_permissions(&harness, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(require_harness(true, Some(&harness)).is_ok());

        let exit = |code: i32| ExitStatus::from_raw(code << 8);
        let note = "INFO: Build completed\nrattle-anything worker: the build left nothing\n";
        let failure = worker_script_failure(exit(HARNESS_MISSING), note).unwrap();
        assert!(
            failure.0.starts_with("the build left nothing;"),
            "{failure}"
        );
        // Without the note, or with another code, the exit is Bazel's or the port's own.
        assert!(worker_script_failure(exit(HARNESS_MISSING), "INFO: done\n").is_none());
        assert!(worker_script_failure(exit(1), note).is_none());
    }

    #[test]
    fn the_compiler_and_its_copies_must_keep_their_sha256() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("rattle");
        fs::create_dir_all(root.join("build")).unwrap();
        fs::write(root.join("build/rattle"), "compiler").unwrap();
        let base = temp.path().join("bazel-output");
        let expected = crate::manifest::sha256(b"compiler");
        assert!(check_compiler(&root, &base, &expected).is_ok());
        assert!(check_compiler(&root, &base, &expected.to_ascii_uppercase()).is_ok());
        let copy = base.join("execroot/_main/bazel-out/k8-opt-exec/bin/external/rattle+");
        fs::create_dir_all(&copy).unwrap();
        fs::write(copy.join("rattle"), "compiler").unwrap();
        assert!(check_compiler(&root, &base, &expected).is_ok());
        fs::write(copy.join("rattle"), "another compiler").unwrap();
        let error = check_compiler(&root, &base, &expected).unwrap_err();
        assert!(error.0.contains("rattle+/rattle has sha256"), "{error}");
        fs::write(copy.join("rattle"), "compiler").unwrap();
        fs::write(root.join("build/rattle"), "changed").unwrap();
        assert!(check_compiler(&root, &base, &expected).is_err());
        fs::remove_file(root.join("build/rattle")).unwrap();
        let error = check_compiler(&root, &base, &expected).unwrap_err();
        assert!(error.0.contains("unreadable"), "{error}");
    }

    #[cfg(unix)]
    #[test]
    fn a_proved_build_needs_a_revision_and_its_binary() {
        use std::os::unix::process::ExitStatusExt;
        let output = Output {
            status: ExitStatus::from_raw(0),
            stdout: Vec::new(),
            stderr: Vec::new(),
        };
        let report = |facts: Option<WorkerFacts>| {
            BuildReport::new(
                &output,
                &BuildMode::Proved,
                "build",
                Some(Checked::Off),
                facts,
            )
        };
        assert!(!report(None).real_proved);
        let built = report(Some(facts()));
        assert!(built.real_proved);
        assert_eq!(built.compiler.as_deref(), Some("1".repeat(64).as_str()));
        assert!(built.real_proved && built.success);
    }
}
