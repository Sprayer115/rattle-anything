//! Proved and trial builds, open-goal parsing, and verified clause promotion.

use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde::Serialize;

use crate::cli::{EXIT_FAIL, EXIT_PASS, EXIT_USAGE, EXIT_WORKER, Global, ProveArgs};
use crate::contract;
use crate::infer::{Pinning, accepted_summary};
use crate::manifest::{Checked, Manifest, WorkerKind, load_worker, sha256};
use crate::model::{
    CASES_FILE, CONTRACTS_FILE, ClauseStatus, ContractSet, ProvedBuild, read_cases,
};
use crate::report::{BUILT, NOT_PROVED, SIMULATED, TRIAL, Verification};
use crate::scaffold::WORKSPACE_DIR;
use crate::toolchain::{self, BuildMode, Toolchain, WorkerUnavailable};

/// One open proof goal parsed from a Rattle build log.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OpenGoal {
    /// Trimmed header line identifying the open goal.
    pub header: String,
    /// Goal identifier extracted from the header, when present.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    /// Indented lines printed before the header in the same diagnostic: Rattle's givens and
    /// the facts known at this goal.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub context: Vec<String>,
    /// Indented diagnostic lines printed beneath the header, such as Rattle's hints.
    pub details: Vec<String>,
}

/// Summary of a `prove` run for human and JSON output.
#[derive(Debug, Clone, Serialize)]
pub struct ProveReport {
    /// Human-readable worker description.
    pub worker: String,
    /// Verification outcome of this invocation.
    pub verification: Verification,
    /// Bazel checked-proof setting, when a real worker ran.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub checked: Option<Checked>,
    /// sha256 of the worker's `build/rattle`, for a proved build that passed the doctor checks.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compiler: Option<String>,
    /// Prefix filter when invoked with `--only` (trial mode).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub only: Option<String>,
    /// Whether the underlying build exited successfully.
    pub build_ok: bool,
    /// Number of clauses marked `proved` by this run (always 0 for fake and trial builds).
    pub proved_clauses: usize,
    /// Accepted and proved clauses as `KIND { TEXT }`; proved ones are marked `[proved]` when
    /// this run proved them, else `[proved by an earlier build]`.
    pub clauses: Vec<String>,
    /// Pinning of the accepted clauses over the recorded `ok` cases, when they can be read.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pinning: Option<Pinning>,
    /// Open goals extracted from the build log.
    pub open_goals: Vec<OpenGoal>,
    /// Raw build log, included when the build failed.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub log: String,
    /// Required honesty notices.
    pub honesty: Vec<&'static str>,
}

impl ProveReport {
    /// Writes a human-readable or JSON report followed by a trailing newline.
    pub fn write(&self, mut writer: impl Write, json: bool) -> io::Result<()> {
        if json {
            serde_json::to_writer(&mut writer, self)?;
            return writeln!(writer);
        }

        writeln!(writer, "{}", self.worker)?;
        if let Some(only) = &self.only {
            writeln!(writer, "trial: {only}")?;
        }
        writeln!(writer, "verification: {}", self.verification)?;
        if let Some(checked) = self.checked {
            writeln!(writer, "checked: {}", checked.as_str())?;
        }
        if let Some(compiler) = &self.compiler {
            writeln!(writer, "compiler: build/rattle sha256 {compiler}")?;
        }
        if self.verification == Verification::Proved {
            writeln!(writer, "proved clauses: {}", self.proved_clauses)?;
        }
        if !self.clauses.is_empty() {
            writeln!(writer, "accepted clauses ({}):", self.clauses.len())?;
            for clause in &self.clauses {
                writeln!(writer, "  {clause}")?;
            }
        }
        if let Some(pinning) = self.pinning {
            writeln!(writer, "pinning (accepted): {}", pinning.summary())?;
        }
        if !self.open_goals.is_empty() {
            writeln!(writer, "open goals ({}):", self.open_goals.len())?;
            for goal in &self.open_goals {
                for line in &goal.context {
                    writeln!(writer, "  {line}")?;
                }
                writeln!(writer, "  {}", goal.header)?;
                for detail in &goal.details {
                    writeln!(writer, "  {detail}")?;
                }
            }
        } else if !self.build_ok && !self.log.trim().is_empty() {
            writeln!(writer, "build log:")?;
            for line in self.log.lines() {
                writeln!(writer, "  {line}")?;
            }
        }
        for notice in &self.honesty {
            writeln!(writer, "{notice}")?;
        }
        Ok(())
    }
}

/// Implements the `prove` subcommand.
pub fn run(g: &Global, a: &ProveArgs) -> Result<i32> {
    run_to(g, a, &mut io::stdout().lock())
}

fn run_to(g: &Global, a: &ProveArgs, output: &mut impl Write) -> Result<i32> {
    let dir = g
        .dir
        .as_deref()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));

    if let Err(err) = Manifest::load(&dir) {
        return write_error(output, g.json, EXIT_USAGE, &format!("{err:#}"));
    }

    if let Some(only) = &a.only
        && let Err(err) = validate_only_prefix(only)
    {
        return write_error(output, g.json, EXIT_USAGE, &format!("{err:#}"));
    }

    let workspace = dir.join(WORKSPACE_DIR);
    if !workspace.is_dir() {
        return write_error(
            output,
            g.json,
            EXIT_USAGE,
            &format!(
                "{} not found; run `rattle-anything scaffold` first",
                workspace.display()
            ),
        );
    }

    let resolved = match load_worker(&dir, g.worker.as_deref()) {
        Ok(worker) => worker,
        Err(err) => return write_error(output, g.json, EXIT_USAGE, &format!("{err:#}")),
    };

    let toolchain = match toolchain::for_worker(&resolved.config) {
        Ok(tc) => tc,
        Err(err) => return write_error(output, g.json, EXIT_USAGE, &format!("{err:#}")),
    };

    // A full proved build's pin is configuration: checked before anything is staged.
    if a.only.is_none()
        && resolved.config.kind != WorkerKind::Fake
        && let Err(err) = resolved.config.proof_pin()
    {
        return write_error(output, g.json, EXIT_USAGE, &format!("{err:#}"));
    }

    let worker_display = resolved.to_string();
    match prove_with_toolchain(&dir, resolved.config.kind, &worker_display, &*toolchain, a) {
        Ok((report, exit_code)) => {
            report
                .write(&mut *output, g.json)
                .context("writing prove report")?;
            Ok(exit_code)
        }
        Err(err) => {
            let code = if is_worker_unavailable(&err) {
                EXIT_WORKER
            } else {
                EXIT_FAIL
            };
            write_error(output, g.json, code, &format!("{err:#}"))
        }
    }
}

fn write_error(output: &mut impl Write, json: bool, code: i32, message: &str) -> Result<i32> {
    if json {
        writeln!(
            output,
            "{}",
            serde_json::json!({ "error": message, "honesty": [NOT_PROVED] })
        )?;
    } else {
        eprintln!("error: {message}");
        writeln!(output, "{NOT_PROVED}")?;
    }
    Ok(code)
}

/// Runs `prove` against an explicit [`Toolchain`] implementation.
///
/// Only a full `BuildMode::Proved` build whose [`BuildReport::real_proved`](crate::toolchain::BuildReport::real_proved)
/// flag is true on a non-fake worker may mark accepted clauses `proved`.
pub fn prove_with_toolchain(
    dir: &Path,
    worker_kind: WorkerKind,
    worker_display: &str,
    toolchain: &dyn Toolchain,
    args: &ProveArgs,
) -> Result<(ProveReport, i32)> {
    let mode = match &args.only {
        Some(only) => {
            validate_only_prefix(only)?;
            BuildMode::Trial { only: only.clone() }
        }
        None => BuildMode::Proved,
    };

    // Before a full proved build, refuse to proceed if frozen contracts have been tampered with.
    let contracts_path = dir.join(CONTRACTS_FILE);
    if mode == BuildMode::Proved && contracts_path.exists() {
        let existing = ContractSet::load(dir)?;
        let has_installed_or_frozen = existing.clauses_sha256.is_some()
            || existing.specs_sha256.is_some()
            || existing
                .clauses
                .iter()
                .any(|c| c.status() != ClauseStatus::Candidate);
        if has_installed_or_frozen {
            contract::verify_frozen(dir)?;
        }
    }

    // The toolchain refuses `..` in workspace paths, so a relative `-C ../proj` is resolved first.
    let workspace = dir.canonicalize()?.join(WORKSPACE_DIR);
    // Clauses are marked proved only if the project still matches what was staged.
    let staged_state = project_fingerprint(dir)?;
    let mut staged = toolchain.stage(&workspace)?;
    let build_report = staged.build(mode.clone())?;

    let open_goals = if !build_report.log.is_empty() {
        parse_open_goals(&build_report.log)
    } else {
        parse_open_goals(&build_report.open_goals)
    };

    // Strictly gate `Clause::mark_proved` on a real-worker full proved build.
    let real_proved =
        mode == BuildMode::Proved && worker_kind != WorkerKind::Fake && build_report.real_proved;

    let mut proved_clauses = 0usize;
    if real_proved {
        if contracts_path.exists() {
            let mut contracts = ContractSet::load(dir)?;
            let has_installed = contracts
                .clauses
                .iter()
                .any(|c| c.status() != ClauseStatus::Candidate);
            if has_installed {
                ensure!(
                    project_fingerprint(dir)? == staged_state,
                    "{CONTRACTS_FILE} or {WORKSPACE_DIR}/ changed during the build; \
                     nothing was marked proved, rerun `rattle-anything prove`"
                );
                contract::verify_frozen(dir)?;
                let proved_build = ProvedBuild::real_worker(&build_report.build_id, dir)?
                    .with_compiler(build_report.compiler.clone());
                for clause in &mut contracts.clauses {
                    if clause.status() != ClauseStatus::Candidate {
                        clause.mark_proved(&proved_build)?;
                        proved_clauses += 1;
                    }
                }
                contracts.save(&contracts_path)?;
            }
        }
    } else if mode == BuildMode::Proved
        && worker_kind != WorkerKind::Fake
        && !build_report.success
        && contracts_path.exists()
    {
        // A real proved build failed: demote any previously proved clauses back to accepted.
        let mut contracts = ContractSet::load(dir)?;
        let had_proved = contracts
            .clauses
            .iter()
            .any(|c| c.status() == ClauseStatus::Proved);
        if had_proved {
            for clause in &mut contracts.clauses {
                clause.demote();
            }
            contracts.save(&contracts_path)?;
        }
    }

    // The fake never proves anything, in any mode and whether or not its build succeeded;
    // a fake trial is still a trial, which `only` and the TRIAL notice record.
    let verification = match &mode {
        _ if worker_kind == WorkerKind::Fake => Verification::Simulated,
        BuildMode::Trial { .. } => Verification::Trial,
        BuildMode::Proved if real_proved && proved_clauses > 0 => Verification::Proved,
        BuildMode::Proved if real_proved => Verification::Built,
        BuildMode::Proved | BuildMode::Unproved => Verification::Failed,
    };

    let mut honesty = Vec::new();
    if matches!(mode, BuildMode::Trial { .. }) {
        honesty.push(TRIAL);
    }
    if verification == Verification::Built {
        honesty.push(BUILT);
    }
    // Only rustc runs on the fake, whatever the mode.
    if worker_kind == WorkerKind::Fake {
        honesty.push(SIMULATED);
    }
    honesty.push(NOT_PROVED);

    let exit_code = if build_report.success {
        EXIT_PASS
    } else {
        EXIT_FAIL
    };

    // Only this run's real proved build vouches for a proved label; others are history.
    let proved_now = verification == Verification::Proved;
    let (clauses, pinning) = if contracts_path.exists() {
        let contracts = ContractSet::load(dir)?;
        let manifest = Manifest::load(dir)?;
        match read_cases(&dir.join(CASES_FILE)) {
            Ok(cases) => {
                let (clauses, pinning) =
                    accepted_summary(&manifest.sig, &cases, &contracts, proved_now);
                (clauses, Some(pinning))
            }
            Err(_) => (
                accepted_summary(&manifest.sig, &[], &contracts, proved_now).0,
                None,
            ),
        }
    } else {
        (Vec::new(), None)
    };

    let report = ProveReport {
        worker: worker_display.to_owned(),
        verification,
        checked: build_report.checked,
        compiler: build_report.compiler.clone(),
        only: args.only.clone(),
        build_ok: build_report.success,
        proved_clauses,
        clauses,
        pinning,
        open_goals,
        log: if build_report.success {
            String::new()
        } else {
            build_report.log
        },
        honesty,
    };

    Ok((report, exit_code))
}

/// Hash of `contracts.toml` and every file under the workspace, by path and content.
///
/// Taken before staging and again after a build, it shows whether what was built and
/// checked is still the project on disk.
pub(crate) fn project_fingerprint(dir: &Path) -> Result<String> {
    fn walk(root: &Path, relative: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
        for entry in fs::read_dir(root.join(relative))
            .with_context(|| format!("reading {}", root.join(relative).display()))?
        {
            let entry = entry?;
            let path = relative.join(entry.file_name());
            if entry.file_type()?.is_dir() {
                walk(root, &path, files)?;
            } else {
                files.push(path);
            }
        }
        Ok(())
    }

    let mut files = Vec::new();
    if dir.join(CONTRACTS_FILE).exists() {
        files.push(PathBuf::from(CONTRACTS_FILE));
    }
    walk(dir, Path::new(WORKSPACE_DIR), &mut files)?;
    files.sort();
    let mut data = Vec::new();
    for file in &files {
        let path = dir.join(file);
        let bytes = if path.is_symlink() {
            fs::read_link(&path)?
                .to_string_lossy()
                .into_owned()
                .into_bytes()
        } else {
            fs::read(&path).with_context(|| format!("reading {}", path.display()))?
        };
        data.extend_from_slice(file.to_string_lossy().as_bytes());
        data.push(0);
        data.extend_from_slice(sha256(&bytes).as_bytes());
        data.push(b'\n');
    }
    Ok(sha256(&data))
}

fn validate_only_prefix(only: &str) -> Result<()> {
    ensure!(
        !only.is_empty()
            && !only.starts_with('-')
            && only
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-'),
        "invalid --only prefix {only:?}: expected ASCII letters, digits, '_' or '-' \
         (Rattle writes `module::function` as `module-function`), not starting with '-'"
    );
    Ok(())
}

fn is_worker_unavailable(err: &anyhow::Error) -> bool {
    err.chain().any(|cause| cause.is::<WorkerUnavailable>())
}

/// Parses open proof goals and their indented diagnostic context from a build log.
///
/// Open goals are reported verbatim and never synthesized.
pub fn parse_open_goals(log: &str) -> Vec<OpenGoal> {
    struct Current {
        indent: usize,
        goal: OpenGoal,
        // Rattle prints `goal NAME, line N : CLAIM`, its hints as `-- ...` lines right below,
        // and then the facts that the next goal adds, which belong to that goal.
        rattle: bool,
        hints: bool,
    }
    fn finish(goals: &mut Vec<OpenGoal>, current: Option<Current>, pending: &mut Vec<String>) {
        match current {
            Some(Current { mut goal, .. }) => {
                goal.details.append(pending);
                goals.push(goal);
            }
            None => pending.clear(),
        }
    }

    let mut goals = Vec::new();
    let mut current: Option<Current> = None;
    // Indented lines not yet attached: the givens and facts printed before the next goal.
    let mut pending = Vec::new();

    for line in log.lines() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();

        if let Some(name) = match_goal_header(trimmed) {
            if let Some(Current { mut goal, .. }) = current.take() {
                if trimmed.starts_with("goal ") && trimmed.contains(" : ") {
                    goals.push(goal);
                } else {
                    goal.details.append(&mut pending);
                    goals.push(goal);
                }
            }
            current = Some(Current {
                indent,
                goal: OpenGoal {
                    header: trimmed.to_owned(),
                    name,
                    context: std::mem::take(&mut pending),
                    details: Vec::new(),
                },
                rattle: trimmed.starts_with("goal ") && trimmed.contains(" : "),
                hints: true,
            });
            continue;
        }

        if trimmed.is_empty() || indent == 0 {
            finish(&mut goals, current.take(), &mut pending);
            continue;
        }

        match &mut current {
            Some(goal) if indent > goal.indent => {
                let hint = trimmed.starts_with("--") && !trimmed.contains("no longer known");
                if !goal.rattle || (goal.hints && hint) {
                    goal.goal.details.push(line.to_owned());
                } else {
                    goal.hints = false;
                    pending.push(line.to_owned());
                }
            }
            Some(_) => {
                finish(&mut goals, current.take(), &mut pending);
                pending.push(line.to_owned());
            }
            None => pending.push(line.to_owned()),
        }
    }
    finish(&mut goals, current, &mut pending);

    goals
}

fn match_goal_header(trimmed: &str) -> Option<Option<String>> {
    let lower = trimmed.to_ascii_lowercase();
    for marker in [
        "open goal",
        "unproved goal",
        "unsolved goal",
        "goal:",
        "goal ",
    ] {
        let pos = if lower.starts_with(marker) {
            Some(0)
        } else {
            lower
                .find(&format!(" {marker}"))
                .map(|idx| idx + 1)
                .filter(|&idx| {
                    // Only accept a marker after a diagnostic prefix (e.g. `error: open goal ...`).
                    let prefix = lower[..idx].trim_end();
                    prefix.ends_with(':') || prefix.ends_with(']')
                })
        };
        if let Some(start) = pos {
            let after_marker = &trimmed[start + marker.len()..];
            let name = extract_goal_name(after_marker);
            return Some(name);
        }
    }
    None
}

fn extract_goal_name(after_marker: &str) -> Option<String> {
    let rest = after_marker
        .trim_start()
        .strip_prefix(':')
        .unwrap_or(after_marker)
        .trim_start();
    let token = rest
        .split_whitespace()
        .next()?
        .trim_matches(|c: char| matches!(c, ':' | '`' | '\'' | '"' | ',' | ';'));
    if !token.is_empty()
        && token
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    {
        Some(token.to_owned())
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Mutex};

    use crate::cli::{AcceptArgs, Cli, ScaffoldArgs, dispatch};
    use crate::contract::accept_project;
    use crate::manifest::WorkerConfig;
    use crate::model::{Clause, ClauseKind, ScalarType};
    use crate::scaffold;
    use crate::toolchain::{BuildReport, PortOutcome, Staged};
    use clap::Parser;

    fn copy_dir_all(src: &Path, dst: &Path) {
        fs::create_dir_all(dst).unwrap();
        for entry in fs::read_dir(src).unwrap() {
            let entry = entry.unwrap();
            let ty = entry.file_type().unwrap();
            let target = dst.join(entry.file_name());
            if ty.is_dir() {
                copy_dir_all(&entry.path(), &target);
            } else {
                fs::copy(entry.path(), target).unwrap();
            }
        }
    }

    fn prepared_example(name: &str, clauses: Vec<Clause>) -> tempfile::TempDir {
        let temp = tempfile::tempdir().unwrap();
        let src = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("examples")
            .join(name);
        copy_dir_all(&src, temp.path());
        let global = Global {
            dir: Some(temp.path().to_path_buf()),
            worker: None,
            json: false,
        };
        assert_eq!(
            scaffold::run(&global, &ScaffoldArgs { force: false }).unwrap(),
            EXIT_PASS
        );
        let set = ContractSet {
            clauses,
            ..ContractSet::default()
        };
        set.save(&temp.path().join(CONTRACTS_FILE)).unwrap();
        accept_project(
            temp.path(),
            &AcceptArgs {
                ids: Vec::new(),
                all: true,
            },
        )
        .unwrap();
        temp
    }

    #[test]
    fn parses_open_goals_from_canned_build_log() {
        let log = concat!(
            "INFO: Analyzed target //harness:harness (0 packages loaded, 2 targets configured).\n",
            "ERROR: /work/port/BUILD.bazel:5:15: Checking proofs for //port:port failed: (Exit 1)\n",
            "open goal: max-returns\n",
            "  known:\n",
            "    args.x : ℕ\n",
            "    args.y : ℕ\n",
            "  want: (if x < y then y else x) ≡ min x y\n",
            "\n",
            "error: unproved goal div-nonzero_div-q\n",
            "  at port/src/lib.rt:5:5\n",
            "  ⊢ args.y ≢ 0\n",
            "Goal max-returns-clause-bounds:\n",
            "  want: args.x ≤ result\n",
            "Target //harness:harness failed to build\n",
        );

        let goals = parse_open_goals(log);
        assert_eq!(goals.len(), 3);

        assert_eq!(goals[0].header, "open goal: max-returns");
        assert_eq!(goals[0].name.as_deref(), Some("max-returns"));
        assert_eq!(
            goals[0].details,
            vec![
                "  known:",
                "    args.x : ℕ",
                "    args.y : ℕ",
                "  want: (if x < y then y else x) ≡ min x y",
            ]
        );

        assert_eq!(goals[1].header, "error: unproved goal div-nonzero_div-q");
        assert_eq!(goals[1].name.as_deref(), Some("div-nonzero_div-q"));
        assert_eq!(
            goals[1].details,
            vec!["  at port/src/lib.rt:5:5", "  ⊢ args.y ≢ 0"]
        );

        assert_eq!(goals[2].header, "Goal max-returns-clause-bounds:");
        assert_eq!(goals[2].name.as_deref(), Some("max-returns-clause-bounds"));
        assert_eq!(goals[2].details, vec!["  want: args.x ≤ result"]);

        // Also matches the indented format used in toolchain diagnostics.
        let indented = "INFO: building\n  goal returns, line 2 : result is bounded\n    where a = args.a\nERROR: Build failed\n";
        let indented_goals = parse_open_goals(indented);
        assert_eq!(indented_goals.len(), 1);
        assert_eq!(indented_goals[0].name.as_deref(), Some("returns"));
        assert_eq!(indented_goals[0].details, vec!["    where a = args.a"]);

        assert!(parse_open_goals("INFO: Build completed successfully.\n").is_empty());
    }

    // Rattle's shape: every message line below the source is indented by 4; the givens come
    // first, each goal's facts right before it and its hints right after it.
    #[test]
    fn attributes_rattle_givens_and_facts_to_their_goal() {
        let log = concat!(
            "ERROR: /work/port/BUILD.bazel:5:15: Proving //port:port failed: (Exit 1)\n",
            "error: `max` has goals\n",
            "  --> port/src/lib.rt:3:1\n",
            "    given x : ℕ\n",
            "    given y : ℕ\n",
            "      -- each loop's invariant is ⊤ until Invariants.antt gives these\n",
            "     x<y : x < y\n",
            "    goal max-returns, line 4 : y ≡ max x y\n",
            "      -- the guard passed\n",
            "      -- no longer known: x<y\n",
            "     y≤x : y ≤ x\n",
            "    goal max-returns-1, line 4 : x ≡ max x y\n",
            "      -- the guard passed\n",
            "\n",
            "Target //harness:harness failed to build\n",
        );
        let goals = parse_open_goals(log);
        assert_eq!(goals.len(), 2, "{goals:?}");
        assert_eq!(goals[0].name.as_deref(), Some("max-returns"));
        assert_eq!(
            goals[0].context,
            [
                "  --> port/src/lib.rt:3:1",
                "    given x : ℕ",
                "    given y : ℕ",
                "      -- each loop's invariant is ⊤ until Invariants.antt gives these",
                "     x<y : x < y",
            ]
        );
        assert_eq!(goals[0].details, ["      -- the guard passed"]);
        assert_eq!(goals[1].name.as_deref(), Some("max-returns-1"));
        assert_eq!(
            goals[1].context,
            ["      -- no longer known: x<y", "     y≤x : y ≤ x"]
        );
        assert_eq!(goals[1].details, ["      -- the guard passed"]);
    }

    #[test]
    fn fake_toolchain_never_marks_proved_and_reports_simulated_on_max_and_div() {
        for (name, clauses) in [
            (
                "max",
                vec![Clause::candidate(
                    "max_x_y",
                    ClauseKind::Ensures,
                    "result ≡ max x y",
                    256,
                )],
            ),
            (
                "div",
                vec![Clause::candidate(
                    "req_y_ne_0",
                    ClauseKind::Requires,
                    "y ≢ 0",
                    256,
                )],
            ),
        ] {
            let temp = prepared_example(name, clauses);
            let before_contracts = fs::read_to_string(temp.path().join(CONTRACTS_FILE)).unwrap();

            let resolved = load_worker(temp.path(), Some("fake")).unwrap();
            let tc = toolchain::for_worker(&resolved.config).unwrap();
            let (report, exit_code) = prove_with_toolchain(
                temp.path(),
                resolved.config.kind,
                &resolved.to_string(),
                &*tc,
                &ProveArgs { only: None },
            )
            .unwrap();

            assert_eq!(exit_code, EXIT_PASS, "{name}");
            assert_eq!(report.verification, Verification::Simulated, "{name}");
            assert_eq!(report.proved_clauses, 0, "{name}");
            assert_eq!(report.checked, None, "{name}");
            assert_eq!(report.honesty, vec![SIMULATED, NOT_PROVED], "{name}");

            let mut text = Vec::new();
            report.write(&mut text, false).unwrap();
            let text = String::from_utf8(text).unwrap();
            assert!(text.contains(SIMULATED), "{text}");
            assert!(text.contains(NOT_PROVED), "{text}");
            assert!(text.contains("verification: simulated"), "{text}");

            // contracts.toml must remain untouched and never become Proved.
            let after_contracts = fs::read_to_string(temp.path().join(CONTRACTS_FILE)).unwrap();
            assert_eq!(before_contracts, after_contracts, "{name}");
            let loaded = ContractSet::load(temp.path()).unwrap();
            assert!(
                loaded
                    .clauses
                    .iter()
                    .all(|c| c.status() == ClauseStatus::Accepted),
                "{name}"
            );
        }
    }

    #[test]
    fn only_flag_on_the_fake_is_a_simulated_trial_without_touching_status() {
        for (name, prefix, clauses) in [
            (
                "max",
                "max",
                vec![Clause::candidate(
                    "max_x_y",
                    ClauseKind::Ensures,
                    "result ≡ max x y",
                    256,
                )],
            ),
            (
                "div",
                "div",
                vec![Clause::candidate(
                    "req_y_ne_0",
                    ClauseKind::Requires,
                    "y ≢ 0",
                    256,
                )],
            ),
        ] {
            let temp = prepared_example(name, clauses);
            let before_contracts = fs::read_to_string(temp.path().join(CONTRACTS_FILE)).unwrap();

            let resolved = load_worker(temp.path(), Some("fake")).unwrap();
            let tc = toolchain::for_worker(&resolved.config).unwrap();
            let (report, exit_code) = prove_with_toolchain(
                temp.path(),
                resolved.config.kind,
                &resolved.to_string(),
                &*tc,
                &ProveArgs {
                    only: Some(prefix.into()),
                },
            )
            .unwrap();

            assert_eq!(exit_code, EXIT_PASS, "{name}");
            assert_eq!(report.verification, Verification::Simulated, "{name}");
            assert_eq!(report.only.as_deref(), Some(prefix), "{name}");
            assert_eq!(report.proved_clauses, 0, "{name}");
            assert_eq!(report.honesty, vec![TRIAL, SIMULATED, NOT_PROVED], "{name}");

            let mut text = Vec::new();
            report.write(&mut text, false).unwrap();
            let text = String::from_utf8(text).unwrap();
            assert!(text.contains(TRIAL) && text.contains(SIMULATED), "{text}");
            assert!(text.contains(NOT_PROVED), "{text}");
            assert!(
                text.contains(&format!("trial: {prefix}\nverification: simulated\n")),
                "{text}"
            );

            let after_contracts = fs::read_to_string(temp.path().join(CONTRACTS_FILE)).unwrap();
            assert_eq!(before_contracts, after_contracts, "{name}");
        }
    }

    struct MockToolchain {
        seen_modes: Arc<Mutex<Vec<BuildMode>>>,
        response: BuildReportTemplate,
    }

    #[derive(Clone)]
    struct BuildReportTemplate {
        success: bool,
        log: String,
        real_proved: bool,
        build_id: String,
        checked: Option<Checked>,
    }

    struct MockStaged {
        seen_modes: Arc<Mutex<Vec<BuildMode>>>,
        response: BuildReportTemplate,
    }

    impl Toolchain for MockToolchain {
        fn stage(&self, _workspace: &Path) -> Result<Box<dyn Staged>> {
            Ok(Box::new(MockStaged {
                seen_modes: Arc::clone(&self.seen_modes),
                response: self.response.clone(),
            }))
        }
    }

    impl Staged for MockStaged {
        fn build(&mut self, mode: BuildMode) -> Result<BuildReport> {
            self.seen_modes.lock().unwrap().push(mode.clone());
            Ok(BuildReport {
                success: self.response.success,
                open_goals: String::new(),
                log: self.response.log.clone(),
                real_proved: self.response.real_proved && mode == BuildMode::Proved,
                build_id: self.response.build_id.clone(),
                checked: self.response.checked,
                revision: None,
                compiler: None,
                prechecked: None,
            })
        }

        fn run_cases(&self, _lines: &[String], _result: ScalarType) -> Result<Vec<PortOutcome>> {
            unreachable!("prove does not replay cases")
        }
    }

    #[test]
    fn real_proved_build_marks_clauses_proved_and_failed_real_build_demotes() {
        let temp = prepared_example(
            "max",
            vec![Clause::candidate(
                "max_x_y",
                ClauseKind::Ensures,
                "result ≡ max x y",
                256,
            )],
        );

        let seen = Arc::new(Mutex::new(Vec::new()));
        let mock_ok = MockToolchain {
            seen_modes: Arc::clone(&seen),
            response: BuildReportTemplate {
                success: true,
                log: String::new(),
                real_proved: true,
                build_id: "real-stage-42".into(),
                checked: Some(Checked::Off),
            },
        };

        let (report, exit_code) = prove_with_toolchain(
            temp.path(),
            WorkerKind::Local,
            "worker: local (from --worker)",
            &mock_ok,
            &ProveArgs { only: None },
        )
        .unwrap();
        assert_eq!(exit_code, EXIT_PASS);
        assert_eq!(report.verification, Verification::Proved);
        assert_eq!(report.checked, Some(Checked::Off));
        assert_eq!(report.proved_clauses, 1);
        assert_eq!(*seen.lock().unwrap(), vec![BuildMode::Proved]);
        assert_eq!(report.clauses, ["ensures { result ≡ max x y } [proved]"]);
        // The example has no recording, so there is nothing to pin against.
        assert_eq!(report.pinning, None);
        let mut text = Vec::new();
        report.write(&mut text, false).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(text.contains("accepted clauses (1):\n  ensures { result ≡ max x y } [proved]\n"));

        let loaded = ContractSet::load(temp.path()).unwrap();
        assert_eq!(loaded.clauses[0].status(), ClauseStatus::Proved);

        // Trial build on the real worker must NOT demote or alter the Proved status.
        let mock_trial = MockToolchain {
            seen_modes: Arc::clone(&seen),
            response: BuildReportTemplate {
                success: false,
                log: "open goal: max-returns\n  want: x ≤ result\n".into(),
                real_proved: false,
                build_id: "trial-1".into(),
                checked: Some(Checked::Off),
            },
        };
        let (trial_report, trial_exit) = prove_with_toolchain(
            temp.path(),
            WorkerKind::Local,
            "worker: local (from --worker)",
            &mock_trial,
            &ProveArgs {
                only: Some("max".into()),
            },
        )
        .unwrap();
        assert_eq!(trial_exit, EXIT_FAIL);
        assert_eq!(trial_report.verification, Verification::Trial);
        assert_eq!(trial_report.honesty, vec![TRIAL, NOT_PROVED]);
        // A run that proved nothing shows the stored label as an earlier build's evidence.
        assert_eq!(
            trial_report.clauses,
            ["ensures { result ≡ max x y } [proved by an earlier build]"]
        );
        let fake = toolchain::for_worker(&WorkerConfig::new(WorkerKind::Fake)).unwrap();
        let (simulated, _) = prove_with_toolchain(
            temp.path(),
            WorkerKind::Fake,
            "worker: fake",
            &*fake,
            &ProveArgs { only: None },
        )
        .unwrap();
        assert_eq!(simulated.verification, Verification::Simulated);
        let mut text = Vec::new();
        simulated.write(&mut text, false).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(
            text.contains("ensures { result ≡ max x y } [proved by an earlier build]\n"),
            "{text}"
        );
        assert_eq!(
            seen.lock().unwrap().last(),
            Some(&BuildMode::Trial { only: "max".into() })
        );
        assert_eq!(trial_report.open_goals.len(), 1);
        assert_eq!(
            ContractSet::load(temp.path()).unwrap().clauses[0].status(),
            ClauseStatus::Proved
        );

        // A failed full real build demotes previously Proved clauses back to Accepted and reports open goals.
        let mock_fail = MockToolchain {
            seen_modes: Arc::clone(&seen),
            response: BuildReportTemplate {
                success: false,
                log: "open goal: max-returns\n  want: result ≡ min x y\n".into(),
                real_proved: false,
                build_id: "real-stage-43".into(),
                checked: Some(Checked::Off),
            },
        };
        let (fail_report, fail_exit) = prove_with_toolchain(
            temp.path(),
            WorkerKind::Local,
            "worker: local (from --worker)",
            &mock_fail,
            &ProveArgs { only: None },
        )
        .unwrap();
        assert_eq!(fail_exit, EXIT_FAIL);
        assert_eq!(fail_report.verification, Verification::Failed);
        assert_eq!(fail_report.proved_clauses, 0);
        assert_eq!(fail_report.open_goals.len(), 1);
        assert_eq!(
            fail_report.open_goals[0].name.as_deref(),
            Some("max-returns")
        );
        assert_eq!(
            ContractSet::load(temp.path()).unwrap().clauses[0].status(),
            ClauseStatus::Accepted
        );
    }

    #[test]
    fn finder_metadata_does_not_unbind_a_proof_but_a_port_edit_does() {
        let temp = prepared_example(
            "max",
            vec![Clause::candidate(
                "max_x_y",
                ClauseKind::Ensures,
                "result ≡ max x y",
                256,
            )],
        );
        let mock = MockToolchain {
            seen_modes: Arc::new(Mutex::new(Vec::new())),
            response: BuildReportTemplate {
                success: true,
                log: String::new(),
                real_proved: true,
                build_id: "real-stage-5".into(),
                checked: Some(Checked::Off),
            },
        };
        prove_with_toolchain(
            temp.path(),
            WorkerKind::Local,
            "worker",
            &mock,
            &ProveArgs { only: None },
        )
        .unwrap();
        let status = || ContractSet::load(temp.path()).unwrap().clauses[0].status();
        assert_eq!(status(), ClauseStatus::Proved);
        let port = temp.path().join(WORKSPACE_DIR).join("port");
        fs::write(port.join(".DS_Store"), "Bud1").unwrap();
        fs::write(port.join("src/.DS_Store"), "Bud1").unwrap();
        assert_eq!(status(), ClauseStatus::Proved);
        fs::write(port.join("src/extra.rt"), "pub fn extra() {}\n").unwrap();
        assert_eq!(status(), ClauseStatus::Accepted);
    }

    #[test]
    fn a_build_with_nothing_to_prove_is_built_and_a_failed_fake_build_is_simulated() {
        // A project that never had a contract: no contracts.toml and no clause in the port.
        let temp = tempfile::tempdir().unwrap();
        copy_dir_all(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/max"),
            temp.path(),
        );
        let global = Global {
            dir: Some(temp.path().to_path_buf()),
            worker: None,
            json: false,
        };
        assert_eq!(
            scaffold::run(&global, &ScaffoldArgs { force: false }).unwrap(),
            EXIT_PASS
        );
        assert!(!temp.path().join(CONTRACTS_FILE).exists());
        let port =
            fs::read_to_string(temp.path().join(WORKSPACE_DIR).join(scaffold::PORT_LIB)).unwrap();
        assert!(
            !port.contains("requires") && !port.contains("ensures"),
            "{port}"
        );
        let mock = |success: bool| MockToolchain {
            seen_modes: Arc::new(Mutex::new(Vec::new())),
            response: BuildReportTemplate {
                success,
                log: String::new(),
                real_proved: success,
                build_id: "real-stage-1".into(),
                checked: Some(Checked::Off),
            },
        };
        let prove = |kind: WorkerKind, success: bool| {
            prove_with_toolchain(
                temp.path(),
                kind,
                "worker",
                &mock(success),
                &ProveArgs { only: None },
            )
            .unwrap()
            .0
        };
        let built = prove(WorkerKind::Local, true);
        assert_eq!(built.verification, Verification::Built);
        assert_eq!(built.proved_clauses, 0);
        assert!(built.honesty.contains(&BUILT));
        assert_eq!(
            prove(WorkerKind::Fake, false).verification,
            Verification::Simulated
        );
    }

    #[test]
    fn prove_refuses_tampered_frozen_clause_before_marking_proved() {
        let temp = prepared_example(
            "max",
            vec![Clause::candidate(
                "max_x_y",
                ClauseKind::Ensures,
                "result ≡ max x y",
                256,
            )],
        );
        let lib_path = temp.path().join(WORKSPACE_DIR).join(scaffold::PORT_LIB);
        let text = fs::read_to_string(&lib_path).unwrap();
        fs::write(
            &lib_path,
            text.replace("result ≡ max x y", "result ≡ result"),
        )
        .unwrap();

        let mock_ok = MockToolchain {
            seen_modes: Arc::new(Mutex::new(Vec::new())),
            response: BuildReportTemplate {
                success: true,
                log: String::new(),
                real_proved: true,
                build_id: "real-stage-99".into(),
                checked: Some(Checked::Off),
            },
        };
        let err = prove_with_toolchain(
            temp.path(),
            WorkerKind::Local,
            "worker: local (from --worker)",
            &mock_ok,
            &ProveArgs { only: None },
        )
        .unwrap_err();
        assert!(err.to_string().contains("do not match frozen"));
        assert_eq!(
            ContractSet::load(temp.path()).unwrap().clauses[0].status(),
            ClauseStatus::Accepted
        );
    }

    /// Edits a workspace file while the build runs, as a concurrent `accept` would.
    struct EditingToolchain {
        inner: MockToolchain,
        file: PathBuf,
    }

    struct EditingStaged {
        inner: Box<dyn Staged>,
        file: PathBuf,
    }

    impl Toolchain for EditingToolchain {
        fn stage(&self, workspace: &Path) -> Result<Box<dyn Staged>> {
            Ok(Box::new(EditingStaged {
                inner: self.inner.stage(workspace)?,
                file: self.file.clone(),
            }))
        }
    }

    impl Staged for EditingStaged {
        fn build(&mut self, mode: BuildMode) -> Result<BuildReport> {
            fs::write(&self.file, "pub fn later() -> u8 { 0 }\n")?;
            self.inner.build(mode)
        }

        fn run_cases(&self, lines: &[String], result: ScalarType) -> Result<Vec<PortOutcome>> {
            self.inner.run_cases(lines, result)
        }
    }

    #[test]
    fn prove_refuses_to_mark_clauses_when_the_project_changed_during_the_build() {
        let temp = prepared_example(
            "max",
            vec![Clause::candidate(
                "max_x_y",
                ClauseKind::Ensures,
                "result ≡ max x y",
                256,
            )],
        );
        let toolchain = EditingToolchain {
            inner: MockToolchain {
                seen_modes: Arc::new(Mutex::new(Vec::new())),
                response: BuildReportTemplate {
                    success: true,
                    log: String::new(),
                    real_proved: true,
                    build_id: "real-stage-7".into(),
                    checked: Some(Checked::Off),
                },
            },
            file: temp.path().join(WORKSPACE_DIR).join("port/src/later.rt"),
        };
        let err = prove_with_toolchain(
            temp.path(),
            WorkerKind::Local,
            "worker: local (from --worker)",
            &toolchain,
            &ProveArgs { only: None },
        )
        .unwrap_err();
        assert!(
            err.to_string().contains("changed during the build"),
            "{err:#}"
        );
        assert_eq!(
            ContractSet::load(temp.path()).unwrap().clauses[0].status(),
            ClauseStatus::Accepted
        );
    }

    #[test]
    fn cli_dispatch_runs_prove_on_fake_worker_in_json_and_text_modes() {
        let temp = prepared_example(
            "max",
            vec![Clause::candidate(
                "max_x_y",
                ClauseKind::Ensures,
                "result ≡ max x y",
                256,
            )],
        );

        for args in [
            vec![
                "rattle-anything",
                "-C",
                temp.path().to_str().unwrap(),
                "--worker",
                "fake",
                "prove",
            ],
            vec![
                "rattle-anything",
                "-C",
                temp.path().to_str().unwrap(),
                "--worker",
                "fake",
                "--json",
                "prove",
                "--only",
                "max",
            ],
        ] {
            let cli = Cli::try_parse_from(args).unwrap();
            assert_eq!(dispatch(&cli).unwrap(), EXIT_PASS);
        }

        // Invalid `--only` prefix exits 2.
        let cli = Cli::try_parse_from([
            "rattle-anything",
            "-C",
            temp.path().to_str().unwrap(),
            "--worker",
            "fake",
            "prove",
            "--only",
            "bad-prefix!",
        ])
        .unwrap();
        assert_eq!(dispatch(&cli).unwrap(), EXIT_USAGE);
    }

    #[test]
    fn errors_write_one_json_object_or_the_honesty_line() {
        fn check(dir: &Path, worker: Option<&str>, only: Option<&str>, code: i32, text: &str) {
            for json in [false, true] {
                let global = Global {
                    dir: Some(dir.to_path_buf()),
                    worker: worker.map(str::to_owned),
                    json,
                };
                let args = ProveArgs {
                    only: only.map(str::to_owned),
                };
                let mut output = Vec::new();
                assert_eq!(run_to(&global, &args, &mut output).unwrap(), code);
                if json {
                    let data: serde_json::Value = serde_json::from_slice(&output).unwrap();
                    let object = data.as_object().unwrap();
                    assert_eq!(object.len(), 2, "{text}: {data}");
                    assert_eq!(object["honesty"], serde_json::json!([NOT_PROVED]));
                    assert!(
                        object["error"].as_str().unwrap().contains(text),
                        "{text}: {data}"
                    );
                } else {
                    assert_eq!(output, format!("{NOT_PROVED}\n").as_bytes(), "{text}");
                }
            }
        }

        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        check(dir, None, None, EXIT_USAGE, "no rattle-anything.toml");
        copy_dir_all(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/max"),
            dir,
        );
        fs::remove_dir_all(dir.join(WORKSPACE_DIR)).unwrap();
        check(
            dir,
            Some("fake"),
            None,
            EXIT_USAGE,
            "run `rattle-anything scaffold` first",
        );
        let global = Global {
            dir: Some(dir.to_path_buf()),
            worker: None,
            json: false,
        };
        assert_eq!(
            scaffold::run(&global, &ScaffoldArgs { force: false }).unwrap(),
            EXIT_PASS
        );
        check(
            dir,
            Some("fake"),
            Some("bad-prefix!"),
            EXIT_USAGE,
            "invalid --only prefix \"bad-prefix!\"",
        );
        check(
            dir,
            Some("unknown"),
            None,
            EXIT_USAGE,
            "unknown worker \"unknown\"",
        );
        let manifest_path = dir.join(crate::manifest::MANIFEST_FILE);
        let mut manifest = fs::read_to_string(&manifest_path).unwrap();
        manifest.push_str("\n[workers.unpinned]\nkind = \"local\"\nrattle_root = \"/nonexistent/rattle-root\"\n\n[workers.unavailable]\nkind = \"local\"\nrattle_root = \"/nonexistent/rattle-root\"\nrattle_rev = \"0123456789abcdef0123456789abcdef01234567\"\n");
        fs::write(&manifest_path, manifest).unwrap();
        check(
            dir,
            Some("unpinned"),
            None,
            EXIT_USAGE,
            "a proved build needs rattle_rev",
        );
        check(
            dir,
            Some("unavailable"),
            None,
            EXIT_WORKER,
            "Rattle module missing at /nonexistent/rattle-root",
        );
        fs::write(
            dir.join(WORKSPACE_DIR).join(scaffold::PORT_LIB),
            "pub fn max(x: u8, y: u8) -> u8\n    requires { x ≡ x\n{\n    x\n}\n",
        )
        .unwrap();
        check(
            dir,
            Some("fake"),
            None,
            EXIT_FAIL,
            "fake toolchain cannot read port/src/lib.rt: line 2: unclosed delimiter `{`",
        );
    }

    #[test]
    fn a_missing_or_short_pin_exits_two_before_staging_in_every_command() {
        let project = crate::selftest::Project::max().unwrap();
        project.accept().unwrap();
        let dir = project.path().to_str().unwrap();
        // The Rattle root holds no module: staging would exit 3, so 2 means nothing was staged.
        let root = tempfile::tempdir().unwrap();
        let root = root.path().canonicalize().unwrap();
        let manifest =
            fs::read_to_string(project.path().join(crate::manifest::MANIFEST_FILE)).unwrap();
        for pin in ["", "rattle_rev = \"abcdef1\"\n", "rattle_rev = \"xyz\"\n"] {
            fs::write(
                project.path().join(crate::manifest::MANIFEST_FILE),
                format!(
                    "{manifest}\n[workers.box]\nkind = \"local\"\nrattle_root = \"{}\"\n{pin}",
                    root.display()
                ),
            )
            .unwrap();
            for command in [
                &["prove"][..],
                &["gate", "--held-out", "4"],
                &["compare", "--proved"],
                &["doctor"],
            ] {
                let cli = Cli::try_parse_from(
                    ["rattle-anything", "-C", dir, "--worker", "box"]
                        .iter()
                        .chain(command),
                )
                .unwrap();
                assert_eq!(dispatch(&cli).unwrap(), EXIT_USAGE, "{pin:?} {command:?}");
            }
        }
        // Unproved runs need no pin.
        let cli = Cli::try_parse_from(["rattle-anything", "-C", dir, "--worker", "box", "compare"])
            .unwrap();
        assert_eq!(dispatch(&cli).unwrap(), EXIT_WORKER);
    }

    #[test]
    fn unavailable_worker_exits_three_and_checked_take_is_reported() {
        let temp = prepared_example(
            "max",
            vec![Clause::candidate(
                "max_x_y",
                ClauseKind::Ensures,
                "result ≡ max x y",
                256,
            )],
        );

        // A local worker pointing at a missing rattle_root -> WorkerUnavailable (exit 3).
        // It is named with --worker, which RATTLE_ANYTHING_WORKER cannot override.
        let manifest_path = temp.path().join(crate::manifest::MANIFEST_FILE);
        let mut manifest_text = fs::read_to_string(&manifest_path).unwrap();
        manifest_text.push_str(
            "\n[workers.unavailable]\nkind = \"local\"\nrattle_root = \"/nonexistent/rattle-root\"\nchecked = \"take\"\nrattle_rev = \"0123456789abcdef0123456789abcdef01234567\"\n",
        );
        fs::write(&manifest_path, manifest_text).unwrap();

        let cli = Cli::try_parse_from([
            "rattle-anything",
            "-C",
            temp.path().to_str().unwrap(),
            "--worker",
            "unavailable",
            "prove",
        ])
        .unwrap();
        assert_eq!(dispatch(&cli).unwrap(), EXIT_WORKER);

        // Checked::Take is printed in both text and JSON reports when a real build runs.
        let mock_take = MockToolchain {
            seen_modes: Arc::new(Mutex::new(Vec::new())),
            response: BuildReportTemplate {
                success: true,
                log: String::new(),
                real_proved: true,
                build_id: "real-take-1".into(),
                checked: Some(Checked::Take),
            },
        };
        let (report, exit_code) = prove_with_toolchain(
            temp.path(),
            WorkerKind::Local,
            "worker: local (from rattle-anything.toml)",
            &mock_take,
            &ProveArgs { only: None },
        )
        .unwrap();
        assert_eq!(exit_code, EXIT_PASS);
        assert_eq!(report.checked, Some(Checked::Take));

        let mut text = Vec::new();
        report.write(&mut text, false).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(text.contains("checked: take"), "{text}");
        assert!(text.contains(NOT_PROVED), "{text}");

        let mut json_buf = Vec::new();
        report.write(&mut json_buf, true).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&json_buf).unwrap();
        assert_eq!(json["verification"], "proved");
        assert_eq!(json["checked"], "take");
        assert_eq!(json["proved_clauses"], 1);
    }
}
