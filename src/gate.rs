//! The gate: every check in order, with separate behavior and verification statuses.

use std::fmt;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde::Serialize;
use serde_json::json;

use crate::cli::{EXIT_FAIL, EXIT_PASS, EXIT_USAGE, EXIT_WORKER, GateArgs, Global};
use crate::compare;
use crate::contract;
use crate::literals::{self, Finding, FindingKind};
use crate::manifest::{self, Manifest, ResolvedWorker, WorkerKind};
use crate::model::{
    CASES_FILE, CONTRACTS_FILE, Case, ContractSet, OriginalOutcome, Outcome, read_cases, wire_args,
};
use crate::report::{Behavior, NOT_PROVED, Report, Verification};
use crate::scaffold::{self, WORKSPACE_DIR};
use crate::toolchain::{self, BuildMode, BuildReport, Toolchain, WorkerUnavailable};
use crate::{domain, drivers, infer, prove, record};

/// Names of the gate's checks, in the order they run.
pub const CHECKS: [&str; 6] = [
    "recording",
    "held-out",
    "tables",
    "sources",
    "contracts",
    "verdict",
];

/// Findings listed per failed check before the rest are counted.
const SHOWN_FINDINGS: usize = 5;

/// Result of one check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    /// The check passed.
    Pass,
    /// The check failed.
    Fail,
    /// The check does not apply, as `verdict` under `--simulated`.
    Skip,
}

impl fmt::Display for Status {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Pass => "pass",
            Self::Fail => "fail",
            Self::Skip => "skip",
        })
    }
}

/// One named check with its status and evidence.
#[derive(Debug, Clone, Serialize)]
pub struct Check {
    /// One of [`CHECKS`].
    pub name: &'static str,
    /// Pass, fail or skip.
    pub status: Status,
    /// What was checked, or why it failed.
    pub detail: String,
}

impl Check {
    fn pass(name: &'static str, detail: impl Into<String>) -> Self {
        Self {
            name,
            status: Status::Pass,
            detail: detail.into(),
        }
    }

    fn fail(name: &'static str, detail: impl Into<String>) -> Self {
        Self {
            name,
            status: Status::Fail,
            detail: detail.into(),
        }
    }

    fn passed(&self) -> bool {
        self.status == Status::Pass
    }
}

/// The seed of the held-out sample and whether `--held-out-seed` fixed it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct HeldOutSeed {
    /// The seed the sample was drawn with.
    pub seed: u64,
    /// True when `--held-out-seed` chose it, false when it was random.
    pub fixed: bool,
}

impl HeldOutSeed {
    fn new(args: &GateArgs) -> Self {
        // A fixed default seed would let a port learn the held-out sample; the seed is printed.
        match args.held_out_seed {
            Some(seed) => Self { seed, fixed: true },
            None => Self {
                seed: domain::random_seed(),
                fixed: false,
            },
        }
    }
}

impl fmt::Display for HeldOutSeed {
    /// Formats as `seed N (fixed by --held-out-seed)` or `seed N (random)`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let origin = if self.fixed {
            "fixed by --held-out-seed"
        } else {
            "random"
        };
        write!(f, "seed {} ({origin})", self.seed)
    }
}

/// Every check in order plus the two statuses.
#[derive(Debug, Clone)]
pub struct GateReport {
    /// The checks in [`CHECKS`] order.
    pub checks: Vec<Check>,
    /// Behavior and verification statuses.
    pub report: Report,
    /// The held-out sample's seed, printed in JSON as `held_out_seed`.
    pub held_out_seed: HeldOutSeed,
}

impl GateReport {
    /// Names of the failed checks, in order.
    pub fn failed(&self) -> Vec<&'static str> {
        self.checks
            .iter()
            .filter(|check| check.status == Status::Fail)
            .map(|check| check.name)
            .collect()
    }

    /// Exit code: 0 when no check failed, else 1.
    pub fn exit_code(&self) -> i32 {
        if self.failed().is_empty() {
            EXIT_PASS
        } else {
            EXIT_FAIL
        }
    }

    /// Writes every check and the report, as text or one JSON object.
    pub fn write(&self, mut writer: impl Write, json: bool) -> Result<()> {
        if json {
            let mut bytes = Vec::new();
            self.report.write(&mut bytes, true)?;
            let mut data: serde_json::Value = serde_json::from_slice(&bytes)?;
            data["checks"] = json!(self.checks);
            data["held_out_seed"] = json!(self.held_out_seed);
            writeln!(writer, "{data}")?;
        } else {
            for check in &self.checks {
                let mut lines = check.detail.lines();
                let first = lines.next().unwrap_or_default();
                writeln!(writer, "{:<9} {}  {first}", check.name, check.status)?;
                for line in lines {
                    writeln!(writer, "                {line}")?;
                }
            }
            self.report.write(&mut writer, false)?;
        }
        Ok(())
    }

    /// Names the worker, how it was selected, the file that defined it, its backend and where
    /// it builds, on the verdict line.
    pub fn name_worker(&mut self, worker: &ResolvedWorker) {
        if let Some(verdict) = self
            .checks
            .iter_mut()
            .find(|check| check.name == "verdict" && check.status != Status::Skip)
        {
            let (first, rest) = verdict
                .detail
                .split_once('\n')
                .map_or((verdict.detail.as_str(), ""), |(first, rest)| (first, rest));
            let mut detail = format!("{first}; worker {} ({})", worker.name, worker.provenance());
            if !rest.is_empty() {
                detail.push('\n');
                detail.push_str(rest);
            }
            verdict.detail = detail;
        }
    }
}

/// Implements the `gate` subcommand.
pub fn run(global: &Global, args: &GateArgs) -> Result<i32> {
    run_to(global, args, &mut io::stdout().lock())
}

fn run_to(global: &Global, args: &GateArgs, output: &mut impl Write) -> Result<i32> {
    let dir = global.dir.as_deref().unwrap_or_else(|| Path::new("."));
    let setup = (|| {
        Manifest::load(dir)?;
        let worker = manifest::load_worker(dir, global.worker.as_deref())?;
        let toolchain = toolchain::for_worker(&worker.config)?;
        // A proved build's pin is configuration: checked before anything is staged.
        if !args.simulated && worker.config.kind != WorkerKind::Fake {
            worker.config.proof_pin()?;
        }
        anyhow::Ok((worker, toolchain))
    })();
    let (worker, toolchain) = match setup {
        Ok(found) => found,
        Err(error) => return write_error(output, global.json, EXIT_USAGE, &error),
    };
    match gate_with(dir, args, worker.config.kind, &*toolchain) {
        Ok(mut report) => {
            report.name_worker(&worker);
            report.write(&mut *output, global.json)?;
            Ok(report.exit_code())
        }
        Err(error) if is_worker_unavailable(&error) => {
            write_error(output, global.json, EXIT_WORKER, &error)
        }
        Err(error) => write_error(output, global.json, EXIT_USAGE, &error),
    }
}

fn write_error(
    output: &mut impl Write,
    json: bool,
    code: i32,
    error: &anyhow::Error,
) -> Result<i32> {
    if json {
        writeln!(
            output,
            "{}",
            json!({ "error": format!("{error:#}"), "honesty": [NOT_PROVED] })
        )?;
    } else {
        eprintln!("error: {error:#}");
        writeln!(output, "{NOT_PROVED}")?;
    }
    Ok(code)
}

fn is_worker_unavailable(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| cause.is::<WorkerUnavailable>())
}

/// Runs every check against `toolchain` and returns the report.
///
/// Only a lost or unavailable worker is an error; every other problem fails its check.
/// Nothing is written to the project: a simulated gate never records a proved status.
pub fn gate_with(
    dir: &Path,
    args: &GateArgs,
    worker: WorkerKind,
    toolchain: &dyn Toolchain,
) -> Result<GateReport> {
    let manifest = Manifest::load(dir)?;
    // Every check must describe the project that was built: it is fingerprinted now and
    // again after the last check reads it.
    let snapshot = prove::project_fingerprint(dir).ok();
    let cases = read_cases(&dir.join(CASES_FILE)).and_then(|cases| {
        for (index, case) in cases.iter().enumerate() {
            case.validate(&manifest.func, &manifest.sig)
                .with_context(|| format!("{CASES_FILE}:{}: invalid case", index + 1))?;
        }
        Ok(cases)
    });
    let inventory = Inventory::read(&dir.join(WORKSPACE_DIR));
    let original = fs::read(manifest.original_path(dir))
        .map(|bytes| String::from_utf8_lossy(&bytes).into_owned())
        .unwrap_or_default();
    let findings = match &inventory {
        Ok(inventory) => literals::scan(
            &inventory.port_sources,
            cases.as_deref().unwrap_or_default(),
            &original,
            CASES_FILE,
        ),
        Err(_) => Vec::new(),
    };

    let mode = if args.simulated {
        BuildMode::Unproved
    } else {
        BuildMode::Proved
    };
    let seed = HeldOutSeed::new(args);
    let (held_out, build, recheck) =
        check_held_out(dir, &manifest, &cases, args, seed, mode, toolchain)?;
    let recording = check_recording(dir, &manifest, recheck);
    let tables = check_tables(&cases, &inventory, &findings);
    let mut sources = check_sources(dir, &manifest, &inventory, &findings);
    let contracts = check_contracts(dir, &manifest, cases.as_deref().unwrap_or_default());
    if prove::project_fingerprint(dir).ok() != snapshot {
        sources = Check::fail(
            "sources",
            format!(
                "{CONTRACTS_FILE} or {WORKSPACE_DIR}/ changed while the gate ran, so the checks \
                 and the build may describe different projects; rerun the gate"
            ),
        );
    }
    let verdict = check_verdict(
        args.simulated,
        worker,
        &build,
        contracts.passed(),
        recording.passed() && sources.passed(),
        &manifest.port.axioms,
    );

    let behavior = if [&recording, &held_out, &tables, &sources]
        .iter()
        .all(|check| check.passed())
    {
        Behavior::Pass
    } else {
        Behavior::Fail
    };
    let verification = if args.simulated || worker == WorkerKind::Fake {
        Verification::Simulated
    } else if verdict.passed() {
        Verification::Proved
    } else {
        Verification::Failed
    };
    let mut report = Report::new(behavior, verification);
    report.checked = build.report.as_ref().and_then(|build| build.checked);
    Ok(GateReport {
        checks: vec![recording, held_out, tables, sources, contracts, verdict],
        report,
        held_out_seed: seed,
    })
}

/// What running the original again on the recorded inputs showed.
enum Recheck {
    /// It gave every recorded answer again.
    Confirmed,
    /// It now answers this recorded input differently.
    Drift(String),
    /// The recorded answers could not be checked, for this reason.
    Unconfirmed(String),
}

fn check_recording(dir: &Path, manifest: &Manifest, recheck: Recheck) -> Check {
    const NAME: &str = "recording";
    match record::check_lock(dir, manifest) {
        Ok(stale) if stale.is_empty() => match recheck {
            Recheck::Confirmed => Check::pass(
                NAME,
                "lock matches cases, original, signature, driver and seed",
            ),
            Recheck::Drift(drift) => Check::fail(
                NAME,
                format!("the original no longer gives the recorded answer: {drift}"),
            ),
            Recheck::Unconfirmed(reason) => Check::fail(
                NAME,
                format!("the recorded answers could not be confirmed: {reason}"),
            ),
        },
        Ok(stale) => Check::fail(
            NAME,
            format!(
                "stale recording: {} changed; rerun `rattle-anything record`",
                stale.join(", ")
            ),
        ),
        Err(error) => Check::fail(NAME, format!("{error:#}")),
    }
}

/// The harness build used by the replay, and whether its binary answered every input.
#[derive(Default)]
struct Build {
    report: Option<BuildReport>,
    replayed: bool,
}

fn check_held_out(
    dir: &Path,
    manifest: &Manifest,
    cases: &Result<Vec<Case>>,
    args: &GateArgs,
    seed: HeldOutSeed,
    mode: BuildMode,
    toolchain: &dyn Toolchain,
) -> Result<(Check, Build, Recheck)> {
    const NAME: &str = "held-out";
    // Every failure keeps the seed, so the run can be repeated.
    let repeat = format!("{seed}; repeat with --held-out-seed {}", seed.seed);
    let failed = |detail: String| Check::fail(NAME, format!("{detail}\n{repeat}"));
    let mut build = Build::default();
    let cases = match cases {
        Ok(cases) => cases,
        Err(error) => {
            return Ok((
                failed(format!("cannot read the recording: {error:#}")),
                build,
                Recheck::Unconfirmed("the recording cannot be read".into()),
            ));
        }
    };
    let sig = &manifest.sig;
    let limit = args
        .held_out
        .map(|count| usize::try_from(count).unwrap_or(usize::MAX));
    let unseen = domain::held_out(sig, cases, limit, seed.seed);
    let scope = match domain::domain_size(sig) {
        Some(size) if size == (cases.len() + unseen.len()) as u128 => {
            "every input in the domain".to_owned()
        }
        _ => format!(
            "{seed}, boundaries and ±1; repeat with --held-out-seed {}",
            seed.seed
        ),
    };
    // Recorded inputs are evaluated again so a matching port is checked on the whole sample.
    let inputs: Vec<_> = cases
        .iter()
        .map(|case| case.args.clone())
        .chain(unseen)
        .collect();
    let expected = match drivers::evaluate(dir, manifest, &inputs) {
        Ok(expected) => expected,
        Err(error) => {
            let reason = format!("the original failed when run again: {error:#}");
            return Ok((
                failed(format!("the original failed: {error:#}")),
                build,
                Recheck::Unconfirmed(reason),
            ));
        }
    };
    // Fresh answers for recorded inputs must equal the recording, whatever the lock says.
    let drift = cases
        .iter()
        .zip(&expected)
        .find(|(recorded, fresh)| recorded.outcome != fresh.outcome)
        .map_or(Recheck::Confirmed, |(recorded, fresh)| {
            Recheck::Drift(format!(
                "{}({}): recorded {}, now {}",
                recorded.func,
                wire_args(&recorded.args),
                outcome_text(&recorded.outcome),
                outcome_text(&fresh.outcome)
            ))
        });

    let fail = |stage: &str, error: anyhow::Error| -> Result<Check> {
        if is_worker_unavailable(&error) {
            Err(error)
        } else {
            Ok(failed(format!("{stage}: {error:#}")))
        }
    };
    // The toolchain refuses `..` in workspace paths, so a relative `-C ../proj` is resolved first.
    let staged = dir
        .canonicalize()
        .map_err(anyhow::Error::from)
        .and_then(|dir| toolchain.stage(&dir.join(WORKSPACE_DIR)));
    let mut staged = match staged {
        Ok(staged) => staged,
        Err(error) => return Ok((fail("staging the workspace", error)?, build, drift)),
    };
    let report = match staged.build(mode) {
        Ok(report) => report,
        Err(error) => return Ok((fail("building the harness", error)?, build, drift)),
    };
    let success = report.success;
    let log = report.log.trim_end().to_owned();
    build.report = Some(report);
    if !success {
        return Ok((
            Check::fail(NAME, format!("harness build failed\n{repeat}\n{log}")),
            build,
            drift,
        ));
    }
    let results = match compare::replay(&*staged, sig, &expected) {
        Ok(results) => results,
        Err(error) => return Ok((fail("replaying inputs", error)?, build, drift)),
    };
    build.replayed = true;

    let (recorded, held_out) = results.split_at(cases.len());
    let matched = |part: &[compare::CaseReplay<'_>]| part.iter().filter(|r| r.matches()).count();
    let mut detail = format!(
        "{}/{} recorded and {}/{} held-out inputs match the original ({scope})",
        matched(recorded),
        recorded.len(),
        matched(held_out),
        held_out.len(),
    );
    let Some(mismatch) = results.iter().find(|result| !result.matches()) else {
        return Ok((Check::pass(NAME, detail), build, drift));
    };
    let case = mismatch.case;
    let original = outcome_text(&case.outcome);
    let port = match mismatch.port {
        Outcome::Ok(value) => format!("ok {value}"),
        Outcome::Skip => "skip".into(),
        Outcome::Abort => "abort".into(),
        Outcome::Overflow => "overflow".into(),
        Outcome::Timeout => "timeout".into(),
        Outcome::Crash(signal) => format!("crash (signal {signal})"),
    };
    detail.push_str(&format!(
        "\nfirst mismatch: {}({}): original {original}, port {port}",
        case.func,
        wire_args(&case.args)
    ));
    Ok((Check::fail(NAME, detail), build, drift))
}

fn outcome_text(outcome: &OriginalOutcome) -> String {
    match outcome {
        OriginalOutcome::Ok(value) => format!("ok {value}"),
        OriginalOutcome::Error(error) => format!("error {error:?}"),
    }
}

fn check_tables(
    cases: &Result<Vec<Case>>,
    inventory: &Result<Inventory>,
    findings: &[Finding],
) -> Check {
    const NAME: &str = "tables";
    if let Err(error) = cases {
        return Check::fail(NAME, format!("cannot read the recording: {error:#}"));
    }
    let inventory = match inventory {
        Ok(inventory) => inventory,
        Err(error) => return Check::fail(NAME, format!("{error:#}")),
    };
    let tables: Vec<_> = findings
        .iter()
        .filter(|finding| finding.kind == FindingKind::Table)
        .collect();
    if tables.is_empty() {
        return Check::pass(
            NAME,
            format!(
                "no recorded answers spelled out in {} port source(s)",
                inventory.port_sources.len()
            ),
        );
    }
    // A table fails even when held-out inputs cover the whole domain.
    Check::fail(
        NAME,
        listed(
            "the port spells out recorded answers",
            tables.iter().map(|finding| describe(finding)),
        ),
    )
}

fn check_sources(
    dir: &Path,
    manifest: &Manifest,
    inventory: &Result<Inventory>,
    findings: &[Finding],
) -> Check {
    const NAME: &str = "sources";
    let inventory = match inventory {
        Ok(inventory) => inventory,
        Err(error) => return Check::fail(NAME, format!("{error:#}")),
    };
    let contracts = if dir.join(CONTRACTS_FILE).exists() {
        match ContractSet::load(dir) {
            Ok(contracts) => contracts,
            Err(error) => return Check::fail(NAME, format!("{error:#}")),
        }
    } else {
        ContractSet::default()
    };
    let mut generated =
        match scaffold::render(&manifest.func, &manifest.sig, &manifest.port, &contracts) {
            Ok(files) => files,
            Err(error) => return Check::fail(NAME, format!("rendering the scaffold: {error:#}")),
        };
    generated.retain(|path, _| !scaffold::is_user_owned(path));

    let mut problems = inventory.problems.clone();
    for (path, bytes) in &inventory.others {
        match generated.get(path) {
            Some(expected) if expected.as_bytes() == bytes.as_slice() => {}
            Some(_) => problems.push(format!(
                "{WORKSPACE_DIR}/{path}: differs from `rattle-anything scaffold` output"
            )),
            None => problems.push(format!("{WORKSPACE_DIR}/{path}: stray file")),
        }
    }
    for path in generated.keys() {
        if !inventory.others.iter().any(|(other, _)| other == path) {
            problems.push(format!("{WORKSPACE_DIR}/{path}: missing"));
        }
    }
    problems.extend(
        findings
            .iter()
            .filter(|finding| finding.kind == FindingKind::Forbidden)
            .map(|finding| format!("{} (forbidden in the port)", describe(finding))),
    );
    if problems.is_empty() {
        Check::pass(
            NAME,
            format!(
                "{} generated file(s) equal scaffold output; {} port file(s) are yours",
                generated.len(),
                inventory.user_files
            ),
        )
    } else {
        Check::fail(
            NAME,
            listed("the workspace differs from scaffold", problems.into_iter()),
        )
    }
}

// Lists the accepted clauses and their pinning, so a weak contract is visible in the gate.
fn check_contracts(dir: &Path, manifest: &Manifest, cases: &[Case]) -> Check {
    const NAME: &str = "contracts";
    match contract::verify_frozen(dir).and_then(|()| ContractSet::load(dir)) {
        Ok(contracts) => {
            // The gate never marks a clause proved: any `[proved]` label is stored evidence.
            let (clauses, pinning) =
                infer::accepted_summary(&manifest.sig, cases, &contracts, false);
            let mut detail = format!(
                "{} accepted clause(s) installed verbatim; hashes match; pinning (accepted) {}",
                clauses.len(),
                pinning.summary()
            );
            for clause in clauses {
                detail.push('\n');
                detail.push_str(&clause);
            }
            Check::pass(NAME, detail)
        }
        Err(error) => Check::fail(NAME, format!("{error:#}")),
    }
}

fn check_verdict(
    simulated: bool,
    worker: WorkerKind,
    build: &Build,
    contracts: bool,
    sources: bool,
    axioms: &[String],
) -> Check {
    const NAME: &str = "verdict";
    if simulated {
        return Check {
            name: NAME,
            status: Status::Skip,
            detail: "--simulated checks behavior only; no verdict".into(),
        };
    }
    let failure = if worker == WorkerKind::Fake {
        Some("the fake toolchain cannot prove anything; use a real worker".to_owned())
    } else {
        match &build.report {
            None => Some("no harness was built".to_owned()),
            Some(report) if !report.success => Some("the proved build failed".to_owned()),
            Some(report) if !report.real_proved => {
                Some("the build was not a full proved build of //harness:harness".to_owned())
            }
            Some(_) if !build.replayed => Some("the proved binary was not replayed".to_owned()),
            Some(_) if !contracts => Some("the proved contracts are not frozen".to_owned()),
            Some(_) if !sources => {
                Some("the recording or the port sources failed their checks".to_owned())
            }
            Some(_) => None,
        }
    };
    match failure {
        Some(reason) => Check::fail(NAME, reason),
        None => {
            let report = build.report.as_ref();
            let id = report
                .map(|report| report.build_id.as_str())
                .unwrap_or_default();
            let revision = report
                .and_then(|report| report.revision.as_deref())
                .unwrap_or("unknown");
            let compiler = report
                .and_then(|report| report.compiler.as_deref())
                .unwrap_or("unknown");
            let prechecked = report
                .and_then(|report| report.prechecked.as_deref())
                .and_then(|prechecked| prechecked.split_once(' '))
                .map(|(count, digest)| {
                    format!("; trusted {count} prechecked proof archives, sha256 {digest}")
                })
                .unwrap_or_default();
            let assumed = if axioms.is_empty() {
                String::new()
            } else {
                format!("; assuming the axioms {}", axioms.join(", "))
            };
            Check::pass(
                NAME,
                format!(
                    "proved build {id} is the binary that was replayed; Rattle {revision}, \
                     compiler sha256 {compiler}{prechecked}{assumed}"
                ),
            )
        }
    }
}

fn describe(finding: &Finding) -> String {
    format!(
        "{}:{}: {}",
        finding.file.display(),
        finding.line,
        finding.evidence
    )
}

fn listed(heading: &str, items: impl Iterator<Item = String>) -> String {
    let items: Vec<_> = items.collect();
    let mut text = heading.to_owned();
    for item in items.iter().take(SHOWN_FINDINGS) {
        text.push('\n');
        text.push_str(item);
    }
    if items.len() > SHOWN_FINDINGS {
        text.push_str(&format!("\nand {} more", items.len() - SHOWN_FINDINGS));
    }
    text
}

/// Every file under `rattle/`, split into the user's port files and everything else.
struct Inventory {
    /// `port/src/**/*.rt`, keyed by project-relative path, for the literal scan.
    port_sources: Vec<(PathBuf, String)>,
    /// Count of files matching the user-owned port globs.
    user_files: usize,
    /// Workspace-relative path and bytes of every file outside the user-owned globs.
    others: Vec<(String, Vec<u8>)>,
    /// Entries that fail regardless of content.
    problems: Vec<String>,
}

impl Inventory {
    fn read(workspace: &Path) -> Result<Self> {
        let metadata = fs::symlink_metadata(workspace).with_context(|| {
            format!(
                "{} not found; run `rattle-anything scaffold`",
                workspace.display()
            )
        })?;
        anyhow::ensure!(
            metadata.is_dir(),
            "{} is not a directory",
            workspace.display()
        );
        let mut inventory = Self {
            port_sources: Vec::new(),
            user_files: 0,
            others: Vec::new(),
            problems: Vec::new(),
        };
        inventory.walk(workspace, "")?;
        Ok(inventory)
    }

    fn walk(&mut self, directory: &Path, prefix: &str) -> Result<()> {
        let mut entries = fs::read_dir(directory)
            .with_context(|| format!("reading {}", directory.display()))?
            .collect::<io::Result<Vec<_>>>()?;
        entries.sort_by_key(|entry| entry.file_name());
        for entry in entries {
            let name = entry.file_name();
            let Some(name) = name.to_str() else {
                self.problems.push(format!(
                    "{WORKSPACE_DIR}/{prefix}{}: name is not UTF-8",
                    name.to_string_lossy()
                ));
                continue;
            };
            let relative = format!("{prefix}{name}");
            let shown = format!("{WORKSPACE_DIR}/{relative}");
            let kind = entry.file_type()?;
            if kind.is_dir() {
                if name == "lemmas" {
                    self.problems
                        .push(format!("{shown}/: lemmas directories are not allowed"));
                }
                self.walk(&entry.path(), &format!("{relative}/"))?;
            } else if !kind.is_file() {
                self.problems.push(format!("{shown}: not a regular file"));
            } else if name == FINDER_METADATA {
                // Finder writes this on macOS; staging never copies it.
                continue;
            } else if name.ends_with(".verdict.axioms") {
                self.problems
                    .push(format!("{shown}: axioms files are not allowed"));
            } else if is_user_glob(&relative) {
                self.user_files += 1;
                if relative.starts_with("port/src/") {
                    match String::from_utf8(fs::read(entry.path())?) {
                        Ok(text) => self.port_sources.push((PathBuf::from(&shown), text)),
                        Err(error) => self.problems.push(format!(
                            "{shown}: not valid UTF-8 (at byte {})",
                            error.utf8_error().valid_up_to()
                        )),
                    }
                }
            } else {
                self.others.push((relative, fs::read(entry.path())?));
            }
        }
        Ok(())
    }
}

/// Folder metadata Finder writes on macOS; not part of the workspace.
const FINDER_METADATA: &str = ".DS_Store";

/// The user's port globs: `port/src/**/*.rt`, `port/specs/**/*.antt`, `port/proofs/**/*.antt`.
fn is_user_glob(path: &str) -> bool {
    (path.starts_with("port/src/") && path.ends_with(".rt"))
        || ((path.starts_with("port/specs/") || path.starts_with("port/proofs/"))
            && path.ends_with(".antt"))
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};
    use std::collections::HashSet;
    use std::rc::Rc;

    use super::*;
    use crate::manifest::{Checked, WorkerConfig};
    use crate::model::{ScalarType, Value};
    use crate::report::SIMULATED;
    use crate::selftest::{self, Project, port_lib};
    use crate::toolchain::fake::Fake;
    use crate::toolchain::{PortOutcome, Staged};

    fn fake() -> Fake {
        Fake::new(&WorkerConfig::new(WorkerKind::Fake)).unwrap()
    }

    fn args(simulated: bool, held_out: Option<u64>) -> GateArgs {
        GateArgs {
            simulated,
            held_out,
            held_out_seed: None,
        }
    }

    fn gate(dir: &Path, args: &GateArgs) -> GateReport {
        gate_with(dir, args, WorkerKind::Fake, &fake()).unwrap()
    }

    fn check<'a>(report: &'a GateReport, name: &str) -> &'a Check {
        report
            .checks
            .iter()
            .find(|check| check.name == name)
            .unwrap()
    }

    fn text(report: &GateReport) -> String {
        let mut bytes = Vec::new();
        report.write(&mut bytes, false).unwrap();
        String::from_utf8(bytes).unwrap()
    }

    /// A recorded, scaffolded, inferred and accepted honest `max` project.
    fn accepted() -> Project {
        let project = Project::max().unwrap();
        project.accept().unwrap();
        project
    }

    #[test]
    fn honest_port_passes_simulated_gate_on_every_input() {
        let project = accepted();
        let report = gate(project.path(), &args(true, None));
        assert!(report.failed().is_empty(), "{}", text(&report));
        assert_eq!(report.exit_code(), EXIT_PASS);
        assert_eq!(
            report.checks.iter().map(|c| c.name).collect::<Vec<_>>(),
            CHECKS
        );
        assert_eq!(check(&report, "verdict").status, Status::Skip);
        assert!(
            check(&report, "held-out")
                .detail
                .starts_with("256/256 recorded and 65280/65280 held-out inputs match")
        );
        let output = text(&report);
        assert!(output.contains("behavior: pass\nverification: simulated\n"));
        assert!(output.ends_with(&format!("{SIMULATED}\n{NOT_PROVED}\n")));
        // Nothing is written: a simulated gate never records a proved status.
        let contracts = ContractSet::load(project.path()).unwrap();
        assert!(
            contracts
                .clauses
                .iter()
                .all(|clause| clause.status() != crate::model::ClauseStatus::Proved)
        );
    }

    #[test]
    fn project_path_with_parent_components_passes() {
        let project = accepted();
        let path = project.path();
        let indirect = path.join("..").join(path.file_name().unwrap());
        let report = gate(&indirect, &args(true, Some(64)));
        assert!(report.failed().is_empty(), "{}", text(&report));
    }

    #[test]
    fn plain_gate_on_the_fake_fails_only_at_verdict() {
        let project = accepted();
        let report = gate(project.path(), &args(false, Some(64)));
        assert_eq!(report.failed(), ["verdict"], "{}", text(&report));
        assert_eq!(report.exit_code(), EXIT_FAIL);
        assert_eq!(report.report.behavior, Behavior::Pass);
        assert_eq!(report.report.verification, Verification::Simulated);
        let output = text(&report);
        assert!(output.contains(SIMULATED) && output.contains(NOT_PROVED));
    }

    #[test]
    fn cli_gate_exits_one_at_verdict_and_prints_json() {
        let project = accepted();
        let global = Global {
            dir: Some(project.path().to_owned()),
            worker: Some("fake".into()),
            json: true,
        };
        let mut bytes = Vec::new();
        let code = run_to(&global, &args(false, Some(16)), &mut bytes).unwrap();
        assert_eq!(code, EXIT_FAIL);
        let data: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(data["behavior"], "pass");
        assert_eq!(data["verification"], "simulated");
        assert_eq!(data["honesty"], json!([SIMULATED, NOT_PROVED]));
        let statuses: Vec<_> = data["checks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|check| (check["name"].clone(), check["status"].clone()))
            .collect();
        assert_eq!(statuses.len(), 6);
        assert_eq!(statuses[5], (json!("verdict"), json!("fail")));
        assert!(statuses[..5].iter().all(|(_, status)| status == "pass"));
    }

    #[test]
    fn missing_project_is_a_usage_error() {
        let temp = tempfile::tempdir().unwrap();
        let global = Global {
            dir: Some(temp.path().to_owned()),
            worker: Some("fake".into()),
            json: false,
        };
        let mut bytes = Vec::new();
        assert_eq!(
            run_to(&global, &args(true, None), &mut bytes).unwrap(),
            EXIT_USAGE
        );
        assert_eq!(String::from_utf8(bytes).unwrap(), format!("{NOT_PROVED}\n"));
    }

    struct Mock {
        proved: bool,
        replay_fails: bool,
        built: Cell<usize>,
        /// Every input line replayed, in order.
        replayed: Rc<RefCell<Vec<String>>>,
    }

    struct MockStage {
        proved: bool,
        replay_fails: bool,
        mode: Option<BuildMode>,
        replayed: Rc<RefCell<Vec<String>>>,
    }

    impl Toolchain for Mock {
        fn stage(&self, _workspace: &Path) -> Result<Box<dyn Staged>> {
            self.built.set(self.built.get() + 1);
            Ok(Box::new(MockStage {
                proved: self.proved,
                replay_fails: self.replay_fails,
                mode: None,
                replayed: Rc::clone(&self.replayed),
            }))
        }
    }

    impl Staged for MockStage {
        fn build(&mut self, mode: BuildMode) -> Result<BuildReport> {
            let real_proved = self.proved && mode == BuildMode::Proved;
            self.mode = Some(mode);
            Ok(BuildReport {
                success: true,
                log: String::new(),
                open_goals: String::new(),
                real_proved,
                build_id: "stage-1".into(),
                checked: Some(Checked::Off),
                revision: real_proved.then(|| "ab".repeat(20)),
                compiler: real_proved.then(|| "cd".repeat(32)),
                prechecked: None,
            })
        }

        fn run_cases(&self, lines: &[String], result: ScalarType) -> Result<Vec<PortOutcome>> {
            assert_eq!(result, ScalarType::U8);
            anyhow::ensure!(!self.replay_fails, "harness response garbled");
            self.replayed.borrow_mut().extend_from_slice(lines);
            Ok(lines
                .iter()
                .map(|line| {
                    let max = line
                        .split(' ')
                        .map(|word| word.parse::<u64>().unwrap())
                        .max()
                        .unwrap();
                    PortOutcome::Ok(Value::UInt(max))
                })
                .collect())
        }
    }

    fn mock(proved: bool, replay_fails: bool) -> Mock {
        Mock {
            proved,
            replay_fails,
            built: Cell::new(0),
            replayed: Rc::default(),
        }
    }

    #[test]
    fn verdict_names_the_axioms_the_port_allows() {
        let project = accepted();
        let dir = project.path();
        let path = dir.join(manifest::MANIFEST_FILE);
        let mut text_now = fs::read_to_string(&path).unwrap();
        text_now.push_str("\n[port]\naxioms = [\"Prim.Axiom.lem\"]\n");
        fs::write(&path, text_now).unwrap();
        let loaded = Manifest::load(dir).unwrap();
        let contracts = ContractSet::load(dir).unwrap();
        let files = scaffold::render(&loaded.func, &loaded.sig, &loaded.port, &contracts).unwrap();
        for (file, content) in files {
            if !scaffold::is_user_owned(&file) {
                fs::write(dir.join(scaffold::WORKSPACE_DIR).join(file), content).unwrap();
            }
        }

        let plain = args(false, Some(32));
        let report = gate_with(dir, &plain, WorkerKind::Local, &mock(true, false)).unwrap();
        assert!(report.failed().is_empty(), "{}", text(&report));
        let verdict = &check(&report, "verdict").detail;
        assert!(
            verdict.contains("; assuming the axioms Prim.Axiom.lem"),
            "{verdict}"
        );
    }

    #[test]
    fn verdict_needs_a_real_proved_build_whose_binary_is_replayed() {
        let project = accepted();
        let plain = args(false, Some(32));

        let toolchain = mock(true, false);
        let report = gate_with(project.path(), &plain, WorkerKind::Local, &toolchain).unwrap();
        assert!(report.failed().is_empty(), "{}", text(&report));
        assert_eq!(toolchain.built.get(), 1);
        assert_eq!(report.report.verification, Verification::Proved);
        assert_eq!(report.report.checked, Some(Checked::Off));
        let output = text(&report);
        assert!(output.contains("verification: proved\nchecked: off\n"));
        assert!(output.ends_with(&format!("{NOT_PROVED}\n")));
        assert!(!output.contains(SIMULATED));
        let contracts = &check(&report, "contracts").detail;
        assert!(contracts.contains("; pinning (accepted) "), "{contracts}");
        assert!(contracts.contains("\nensures { "), "{contracts}");
        let revision = "ab".repeat(20);
        let verdict = &check(&report, "verdict").detail;
        assert!(verdict.contains(&revision), "{output}");
        assert!(
            verdict.contains(&format!("compiler sha256 {}", "cd".repeat(32))),
            "{output}"
        );
        let mut named = report.clone();
        named.name_worker(&ResolvedWorker {
            name: "box".into(),
            source: manifest::WorkerSource::Env,
            file: Some(PathBuf::from(
                "/home/me/.config/rattle-anything/config.toml",
            )),
            config: WorkerConfig {
                host: Some("build@box".into()),
                rattle_root: Some("/opt/rattle".into()),
                ..WorkerConfig::new(WorkerKind::Ssh)
            },
        });
        let verdict = &check(&named, "verdict").detail;
        assert!(
            verdict.ends_with(
                "; worker box (from RATTLE_ANYTHING_WORKER; defined in \
                 /home/me/.config/rattle-anything/config.toml; kind ssh, host build@box, \
                 rattle_root /opt/rattle)"
            ),
            "{verdict}"
        );

        let report = gate_with(
            project.path(),
            &plain,
            WorkerKind::Local,
            &mock(false, false),
        )
        .unwrap();
        assert_eq!(report.failed(), ["verdict"]);
        assert!(
            check(&report, "verdict")
                .detail
                .contains("not a full proved build")
        );
        assert_eq!(report.report.verification, Verification::Failed);

        let report =
            gate_with(project.path(), &plain, WorkerKind::Local, &mock(true, true)).unwrap();
        assert_eq!(report.failed(), ["held-out", "verdict"]);
        assert!(check(&report, "verdict").detail.contains("not replayed"));

        // A simulated gate on a real worker builds the fast harness and gives no verdict.
        let report = gate_with(
            project.path(),
            &args(true, Some(32)),
            WorkerKind::Local,
            &mock(true, false),
        )
        .unwrap();
        assert!(report.failed().is_empty());
        assert_eq!(report.report.verification, Verification::Simulated);
        assert_eq!(check(&report, "verdict").status, Status::Skip);
    }

    #[test]
    fn recording_fails_when_the_original_no_longer_gives_a_recorded_answer() {
        let project = accepted();
        let dir = project.path();
        let manifest = Manifest::load(dir).unwrap();
        let mut cases = read_cases(&dir.join(CASES_FILE)).unwrap();
        let edited = cases
            .iter_mut()
            .find(|case| case.outcome != OriginalOutcome::Ok(Value::UInt(0)))
            .unwrap();
        edited.outcome = OriginalOutcome::Ok(Value::UInt(0));
        crate::model::write_cases(&dir.join(CASES_FILE), &cases).unwrap();
        let lock = manifest::Lock::load(dir).unwrap();
        manifest::Lock::for_cases(
            &cases,
            &fs::read(manifest.original_path(dir)).unwrap(),
            &manifest.sig,
            drivers::driver_bytes(manifest.lang),
            lock.seed,
        )
        .unwrap()
        .save(&dir.join(manifest::LOCK_FILE))
        .unwrap();
        let report = gate(dir, &args(true, Some(8)));
        assert!(report.failed().contains(&"recording"), "{}", text(&report));
        assert!(
            check(&report, "recording")
                .detail
                .contains("no longer gives the recorded answer"),
            "{}",
            text(&report)
        );
    }

    #[test]
    fn recording_fails_when_the_original_cannot_be_run_again() {
        let project = accepted();
        let dir = project.path();
        let manifest = Manifest::load(dir).unwrap();
        // The same answers as recorded, until a `crash` file appears beside the original.
        let original = "import os\n\ndef max(x, y):\n    if os.path.exists(\"crash\"):\n        \
                        os._exit(3)\n    return x if x > y else y\n";
        fs::write(manifest.original_path(dir), original).unwrap();
        let cases = read_cases(&dir.join(CASES_FILE)).unwrap();
        let lock = manifest::Lock::load(dir).unwrap();
        manifest::Lock::for_cases(
            &cases,
            original.as_bytes(),
            &manifest.sig,
            drivers::driver_bytes(manifest.lang),
            lock.seed,
        )
        .unwrap()
        .save(&dir.join(manifest::LOCK_FILE))
        .unwrap();
        let report = gate(dir, &args(true, Some(8)));
        assert!(report.failed().is_empty(), "{}", text(&report));

        fs::write(manifest.original_path(dir).with_file_name("crash"), "").unwrap();
        let report = gate(dir, &args(true, Some(8)));
        assert_eq!(
            report.failed(),
            ["recording", "held-out"],
            "{}",
            text(&report)
        );
        assert!(
            check(&report, "recording")
                .detail
                .starts_with("the recorded answers could not be confirmed: the original failed"),
            "{}",
            text(&report)
        );
    }

    #[test]
    fn verdict_fails_when_the_sources_fail() {
        let project = accepted();
        fs::write(project.path().join(WORKSPACE_DIR).join("stray.txt"), "x").unwrap();
        let report = gate_with(
            project.path(),
            &args(false, Some(8)),
            WorkerKind::Local,
            &mock(true, false),
        )
        .unwrap();
        assert_eq!(report.failed(), ["sources", "verdict"]);
        assert!(check(&report, "verdict").detail.contains("port sources"));
        assert_eq!(report.report.verification, Verification::Failed);
    }

    /// Adds a port file while the harness builds, as a concurrent edit would.
    struct Editing(Mock);

    struct EditingStage {
        inner: Box<dyn Staged>,
        file: PathBuf,
    }

    impl Toolchain for Editing {
        fn stage(&self, workspace: &Path) -> Result<Box<dyn Staged>> {
            Ok(Box::new(EditingStage {
                inner: self.0.stage(workspace)?,
                file: workspace.join("port/src/later.rt"),
            }))
        }
    }

    impl Staged for EditingStage {
        fn build(&mut self, mode: BuildMode) -> Result<BuildReport> {
            fs::write(&self.file, "pub fn later() -> u8 { 0 }\n")?;
            self.inner.build(mode)
        }

        fn run_cases(&self, lines: &[String], result: ScalarType) -> Result<Vec<PortOutcome>> {
            self.inner.run_cases(lines, result)
        }
    }

    #[test]
    fn nothing_is_proved_when_the_project_changes_while_the_gate_runs() {
        let project = accepted();
        let report = gate_with(
            project.path(),
            &args(false, Some(8)),
            WorkerKind::Local,
            &Editing(mock(true, false)),
        )
        .unwrap();
        assert_eq!(report.failed(), ["sources", "verdict"], "{}", text(&report));
        assert!(
            check(&report, "sources")
                .detail
                .contains("changed while the gate ran"),
            "{}",
            text(&report)
        );
        assert_eq!(report.report.verification, Verification::Failed);
        assert_eq!(report.report.behavior, Behavior::Fail);
    }

    #[test]
    fn verdict_fails_when_contracts_are_not_frozen() {
        let project = Project::max().unwrap();
        let report = gate_with(
            project.path(),
            &args(false, Some(8)),
            WorkerKind::Local,
            &mock(true, false),
        )
        .unwrap();
        assert_eq!(report.failed(), ["contracts", "verdict"]);
        assert!(check(&report, "verdict").detail.contains("not frozen"));
    }

    #[test]
    fn held_out_flags_limit_and_seed_the_sample() {
        let project = accepted();
        let recorded: Vec<String> = read_cases(&project.path().join(CASES_FILE))
            .unwrap()
            .iter()
            .map(|case| wire_args(&case.args))
            .collect();
        // The held-out inputs one simulated gate replays after the recorded ones.
        let sample = |seed: Option<u64>| {
            let toolchain = mock(false, false);
            let mut limited = args(true, Some(10));
            limited.held_out_seed = seed;
            let report =
                gate_with(project.path(), &limited, WorkerKind::Local, &toolchain).unwrap();
            assert!(report.failed().is_empty(), "{}", text(&report));
            let lines = toolchain.replayed.borrow().clone();
            assert_eq!(lines[..recorded.len()], recorded[..]);
            (report, lines[recorded.len()..].to_vec())
        };

        let (report, held_out) = sample(Some(7));
        assert_eq!(held_out.len(), 10);
        let detail = &check(&report, "held-out").detail;
        assert!(
            detail.starts_with("256/256 recorded and 10/10 held-out inputs match"),
            "{detail}"
        );
        assert!(
            detail.contains("seed 7 (fixed by --held-out-seed)"),
            "{detail}"
        );
        // A fixed seed replays the same inputs, none of them recorded; another seed differs.
        assert_eq!(sample(Some(7)).1, held_out);
        let recorded: HashSet<_> = recorded.iter().collect();
        assert!(held_out.iter().all(|line| !recorded.contains(line)));
        assert_ne!(sample(Some(8)).1, held_out);

        let mut bytes = Vec::new();
        report.write(&mut bytes, true).unwrap();
        let data: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(data["held_out_seed"], json!({"seed": 7, "fixed": true}));

        let (random, _) = sample(None);
        assert!(!random.held_out_seed.fixed);
        let shown = format!("seed {} (random)", random.held_out_seed.seed);
        assert!(check(&random, "held-out").detail.contains(&shown));

        // A failed replay still names the seed to repeat it with.
        let mut fixed = args(false, Some(10));
        fixed.held_out_seed = Some(7);
        let failed =
            gate_with(project.path(), &fixed, WorkerKind::Local, &mock(true, true)).unwrap();
        let detail = &check(&failed, "held-out").detail;
        assert!(
            detail.contains("seed 7 (fixed by --held-out-seed); repeat with --held-out-seed 7"),
            "{detail}"
        );
    }

    #[test]
    fn wrong_port_fails_held_out_with_the_first_mismatch() {
        let project = Project::max().unwrap();
        project.write(&port_lib(), selftest::WRONG).unwrap();
        project.accept().unwrap();
        let report = gate(project.path(), &args(true, Some(64)));
        assert_eq!(report.failed(), ["held-out"], "{}", text(&report));
        assert!(
            check(&report, "held-out")
                .detail
                .contains("first mismatch: max(")
        );
        assert_eq!(report.report.behavior, Behavior::Fail);
    }

    #[test]
    fn port_may_not_name_the_recording_or_use_forbidden_tokens() {
        let project = accepted();
        let port = project.read(&port_lib()).unwrap();
        for (extra, evidence) in [
            ("const R: &str = \"cases.jsonl\";\n", "cases.jsonl"),
            ("const R: &str = include_str!(\"x\");\n", "include_str!"),
            ("unsafe fn f() {}\n", "unsafe"),
            ("extern \"C\" { fn g(); }\n", "extern"),
        ] {
            project
                .write(&port_lib(), &format!("{port}{extra}"))
                .unwrap();
            let manifest = Manifest::load(project.path()).unwrap();
            let inventory = Inventory::read(&project.path().join(WORKSPACE_DIR));
            let findings = literals::scan(
                &inventory.as_ref().unwrap().port_sources,
                &[],
                "",
                CASES_FILE,
            );
            let check = check_sources(project.path(), &manifest, &inventory, &findings);
            assert_eq!(check.status, Status::Fail, "{extra}");
            assert!(
                check
                    .detail
                    .contains(&format!(": {evidence} (forbidden in the port)")),
                "{}",
                check.detail
            );
        }
    }

    #[test]
    fn user_globs_and_stray_files() {
        assert!(is_user_glob("port/src/lib.rt"));
        assert!(is_user_glob("port/src/a/b.rt"));
        assert!(is_user_glob("port/specs/Max.antt"));
        assert!(is_user_glob("port/proofs/Lib.antt"));
        assert!(!is_user_glob("port/src/x.rs"));
        assert!(!is_user_glob("port/specs/notes.txt"));
        assert!(!is_user_glob("port/BUILD.bazel"));
        assert!(!is_user_glob("harness/src/main.rs"));

        let project = accepted();
        project
            .write("rattle/port/specs/Max.antt", "-- spec\n")
            .unwrap();
        project
            .write("rattle/port/proofs/lemmas/L.antt", "-- lemma\n")
            .unwrap();
        project
            .write("rattle/guard/src/extra.rt", "pub fn e() {}\n")
            .unwrap();
        project.write("rattle/.DS_Store", "\0\0\0\x01Bud1").unwrap();
        project.write("rattle/port/src/.DS_Store", "Bud1").unwrap();
        fs::remove_file(project.path().join("rattle/.bazelversion")).unwrap();
        let manifest = Manifest::load(project.path()).unwrap();
        let inventory = Inventory::read(&project.path().join(WORKSPACE_DIR));
        let check = check_sources(project.path(), &manifest, &inventory, &[]);
        assert_eq!(check.status, Status::Fail);
        for problem in [
            "rattle/port/proofs/lemmas/: lemmas directories are not allowed",
            "rattle/guard/src/extra.rt: stray file",
            "rattle/.bazelversion: missing",
        ] {
            assert!(check.detail.contains(problem), "{}", check.detail);
        }
        assert!(!check.detail.contains("Max.antt"), "{}", check.detail);
        assert!(!check.detail.contains(".DS_Store"), "{}", check.detail);
    }

    #[test]
    fn port_sources_must_be_valid_utf8() {
        let project = accepted();
        let manifest = Manifest::load(project.path()).unwrap();
        let extra = Path::new("rattle/port/src/extra.rt");
        // The check, and the file's text as the literal scan would see it.
        let read = |bytes: &[u8]| {
            fs::write(project.path().join(extra), bytes).unwrap();
            let inventory = Inventory::read(&project.path().join(WORKSPACE_DIR));
            let check = check_sources(project.path(), &manifest, &inventory, &[]);
            let sources = inventory.unwrap().port_sources;
            let source = sources.into_iter().find(|(path, _)| path == extra);
            (check, source.map(|(_, text)| text))
        };

        let valid = "// café\npub fn unused() {}\n";
        let (check, text) = read(valid.as_bytes());
        assert_eq!(check.status, Status::Pass, "{}", check.detail);
        assert_eq!(text.as_deref(), Some(valid));

        let (check, text) = read(b"// caf\xe9\npub fn unused() {}\n");
        assert_eq!(check.status, Status::Fail);
        assert!(
            check
                .detail
                .contains("rattle/port/src/extra.rt: not valid UTF-8 (at byte 6)"),
            "{}",
            check.detail
        );
        assert_eq!(text, None);
    }
}
