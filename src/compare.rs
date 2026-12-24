//! Replay a recording against a staged port.

use std::io::{self, Write};
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use crate::cli::{CompareArgs, EXIT_FAIL, EXIT_PASS, EXIT_USAGE, EXIT_WORKER, Global};
use crate::manifest::{self, Manifest, WorkerKind};
use crate::model::{
    CASES_FILE, CONTRACTS_FILE, Case, ClauseStatus, ContractSet, OriginalOutcome, Outcome, Sig,
    read_cases, wire_args,
};
use crate::report::{Behavior, NOT_PROVED, Report, Verification};
use crate::scaffold::WORKSPACE_DIR;
use crate::toolchain::{self, BuildMode, BuildReport, Staged, Toolchain, WorkerUnavailable};
use crate::{contract, prove, record};

/// The observed port outcome for one recorded or held-out case.
#[derive(Debug)]
pub struct CaseReplay<'a> {
    /// Original call and its expected outcome.
    pub case: &'a Case,
    /// Outcome returned by the port harness.
    pub port: Outcome,
}

impl CaseReplay<'_> {
    /// Whether the port and the original agree under the shared outcome rules.
    pub fn matches(&self) -> bool {
        self.port.matches(&self.case.outcome)
    }
}

/// Replays validated cases on an already built stage, returning one result per input in order.
///
/// The same stage can be used for recorded and held-out cases. The worker receives only
/// arguments, and each outcome is matched locally against its original case.
pub fn replay<'a>(
    staged: &dyn Staged,
    sig: &Sig,
    cases: &'a [Case],
) -> Result<Vec<CaseReplay<'a>>> {
    let lines: Vec<_> = cases.iter().map(|case| wire_args(&case.args)).collect();
    let outcomes = staged.run_cases(&lines, sig.result())?;
    ensure!(
        outcomes.len() == cases.len(),
        "harness returned {} outcomes for {} cases",
        outcomes.len(),
        cases.len()
    );
    Ok(cases
        .iter()
        .zip(outcomes)
        .map(|(case, port)| CaseReplay { case, port })
        .collect())
}

/// Implements the `compare` subcommand.
pub fn run(global: &Global, args: &CompareArgs) -> Result<i32> {
    run_to(global, args, &mut io::stdout().lock())
}

fn run_to(global: &Global, args: &CompareArgs, output: &mut impl Write) -> Result<i32> {
    match compare(global, args, output) {
        Ok(code) => Ok(code),
        Err(error) => write_error(
            output,
            global.json,
            error_code(&error, EXIT_USAGE),
            None,
            &format!("{error:#}"),
        ),
    }
}

fn compare(global: &Global, args: &CompareArgs, output: &mut impl Write) -> Result<i32> {
    let dir = global.dir.as_deref().unwrap_or_else(|| Path::new("."));
    let manifest = Manifest::load(dir)?;
    let lock = dir.join(manifest::LOCK_FILE);
    ensure!(
        lock.try_exists()?,
        "{} not found; run `rattle-anything record` first",
        lock.display()
    );
    let stale = record::check_lock(dir, &manifest).context("checking the recording lock")?;
    if !stale.is_empty() {
        return write_error(
            output,
            global.json,
            EXIT_FAIL,
            None,
            &format!(
                "stale recording: {} changed; rerun `rattle-anything record`",
                stale.join(", ")
            ),
        );
    }

    let path = dir.join(CASES_FILE);
    let cases = read_cases(&path)?;
    ensure!(!cases.is_empty(), "{} is empty", path.display());
    let (first_line, selected) = if let Some(number) = args.case {
        let line = usize::try_from(number)
            .ok()
            .filter(|line| (1..=cases.len()).contains(line))
            .with_context(|| format!("--case must be in 1..={}, got {number}", cases.len()))?;
        (line, &cases[line - 1..line])
    } else {
        (1, cases.as_slice())
    };
    for (index, case) in selected.iter().enumerate() {
        case.validate(&manifest.func, &manifest.sig)
            .with_context(|| format!("{}:{}: invalid case", path.display(), first_line + index))?;
    }

    let workspace = dir.join(WORKSPACE_DIR);
    ensure!(
        workspace.is_dir(),
        "{} not found; run `rattle-anything scaffold` first",
        workspace.display()
    );
    let worker = manifest::load_worker(dir, global.worker.as_deref())?;
    let toolchain = toolchain::for_worker(&worker.config)?;
    // A proved build's pin is configuration: checked before anything is staged.
    if args.proved && worker.config.kind != WorkerKind::Fake {
        worker.config.proof_pin()?;
    }
    let comparison = Comparison {
        proved: args.proved,
        sig: &manifest.sig,
        cases: selected,
        first_line,
        show: usize::try_from(args.show).unwrap_or(usize::MAX),
    };
    compare_with(
        dir,
        comparison,
        worker.config.kind,
        &*toolchain,
        global.json,
        output,
    )
}

struct Comparison<'a> {
    proved: bool,
    sig: &'a Sig,
    cases: &'a [Case],
    first_line: usize,
    /// How many mismatches to print, at least 1.
    show: usize,
}

fn compare_with(
    dir: &Path,
    args: Comparison<'_>,
    worker: WorkerKind,
    toolchain: &dyn Toolchain,
    json: bool,
    output: &mut impl Write,
) -> Result<i32> {
    let mode = if args.proved {
        BuildMode::Proved
    } else {
        BuildMode::Unproved
    };
    // A real proved build is bound to the project as staged: contracts and workspace.
    let snapshot = if mode == BuildMode::Proved && worker != WorkerKind::Fake {
        Some(prove::project_fingerprint(dir)?)
    } else {
        None
    };
    // The toolchain refuses `..` in workspace paths, so a relative `-C ../proj` is resolved first.
    let staged = dir
        .canonicalize()
        .map_err(anyhow::Error::from)
        .and_then(|dir| toolchain.stage(&dir.join(WORKSPACE_DIR)));
    let mut staged = match staged {
        Ok(staged) => staged,
        // A port the toolchain cannot stage fails the comparison, as a failed build does.
        Err(error) => {
            let code = error_code(&error, EXIT_FAIL);
            let report = (code == EXIT_FAIL)
                .then(|| Report::new(Behavior::Fail, verification(worker, mode, None, None)));
            return write_error(
                output,
                json,
                code,
                report,
                &format!("staging the workspace: {error:#}"),
            );
        }
    };
    let build = staged.build(mode.clone()).context("building the harness")?;
    let mut report = Report::new(Behavior::Fail, Verification::Failed);
    report.checked = build.checked;

    if !build.success {
        report.verification = verification(worker, mode, Some(&build), None);
        let error = format!("harness build failed\n{}", build.log.trim_end());
        return write_error(output, json, EXIT_FAIL, Some(report), error.trim_end());
    }
    // Contracts are read only for a real proved build, the one status they decide.
    let accepted = match &snapshot {
        Some(snapshot) if build.real_proved => match accepted_and_frozen(dir, snapshot) {
            Ok(accepted) => Some(accepted),
            Err(error) => {
                return write_error(output, json, EXIT_FAIL, Some(report), &format!("{error:#}"));
            }
        },
        _ => None,
    };
    report.verification = verification(worker, mode, Some(&build), accepted);
    let results = match replay(&*staged, args.sig, args.cases) {
        Ok(results) => results,
        Err(error) => {
            return write_error(
                output,
                json,
                error_code(&error, EXIT_FAIL),
                Some(report),
                &format!("replaying cases: {error:#}"),
            );
        }
    };
    let mismatches: Vec<_> = results
        .iter()
        .enumerate()
        .filter(|(_, result)| !result.matches())
        .map(|(index, result)| (args.first_line + index, result))
        .collect();
    let matched = results.len() - mismatches.len();
    let shown = &mismatches[..mismatches.len().min(args.show)];
    report.behavior = if mismatches.is_empty() {
        Behavior::Pass
    } else {
        Behavior::Fail
    };

    if json {
        let mut data = report_json(report)?;
        data["matched"] = json!(matched);
        data["total"] = json!(results.len());
        if let Some((line, result)) = shown.first() {
            data["first_mismatch"] = mismatch_json(*line, result);
        }
        if args.show > 1 {
            data["mismatches"] = shown
                .iter()
                .map(|(line, result)| mismatch_json(*line, result))
                .collect();
        }
        writeln!(output, "{data}")?;
    } else {
        writeln!(output, "{matched}/{} cases match", results.len())?;
        if let Some((line, result)) = shown.first() {
            writeln!(output, "first {}", mismatch_text(*line, result))?;
        }
        for (line, result) in shown.iter().skip(1) {
            writeln!(output, "{}", mismatch_text(*line, result))?;
        }
        // The default output only ever names the first one.
        let hidden = mismatches.len() - shown.len();
        if args.show > 1 && hidden > 0 {
            let noun = if hidden == 1 {
                "mismatch"
            } else {
                "mismatches"
            };
            writeln!(output, "{hidden} more {noun} not shown")?;
        }
        report.write(output, false)?;
    }
    Ok(if report.behavior == Behavior::Pass {
        EXIT_PASS
    } else {
        EXIT_FAIL
    })
}

fn mismatch_json(line: usize, result: &CaseReplay<'_>) -> Value {
    json!({
        "file": CASES_FILE,
        "line": line,
        "original": result.case,
        "port": result.port,
    })
}

fn mismatch_text(line: usize, result: &CaseReplay<'_>) -> String {
    let case = result.case;
    let original = match &case.outcome {
        OriginalOutcome::Ok(value) => format!("ok {value}"),
        OriginalOutcome::Error(error) => format!("error {error:?}"),
    };
    let port = match result.port {
        Outcome::Ok(value) => format!("ok {value}"),
        Outcome::Skip => "skip".into(),
        Outcome::Abort => "abort".into(),
        Outcome::Overflow => "overflow".into(),
        Outcome::Timeout => "timeout".into(),
        Outcome::Crash(signal) => format!("crash (signal {signal})"),
    };
    format!(
        "mismatch at {CASES_FILE}:{line}: {}({}): original {original}, port {port}",
        case.func,
        wire_args(&case.args),
    )
}

// Whether any accepted clause exists for the proved build to prove. When one does, the
// port must still install exactly the frozen clauses and nothing may have changed since
// staging; otherwise this fails and nothing is reported proved.
fn accepted_and_frozen(dir: &Path, snapshot: &str) -> Result<bool> {
    ensure!(
        prove::project_fingerprint(dir)? == snapshot,
        "{CONTRACTS_FILE} or {WORKSPACE_DIR}/ changed during the build; nothing was proved"
    );
    let accepted = dir.join(CONTRACTS_FILE).exists()
        && ContractSet::load(dir)?
            .clauses
            .iter()
            .any(|clause| clause.status() != ClauseStatus::Candidate);
    if accepted {
        contract::verify_frozen(dir).context("the proved build cannot vouch for the contracts")?;
    }
    Ok(accepted)
}

// `build` is the harness build, if staging got that far; `accepted` says whether accepted,
// frozen clauses exist for a successful real proved build to prove.
fn verification(
    worker: WorkerKind,
    mode: BuildMode,
    build: Option<&BuildReport>,
    accepted: Option<bool>,
) -> Verification {
    if worker == WorkerKind::Fake {
        return Verification::Simulated;
    }
    if mode != BuildMode::Proved {
        return Verification::Unproved;
    }
    match (build, accepted) {
        (Some(build), Some(false)) if build.success && build.real_proved => Verification::Built,
        (Some(build), Some(true)) if build.success && build.real_proved => Verification::Proved,
        _ => Verification::Failed,
    }
}

fn error_code(error: &anyhow::Error, fallback: i32) -> i32 {
    if error.is::<WorkerUnavailable>() {
        EXIT_WORKER
    } else {
        fallback
    }
}

fn write_error(
    output: &mut impl Write,
    json: bool,
    code: i32,
    report: Option<Report>,
    message: &str,
) -> Result<i32> {
    if json {
        let mut data = match report {
            Some(report) => report_json(report)?,
            None => json!({ "honesty": [NOT_PROVED] }),
        };
        data["error"] = json!(message);
        writeln!(output, "{data}")?;
    } else {
        eprintln!("error: {message}");
        match report {
            Some(report) => report.write(output, false)?,
            None => writeln!(output, "{NOT_PROVED}")?,
        }
    }
    Ok(code)
}

fn report_json(report: Report) -> Result<Value> {
    let mut bytes = Vec::new();
    report.write(&mut bytes, true)?;
    Ok(serde_json::from_slice(&bytes)?)
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::fs;
    use std::path::PathBuf;
    use std::rc::Rc;

    use clap::Parser;
    use tempfile::TempDir;

    use super::*;
    use crate::cli::{Cli, Command, RecordArgs, ScaffoldArgs, dispatch};
    use crate::manifest::{Checked, MANIFEST_FILE};
    use crate::model::{
        CONTRACTS_FILE, Clause, ClauseKind, ContractSet, ScalarType, Value as Scalar,
    };
    use crate::report::SIMULATED;
    use crate::scaffold::{self, PORT_LIB};
    use crate::selftest::Project;

    fn examples() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("examples")
    }

    fn prepare(name: &str) -> TempDir {
        let temp = tempfile::tempdir().unwrap();
        let example = examples().join(name);
        for file in [
            PathBuf::from(MANIFEST_FILE),
            Path::new("original").join(format!("{name}.py")),
            Path::new(WORKSPACE_DIR).join(PORT_LIB),
        ] {
            let target = temp.path().join(&file);
            fs::create_dir_all(target.parent().unwrap()).unwrap();
            fs::copy(example.join(file), target).unwrap();
        }
        let global = setup_global(temp.path());
        assert_eq!(
            record::run(
                &global,
                &RecordArgs {
                    cases: 256,
                    seed: None,
                    exhaustive: false
                }
            )
            .unwrap(),
            EXIT_PASS
        );
        assert_eq!(
            scaffold::run(&global, &ScaffoldArgs { force: false }).unwrap(),
            EXIT_PASS
        );
        temp
    }

    fn setup_global(dir: &Path) -> Global {
        Global {
            dir: Some(dir.to_owned()),
            worker: Some("fake".into()),
            json: false,
        }
    }

    fn replace_port(dir: &Path, cheat: &str) {
        fs::copy(
            examples().join("cheats").join(cheat).join("lib.rt"),
            dir.join(WORKSPACE_DIR).join(PORT_LIB),
        )
        .unwrap();
    }

    fn scaffold_guard(dir: &Path, requirement: &str) {
        let mut clause = Clause::candidate("test-requires", ClauseKind::Requires, requirement, 0);
        clause.accept();
        let contracts = ContractSet {
            clauses: vec![clause],
            ..ContractSet::default()
        };
        contracts.save(&dir.join(CONTRACTS_FILE)).unwrap();
        assert_eq!(
            scaffold::run(&setup_global(dir), &ScaffoldArgs { force: true }).unwrap(),
            EXIT_PASS
        );
    }

    fn invoke(dir: &Path, flags: &[&str]) -> (i32, String) {
        let cli = Cli::try_parse_from(
            ["rattle-anything", "-C", dir.to_str().unwrap(), "compare"]
                .into_iter()
                .chain(flags.iter().copied()),
        )
        .unwrap();
        let Command::Compare(args) = cli.command else {
            panic!("expected compare");
        };
        let mut bytes = Vec::new();
        let code = run_to(&cli.global, &args, &mut bytes).unwrap();
        (code, String::from_utf8(bytes).unwrap())
    }

    #[test]
    fn max_matches_the_full_recording_and_one_selected_case() {
        let temp = prepare("max");
        let (code, output) = invoke(temp.path(), &["--worker", "fake"]);
        assert_eq!(code, EXIT_PASS, "{output}");
        assert_eq!(
            output,
            format!(
                "256/256 cases match\nbehavior: pass\nverification: simulated\n{SIMULATED}\n{NOT_PROVED}\n"
            )
        );

        let (code, output) = invoke(
            temp.path(),
            &["--worker", "fake", "--case", "256", "--proved", "--json"],
        );
        assert_eq!(code, EXIT_PASS, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert_eq!(
            data,
            json!({
                "matched": 1,
                "total": 1,
                "behavior": "pass",
                "verification": "simulated",
                "honesty": [SIMULATED, NOT_PROVED],
            })
        );
    }

    #[test]
    fn project_path_with_parent_components_matches() {
        let temp = prepare("max");
        let indirect = temp
            .path()
            .join("..")
            .join(temp.path().file_name().unwrap());
        let (code, output) = invoke(&indirect, &["--worker", "fake", "--case", "1"]);
        assert_eq!(code, EXIT_PASS, "{output}");
    }

    #[test]
    fn wrong_port_reports_first_mismatch_and_retains_selected_line_number() {
        let temp = prepare("max");
        let cases = read_cases(&temp.path().join(CASES_FILE)).unwrap();
        let first_wrong = cases
            .iter()
            .position(|case| case.args[0] != case.args[1])
            .unwrap()
            + 1;
        let matching = cases
            .iter()
            .filter(|case| case.args[0] == case.args[1])
            .count();
        replace_port(temp.path(), "wrong");
        let (code, output) = invoke(temp.path(), &["--worker", "fake"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        assert!(output.contains(&format!("{matching}/256 cases match")));
        assert!(output.contains(&format!("first mismatch at cases.jsonl:{first_wrong}:")));
        assert!(output.contains("behavior: fail\nverification: simulated"));

        let (code, output) = invoke(
            temp.path(),
            &[
                "--worker",
                "fake",
                "--case",
                &first_wrong.to_string(),
                "--json",
            ],
        );
        assert_eq!(code, EXIT_FAIL, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert_eq!(data["matched"], 0);
        assert_eq!(data["total"], 1);
        assert_eq!(data["first_mismatch"]["line"], first_wrong);
        assert_eq!(
            data["first_mismatch"]["original"],
            json!(cases[first_wrong - 1])
        );
    }

    #[test]
    fn show_prints_several_mismatches_and_counts_the_rest() {
        let temp = prepare("max");
        let cases = read_cases(&temp.path().join(CASES_FILE)).unwrap();
        replace_port(temp.path(), "wrong");
        let wrong: Vec<_> = cases
            .iter()
            .enumerate()
            .filter(|(_, case)| case.args[0] != case.args[1])
            .map(|(index, case)| (index + 1, case))
            .collect();
        let matching = cases.len() - wrong.len();
        let line = |(number, case): &(usize, &Case)| {
            let OriginalOutcome::Ok(original) = &case.outcome else {
                panic!("max never fails");
            };
            let port = case
                .args
                .iter()
                .min_by_key(|arg| arg.to_string().parse::<u8>().unwrap());
            format!(
                "mismatch at cases.jsonl:{number}: max({}): original ok {original}, port ok {}\n",
                wire_args(&case.args),
                port.unwrap()
            )
        };
        let status =
            format!("behavior: fail\nverification: simulated\n{SIMULATED}\n{NOT_PROVED}\n");
        let head = format!("{matching}/256 cases match\nfirst {}", line(&wrong[0]));

        // Without the flag nothing but the first mismatch is printed.
        for flags in [
            &["--worker", "fake"][..],
            &["--worker", "fake", "--show", "1"],
        ] {
            let (code, output) = invoke(temp.path(), flags);
            assert_eq!(code, EXIT_FAIL, "{output}");
            assert_eq!(output, format!("{head}{status}"));
        }

        let (code, output) = invoke(temp.path(), &["--worker", "fake", "--show", "3"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        assert_eq!(
            output,
            format!(
                "{head}{}{}{} more mismatches not shown\n{status}",
                line(&wrong[1]),
                line(&wrong[2]),
                wrong.len() - 3
            )
        );

        let all_but_one = (wrong.len() - 1).to_string();
        let flags = ["--worker", "fake", "--show", &all_but_one];
        let (_, output) = invoke(temp.path(), &flags);
        assert!(output.contains("\n1 more mismatch not shown\n"), "{output}");

        // Nothing is left out, so nothing is counted.
        let (code, output) = invoke(temp.path(), &["--worker", "fake", "--show", "256"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        let rest: String = wrong[1..].iter().map(line).collect();
        assert_eq!(output, format!("{head}{rest}{status}"));
    }

    #[test]
    fn show_adds_a_mismatches_array_to_json() {
        let temp = prepare("max");
        let cases = read_cases(&temp.path().join(CASES_FILE)).unwrap();
        let show = ["--worker", "fake", "--json", "--show", "3"];
        let (code, output) = invoke(temp.path(), &show);
        assert_eq!(code, EXIT_PASS, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert_eq!(data["mismatches"], json!([]));

        replace_port(temp.path(), "wrong");
        let (code, default) = invoke(temp.path(), &show[..3]);
        assert_eq!(code, EXIT_FAIL, "{default}");
        let default: Value = serde_json::from_str(&default).unwrap();
        assert!(default.get("mismatches").is_none(), "{default}");

        let (code, output) = invoke(temp.path(), &show);
        assert_eq!(code, EXIT_FAIL, "{output}");
        let mut data: Value = serde_json::from_str(&output).unwrap();
        let mismatches = data.as_object_mut().unwrap().remove("mismatches").unwrap();
        // Apart from the array, the report is the default one.
        assert_eq!(data, default);
        let mismatches = mismatches.as_array().unwrap();
        assert_eq!(mismatches.len(), 3);
        assert_eq!(mismatches[0], data["first_mismatch"]);
        let wrong = cases
            .iter()
            .enumerate()
            .filter(|(_, case)| case.args[0] != case.args[1]);
        for (mismatch, (index, case)) in mismatches.iter().zip(wrong) {
            assert_eq!(mismatch["file"], CASES_FILE);
            assert_eq!(mismatch["line"], index + 1);
            assert_eq!(mismatch["original"], json!(case));
            assert!(mismatch["port"]["ok"].is_number(), "{mismatch}");
        }
    }

    #[test]
    fn vacuous_port_fails_when_its_guard_skips_an_original_success() {
        let temp = prepare("max");
        replace_port(temp.path(), "vacuous");
        // Install the same precondition in the generated guard so the harness can refuse it.
        // As shipped, the guard holds only accepted clauses: compare then passes this port
        // and the gate's `contracts` check is what rejects it.
        scaffold_guard(temp.path(), "0 ≡ 1");
        let (code, output) = invoke(temp.path(), &["--worker", "fake", "--json"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert_eq!(data["matched"], 0);
        assert_eq!(data["total"], 256);
        assert_eq!(data["behavior"], "fail");
        assert_eq!(data["verification"], "simulated");
        let first = &data["first_mismatch"];
        assert_eq!(first["line"], 1);
        assert!(first["original"]["ok"].is_number());
        assert_eq!(first["port"], "skip");
    }

    #[test]
    fn div_matches_original_errors_with_abort_and_skip() {
        let temp = prepare("div");
        let cases = read_cases(&temp.path().join(CASES_FILE)).unwrap();
        let error_line = cases
            .iter()
            .position(|case| matches!(&case.outcome, OriginalOutcome::Error(error) if error.contains("ZeroDivisionError")))
            .unwrap()
            + 1;
        let (code, output) = invoke(temp.path(), &["--worker", "fake"]);
        assert_eq!(code, EXIT_PASS, "{output}");
        assert!(output.contains("256/256 cases match"));

        scaffold_guard(temp.path(), "y ≢ 0");
        let (code, output) = invoke(
            temp.path(),
            &["--worker", "fake", "--case", &error_line.to_string()],
        );
        assert_eq!(code, EXIT_PASS, "{output}");
        assert!(output.contains("1/1 cases match"));
    }

    #[test]
    fn stale_lock_precedes_decoding_and_worker_resolution() {
        let temp = prepare("max");
        fs::write(temp.path().join(CASES_FILE), "malformed JSON\n").unwrap();
        let (code, output) = invoke(temp.path(), &["--worker", "", "--json"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert_eq!(
            data["error"],
            "stale recording: cases changed; rerun `rattle-anything record`"
        );
        assert_eq!(data["honesty"], json!([NOT_PROVED]));
    }

    #[test]
    fn case_outside_recording_and_invalid_worker_are_usage_errors() {
        let temp = prepare("max");
        for number in ["0", "257", "18446744073709551615"] {
            let (code, output) = invoke(
                temp.path(),
                &["--worker", "fake", "--case", number, "--json"],
            );
            assert_eq!(code, EXIT_USAGE, "{output}");
            assert!(output.contains("--case must be in 1..=256"));
        }
        let (code, output) = invoke(temp.path(), &["--worker", "", "--json"]);
        assert_eq!(code, EXIT_USAGE, "{output}");
        assert!(output.contains("--worker is empty"));
    }

    #[test]
    fn unavailable_worker_exits_three() {
        let temp = prepare("max");
        let manifest = temp.path().join(MANIFEST_FILE);
        let mut content = fs::read_to_string(&manifest).unwrap();
        content.push_str(&format!(
            "\n[workers.unavailable]\nkind = 'local'\nrattle_root = '{}'\n",
            temp.path().join("missing-rattle").display()
        ));
        fs::write(manifest, content).unwrap();
        let (code, output) = invoke(temp.path(), &["--worker", "unavailable", "--json"]);
        assert_eq!(code, EXIT_WORKER, "{output}");
        assert!(output.contains("Rattle module missing"));
    }

    fn empty_rattle_root(dir: &Path) -> PathBuf {
        let root = dir.join("rattle-root");
        fs::create_dir(&root).unwrap();
        fs::write(root.join("MODULE.bazel"), "").unwrap();
        root
    }

    fn set_local_worker(dir: &Path, base: &str, root: &Path, workdir: &Path) {
        fs::write(
            dir.join(MANIFEST_FILE),
            format!(
                "{base}\n[workers.box]\nkind = 'local'\nrattle_root = '{}'\nworkdir = '{}'\n",
                root.display(),
                workdir.display()
            ),
        )
        .unwrap();
    }

    #[test]
    fn an_unusable_local_workdir_exits_three() {
        let temp = prepare("max");
        let root = empty_rattle_root(temp.path());
        let base = fs::read_to_string(temp.path().join(MANIFEST_FILE)).unwrap();

        let missing = temp.path().join("missing-work");
        let file = temp.path().join("work-file");
        fs::write(&file, "").unwrap();
        let mut workdirs = vec![missing, file];
        if cfg!(unix) {
            for name in ["rattle-anything-disk-cache", "rattle-anything-dev-state"] {
                let workdir = temp.path().join(format!("{name}-work"));
                fs::create_dir(&workdir).unwrap();
                fs::write(workdir.join(name), "").unwrap();
                workdirs.push(workdir);
            }
        }
        for workdir in workdirs {
            set_local_worker(temp.path(), &base, &root, &workdir);
            let (code, output) = invoke(temp.path(), &["--worker", "box", "--json"]);
            assert_eq!(code, EXIT_WORKER, "{}: {output}", workdir.display());
            let data: Value = serde_json::from_str(&output).unwrap();
            assert!(
                data["error"]
                    .as_str()
                    .unwrap()
                    .contains(&format!("cannot use the workdir {}", workdir.display())),
                "{output}"
            );
            assert!(data.get("behavior").is_none(), "{output}");
        }
    }

    #[test]
    fn an_unusable_workdir_exits_three_through_every_command() {
        let project = Project::max().unwrap();
        project.accept().unwrap();
        let root = empty_rattle_root(project.path());
        let workdir = project.path().join("missing-work");
        let base = fs::read_to_string(project.path().join(MANIFEST_FILE)).unwrap();
        set_local_worker(project.path(), &base, &root, &workdir);
        let dir = project.path().to_str().unwrap();
        for command in [
            &["compare"][..],
            &["prove", "--only", "port"],
            &["gate", "--simulated", "--held-out", "4"],
        ] {
            let cli = Cli::try_parse_from(
                ["rattle-anything", "-C", dir, "--worker", "box"]
                    .iter()
                    .chain(command),
            )
            .unwrap();
            assert_eq!(dispatch(&cli).unwrap(), EXIT_WORKER, "{command:?}");
        }
    }

    #[test]
    fn a_snapshot_error_in_a_usable_local_workdir_still_exits_one() {
        let temp = prepare("max");
        let root = empty_rattle_root(temp.path());
        let workdir = temp.path().join("work");
        fs::create_dir(&workdir).unwrap();
        fs::write(
            temp.path().join(WORKSPACE_DIR).join("MODULE.bazel"),
            "module(name = 'edited')\n",
        )
        .unwrap();
        let base = fs::read_to_string(temp.path().join(MANIFEST_FILE)).unwrap();
        set_local_worker(temp.path(), &base, &root, &workdir);
        let (code, output) = invoke(temp.path(), &["--worker", "box", "--json"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert!(
            data["error"]
                .as_str()
                .unwrap()
                .contains("differs from the generated workspace"),
            "{output}"
        );
        assert_eq!(data["behavior"], "fail");
    }

    #[test]
    fn failed_harness_build_exits_one() {
        let temp = prepare("max");
        fs::write(
            temp.path().join(WORKSPACE_DIR).join(PORT_LIB),
            "pub fn max(_x: u8, _y: u8) -> u8 { true }",
        )
        .unwrap();
        let (code, output) = invoke(temp.path(), &["--worker", "fake", "--json"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert_eq!(data["behavior"], "fail");
        assert_eq!(data["verification"], "simulated");
        assert!(
            data["error"]
                .as_str()
                .unwrap()
                .contains("harness build failed")
        );
    }

    #[test]
    fn an_unstageable_port_fails_with_a_report_and_contracts_are_read_only_when_needed() {
        let temp = prepare("max");
        let port = temp.path().join(WORKSPACE_DIR).join(PORT_LIB);
        let honest = fs::read_to_string(&port).unwrap();
        fs::write(
            &port,
            "pub fn max(x: u8, y: u8) -> u8\n    requires { x ≡ x\n{\n    x\n}\n",
        )
        .unwrap();
        let (code, output) = invoke(temp.path(), &["--worker", "fake", "--json"]);
        assert_eq!(code, EXIT_FAIL, "{output}");
        let data: Value = serde_json::from_str(&output).unwrap();
        assert_eq!(data["verification"], "simulated", "{output}");
        assert_eq!(data["behavior"], "fail", "{output}");
        assert!(
            data["error"]
                .as_str()
                .unwrap()
                .starts_with("staging the workspace: "),
            "{output}"
        );

        // Plain compare never needs the contracts, so a malformed file does not stop it.
        fs::write(&port, honest).unwrap();
        fs::write(temp.path().join(CONTRACTS_FILE), "[[clauses]\nnot toml").unwrap();
        let (code, output) = invoke(temp.path(), &["--worker", "fake"]);
        assert_eq!(code, EXIT_PASS, "{output}");
    }

    #[test]
    fn a_proved_build_vouches_only_for_frozen_clauses_unchanged_since_staging() {
        let project = Project::max().unwrap();
        let dir = project.path();
        let before = prove::project_fingerprint(dir).unwrap();
        // Nothing accepted: the build has nothing to prove.
        assert!(!accepted_and_frozen(dir, &before).unwrap());

        project.accept().unwrap();
        let snapshot = prove::project_fingerprint(dir).unwrap();
        assert!(accepted_and_frozen(dir, &snapshot).unwrap());
        // Any change since staging means the build proved some other project.
        let error = accepted_and_frozen(dir, &before).unwrap_err();
        assert!(
            format!("{error:#}").contains("changed during the build"),
            "{error:#}"
        );

        // Accepted clauses in contracts.toml that the port no longer carries prove nothing.
        let port = dir.join(WORKSPACE_DIR).join(PORT_LIB);
        let text = fs::read_to_string(&port).unwrap();
        let stripped: String = text
            .lines()
            .filter(|line| !line.trim_start().starts_with("ensures"))
            .map(|line| format!("{line}\n"))
            .collect();
        assert_ne!(stripped, text);
        fs::write(&port, stripped).unwrap();
        let snapshot = prove::project_fingerprint(dir).unwrap();
        let error = accepted_and_frozen(dir, &snapshot).unwrap_err();
        assert!(
            format!("{error:#}").contains("cannot vouch for the contracts"),
            "{error:#}"
        );
    }

    fn successful_build(real_proved: bool) -> BuildReport {
        BuildReport {
            success: true,
            log: String::new(),
            open_goals: String::new(),
            real_proved,
            build_id: String::new(),
            checked: Some(Checked::Off),
            revision: None,
            compiler: None,
            prechecked: None,
        }
    }

    #[derive(Clone, Default)]
    struct Mock {
        real_proved: bool,
        edit: Option<PathBuf>,
        unavailable: bool,
        modes: Rc<RefCell<Vec<BuildMode>>>,
        replayed: Rc<RefCell<Vec<String>>>,
    }

    impl Mock {
        fn proved() -> Self {
            Self {
                real_proved: true,
                ..Self::default()
            }
        }
    }

    impl Toolchain for Mock {
        fn stage(&self, _workspace: &Path) -> Result<Box<dyn Staged>> {
            if self.unavailable {
                return Err(WorkerUnavailable("worker offline".into()).into());
            }
            Ok(Box::new(self.clone()))
        }
    }

    impl Staged for Mock {
        fn build(&mut self, mode: BuildMode) -> Result<BuildReport> {
            self.modes.borrow_mut().push(mode);
            if let Some(file) = &self.edit {
                fs::write(file, "pub fn later() -> u8 { 0 }\n")?;
            }
            Ok(successful_build(self.real_proved))
        }

        fn run_cases(&self, lines: &[String], result: ScalarType) -> Result<Vec<Outcome>> {
            assert_eq!(result, ScalarType::U8);
            self.replayed.borrow_mut().extend_from_slice(lines);
            Ok(lines
                .iter()
                .map(|line| {
                    let max = line
                        .split_whitespace()
                        .map(|word| word.parse::<u64>().unwrap())
                        .max()
                        .unwrap();
                    Outcome::Ok(Scalar::UInt(max))
                })
                .collect())
        }
    }

    fn compare_proved(dir: &Path, worker: WorkerKind, mock: &Mock) -> (i32, Value) {
        let manifest = Manifest::load(dir).unwrap();
        let cases = read_cases(&dir.join(CASES_FILE)).unwrap();
        let args = Comparison {
            proved: true,
            sig: &manifest.sig,
            cases: &cases,
            first_line: 1,
            show: 1,
        };
        let mut output = Vec::new();
        let code = compare_with(dir, args, worker, mock, true, &mut output).unwrap();
        (code, serde_json::from_slice(&output).unwrap())
    }

    fn accepted() -> Project {
        let project = Project::max().unwrap();
        project.accept().unwrap();
        project
    }

    #[test]
    fn compare_proved_replays_every_case_and_proves_frozen_clauses() {
        let project = accepted();
        let cases = read_cases(&project.path().join(CASES_FILE)).unwrap();
        let lines: Vec<_> = cases.iter().map(|case| wire_args(&case.args)).collect();
        let mock = Mock::proved();
        let (code, data) = compare_proved(project.path(), WorkerKind::Local, &mock);
        assert_eq!(code, EXIT_PASS, "{data}");
        assert_eq!(data["verification"], "proved");
        assert_eq!(data["matched"], cases.len());
        assert_eq!(data["total"], cases.len());
        assert_eq!(*mock.modes.borrow(), [BuildMode::Proved]);
        assert_eq!(*mock.replayed.borrow(), lines);
    }

    #[test]
    fn compare_proved_without_accepted_clauses_is_built() {
        let project = Project::max().unwrap();
        let (code, data) = compare_proved(project.path(), WorkerKind::Local, &Mock::proved());
        assert_eq!(code, EXIT_PASS, "{data}");
        assert_eq!(data["verification"], "built");
    }

    #[test]
    fn compare_proved_without_a_real_proof_fails_verification_only() {
        let project = accepted();
        let (code, data) = compare_proved(project.path(), WorkerKind::Local, &Mock::default());
        assert_eq!(code, EXIT_PASS, "{data}");
        assert_eq!(data["behavior"], "pass");
        assert_eq!(data["verification"], "failed");
    }

    #[test]
    fn compare_proved_rejects_a_workspace_changed_during_the_build() {
        let project = accepted();
        let mock = Mock {
            edit: Some(project.path().join("rattle/port/src/later.rt")),
            ..Mock::proved()
        };
        let (code, data) = compare_proved(project.path(), WorkerKind::Local, &mock);
        assert_eq!(code, EXIT_FAIL, "{data}");
        assert_eq!(data["verification"], "failed");
        assert!(
            data["error"]
                .as_str()
                .unwrap()
                .contains("changed during the build")
        );
        assert!(mock.replayed.borrow().is_empty());
    }

    #[test]
    fn compare_proved_on_fake_is_simulated_even_if_the_build_claims_proof() {
        let project = accepted();
        let (code, data) = compare_proved(project.path(), WorkerKind::Fake, &Mock::proved());
        assert_eq!(code, EXIT_PASS, "{data}");
        assert_eq!(data["verification"], "simulated");
    }

    #[test]
    fn compare_proved_exits_three_when_staging_loses_the_worker() {
        let project = accepted();
        let mock = Mock {
            unavailable: true,
            ..Mock::default()
        };
        let (code, data) = compare_proved(project.path(), WorkerKind::Local, &mock);
        assert_eq!(code, EXIT_WORKER, "{data}");
        assert_eq!(data["error"], "staging the workspace: worker offline");
        assert!(mock.modes.borrow().is_empty());
    }

    #[test]
    fn proved_status_requires_the_flag_and_a_successful_real_proved_build() {
        let mut build = successful_build(true);
        let local = |mode, build: &BuildReport, accepted| {
            verification(WorkerKind::Local, mode, Some(build), accepted)
        };
        assert_eq!(
            local(BuildMode::Unproved, &build, None),
            Verification::Unproved
        );
        assert_eq!(
            local(BuildMode::Proved, &build, Some(true)),
            Verification::Proved
        );
        assert_eq!(
            local(BuildMode::Proved, &build, Some(false)),
            Verification::Built
        );
        // Accepted clauses that were never checked against the port prove nothing.
        assert_eq!(local(BuildMode::Proved, &build, None), Verification::Failed);
        assert_eq!(
            verification(WorkerKind::Local, BuildMode::Proved, None, None),
            Verification::Failed
        );
        assert_eq!(
            verification(
                WorkerKind::Fake,
                BuildMode::Proved,
                Some(&build),
                Some(true)
            ),
            Verification::Simulated
        );
        build.real_proved = false;
        assert_eq!(
            local(BuildMode::Proved, &build, Some(true)),
            Verification::Failed
        );
        build.real_proved = true;
        build.success = false;
        assert_eq!(
            local(BuildMode::Proved, &build, Some(true)),
            Verification::Failed
        );
    }
}
