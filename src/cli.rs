//! Command line surface and dispatch.

use std::ffi::OsString;
use std::path::PathBuf;

use anyhow::Result;
use clap::{Args, Parser, Subcommand, ValueEnum};

use crate::{compare, contract, doctor, gate, infer, manifest, prove, record, scaffold, selftest};

/// Exit code: every check passed.
pub const EXIT_PASS: i32 = 0;
/// Exit code: a check failed.
pub const EXIT_FAIL: i32 = 1;
/// Exit code: usage or configuration error.
pub const EXIT_USAGE: i32 = 2;
/// Exit code: the worker is unavailable.
pub const EXIT_WORKER: i32 = 3;

#[derive(Parser, Debug)]
#[command(
    name = "rattle-anything",
    version,
    about = "Port code to Rattle, compare it against the original, then prove its contracts (unofficial)."
)]
pub struct Cli {
    #[command(flatten)]
    pub global: Global,
    #[command(subcommand)]
    pub command: Command,
}

#[derive(Args, Debug, Clone)]
pub struct Global {
    /// Project directory.
    #[arg(short = 'C', global = true, value_name = "DIR")]
    pub dir: Option<PathBuf>,
    /// Worker name from the configuration.
    #[arg(long, global = true, value_name = "NAME")]
    pub worker: Option<String>,
    /// Machine-readable output.
    #[arg(long, global = true)]
    pub json: bool,
}

#[derive(Subcommand, Debug)]
pub enum Command {
    /// Write rattle-anything.toml.
    Init(InitArgs),
    /// Write cases.jsonl and the lock.
    Record(RecordArgs),
    /// Generate the rattle/ workspace.
    Scaffold(ScaffoldArgs),
    /// Replay recorded cases against the port.
    Compare(CompareArgs),
    /// Mine candidate contracts.
    Infer(InferArgs),
    /// Install and freeze clauses.
    Accept(AcceptArgs),
    /// Proved build and open goals.
    Prove(ProveArgs),
    /// Run all checks.
    Gate(GateArgs),
    /// Check tools and worker.
    Doctor(DoctorArgs),
    /// Good port plus cheats on the fake toolchain.
    Selftest(SelftestArgs),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Lang {
    Python,
    Cmd,
}

#[derive(Args, Debug)]
pub struct InitArgs {
    /// Directory to initialise.
    #[arg(id = "init_dir", value_name = "DIR")]
    pub dir: PathBuf,
    #[arg(long, value_enum)]
    pub lang: Option<Lang>,
    /// Original source file.
    #[arg(long)]
    pub file: Option<PathBuf>,
    /// Function name.
    #[arg(long = "fn", value_name = "NAME")]
    pub func: Option<String>,
    /// Signature, e.g. "(x: u8, y: u8) -> u8".
    #[arg(long)]
    pub sig: Option<String>,
}

#[derive(Args, Debug)]
pub struct RecordArgs {
    /// Number of inputs to sample (1 to 2^20), capped by the domain size.
    #[arg(long, default_value_t = 256)]
    pub cases: u64,
    /// Seed for reproducible sampling (default: 0).
    #[arg(long)]
    pub seed: Option<u64>,
    /// Record every input instead of sampling (domain limit: 2^20 inputs).
    #[arg(long)]
    pub exhaustive: bool,
}

#[derive(Args, Debug)]
pub struct ScaffoldArgs {
    /// Replace modified generated files. User-owned files are preserved.
    #[arg(long)]
    pub force: bool,
}

#[derive(Args, Debug)]
pub struct CompareArgs {
    /// Require a proved build.
    #[arg(long)]
    pub proved: bool,
    /// Replay one case by its 1-based line number in cases.jsonl.
    #[arg(long, value_name = "N")]
    pub case: Option<u64>,
    /// Print up to N mismatches.
    #[arg(long, value_name = "N", default_value_t = 1, value_parser = clap::value_parser!(u64).range(1..))]
    pub show: u64,
}

#[derive(Args, Debug)]
pub struct InferArgs {}

#[derive(Args, Debug)]
pub struct AcceptArgs {
    /// Candidate ids.
    pub ids: Vec<String>,
    /// Accept every candidate.
    #[arg(long)]
    pub all: bool,
}

#[derive(Args, Debug)]
pub struct ProveArgs {
    /// Trial build of targets with this prefix.
    #[arg(long, value_name = "PREFIX")]
    pub only: Option<String>,
}

#[derive(Args, Debug)]
pub struct GateArgs {
    /// Check behaviour only; nothing is proved.
    #[arg(long)]
    pub simulated: bool,
    /// Held-out inputs to check, 1 to 2^20 (default: every unrecorded input up to 2^20, else 10,000).
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u64).range(1..=1 << 20))]
    pub held_out: Option<u64>,
    /// Seed for the held-out sample (default: drawn at random and printed).
    #[arg(long, value_name = "N")]
    pub held_out_seed: Option<u64>,
}

#[derive(Args, Debug)]
pub struct DoctorArgs {}

#[derive(Args, Debug)]
pub struct SelftestArgs {
    /// Run a single scenario by name, e.g. wrong.
    #[arg(long, value_name = "NAME")]
    pub only: Option<String>,
}

/// Run a parsed command line and return the exit code.
pub fn dispatch(cli: &Cli) -> Result<i32> {
    let g = &cli.global;
    match &cli.command {
        Command::Init(a) => manifest::init(g, a),
        Command::Record(a) => record::run(g, a),
        Command::Scaffold(a) => scaffold::run(g, a),
        Command::Compare(a) => compare::run(g, a),
        Command::Infer(a) => infer::run(g, a),
        Command::Accept(a) => contract::accept(g, a),
        Command::Prove(a) => prove::run(g, a),
        Command::Gate(a) => gate::run(g, a),
        Command::Doctor(a) => doctor::run(g, a),
        Command::Selftest(a) => selftest::run(g, a),
    }
}

/// Parse `args` (including argv[0]) and run; clap handles usage errors and help.
pub fn run_args<I, T>(args: I) -> i32
where
    I: IntoIterator<Item = T>,
    T: Into<OsString> + Clone,
{
    let cli = match Cli::try_parse_from(args) {
        Ok(cli) => cli,
        Err(e) => e.exit(),
    };
    match dispatch(&cli) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("error: {e:#}");
            EXIT_USAGE
        }
    }
}

/// Entry point used by `main`.
pub fn main_exit() -> i32 {
    run_args(std::env::args_os())
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    fn parse(args: &[&str]) -> Cli {
        Cli::try_parse_from(std::iter::once("rattle-anything").chain(args.iter().copied()))
            .expect("parse")
    }

    #[test]
    fn clap_definition_is_valid() {
        Cli::command().debug_assert();
    }

    #[test]
    fn global_flags_parse_anywhere() {
        let c = parse(&["record", "-C", "p", "--worker", "w", "--json"]);
        assert_eq!(c.global.dir, Some(PathBuf::from("p")));
        assert_eq!(c.global.worker.as_deref(), Some("w"));
        assert!(c.global.json);
    }

    #[test]
    fn init_flags() {
        let c = parse(&[
            "init",
            "d",
            "--lang",
            "python",
            "--file",
            "a.py",
            "--fn",
            "max",
            "--sig",
            "(x: u8, y: u8) -> u8",
        ]);
        let Command::Init(a) = c.command else {
            panic!()
        };
        assert_eq!(a.lang, Some(Lang::Python));
        assert_eq!(a.func.as_deref(), Some("max"));
        assert_eq!(a.sig.as_deref(), Some("(x: u8, y: u8) -> u8"));
    }

    #[test]
    fn record_defaults_and_flags() {
        let Command::Record(a) = parse(&["record"]).command else {
            panic!()
        };
        assert_eq!(a.cases, 256);
        let Command::Record(a) =
            parse(&["record", "--cases", "9", "--seed", "3", "--exhaustive"]).command
        else {
            panic!()
        };
        assert_eq!((a.cases, a.seed, a.exhaustive), (9, Some(3), true));
    }

    #[test]
    fn other_command_flags() {
        let Command::Scaffold(a) = parse(&["scaffold", "--force"]).command else {
            panic!()
        };
        assert!(a.force);
        let Command::Compare(a) = parse(&["compare", "--proved", "--case", "4"]).command else {
            panic!()
        };
        assert!(a.proved && a.case == Some(4));
        let zero = Cli::try_parse_from(["rattle-anything", "compare", "--show", "0"]).unwrap_err();
        assert_eq!(zero.kind(), clap::error::ErrorKind::ValueValidation);
        assert_eq!(zero.exit_code(), EXIT_USAGE);
        let Command::Accept(a) = parse(&["accept", "a", "b", "--all"]).command else {
            panic!()
        };
        assert_eq!(a.ids, ["a", "b"]);
        assert!(a.all);
        let Command::Prove(a) = parse(&["prove", "--only", "max"]).command else {
            panic!()
        };
        assert_eq!(a.only.as_deref(), Some("max"));
        let Command::Gate(a) = parse(&[
            "gate",
            "--simulated",
            "--held-out",
            "5",
            "--held-out-seed",
            "6",
        ])
        .command
        else {
            panic!()
        };
        assert!(a.simulated && a.held_out == Some(5) && a.held_out_seed == Some(6));
        let zero = Cli::try_parse_from(["rattle-anything", "gate", "--held-out", "0"]);
        assert!(zero.is_err(), "--held-out 0 would pass the check vacuously");
        let huge = Cli::try_parse_from(["rattle-anything", "gate", "--held-out", "1048577"]);
        assert!(huge.is_err());
        let Command::Selftest(a) = parse(&["selftest", "--only", "wrong"]).command else {
            panic!()
        };
        assert_eq!(a.only.as_deref(), Some("wrong"));
        parse(&["infer"]);
        parse(&["doctor"]);
    }

    #[test]
    fn commands_without_a_project_exit_two() {
        for args in [
            &["init", "d"][..],
            &["record"],
            &["scaffold"],
            &["compare"],
            &["infer"],
            &["accept", "--all"],
            &["prove"],
            // Named, so a RATTLE_ANYTHING_WORKER=fake environment cannot make doctor pass.
            &["--worker", "missing", "doctor"],
        ] {
            let cli = parse(args);
            assert_eq!(dispatch(&cli).unwrap(), EXIT_USAGE, "{args:?}");
        }
    }
}
