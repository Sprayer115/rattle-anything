//! Candidate contract inference from recorded cases and symbolic pinning metrics.

use std::collections::HashSet;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde::Serialize;

use crate::cli::{EXIT_PASS, EXIT_USAGE, Global, InferArgs};
use crate::manifest::Manifest;
use crate::model::{
    CASES_FILE, CONTRACTS_FILE, Case, Clause, ClauseKind, ClauseStatus, ContractSet,
    OriginalOutcome, ScalarType, Sig, Value, read_cases,
};
use crate::report::NOT_PROVED;

/// Notice stating the epistemic limit of contract inference.
pub const SUGGEST_ONLY: &str = "recorded cases only suggest contracts";

/// Symbolic pinning summary over a set of recorded inputs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Pinning {
    /// Inputs for which the chosen clauses admit exactly one result. With an opaque
    /// `requires` this is only an upper bound: see [`Pinning::known`].
    pub pinned: usize,
    /// Total inputs evaluated.
    pub total: usize,
    /// Number of chosen clauses that could not be analyzed symbolically.
    pub opaque_clauses: usize,
    /// How many of the opaque clauses are `requires`, whose inputs the engine cannot tell.
    pub opaque_requires: usize,
}

impl Pinning {
    /// Fraction of evaluated inputs pinned to a single result, in `0.0..=1.0`.
    pub fn share(self) -> f64 {
        if self.total == 0 {
            0.0
        } else {
            self.pinned as f64 / self.total as f64
        }
    }

    /// Percentage of evaluated inputs pinned to a single result, in `0.0..=100.0`.
    pub fn percent(self) -> f64 {
        self.share() * 100.0
    }

    /// Whether `pinned` is exact. An opaque `requires` may reject inputs the engine counted
    /// as pinned, so the pinning is then unknown rather than a percentage.
    pub fn known(self) -> bool {
        self.opaque_requires == 0
    }

    /// Formats as `PINNED/TOTAL (P%)`, adding the opaque clause count when there are any, or
    /// as `unknown (at most PINNED/TOTAL; ...)` when an opaque `requires` hides the inputs.
    pub fn summary(self) -> String {
        if !self.known() {
            let noun = |count: usize| if count == 1 { "clause" } else { "clauses" };
            return format!(
                "unknown (at most {}/{}; {} opaque {}, {} of them requires)",
                self.pinned,
                self.total,
                self.opaque_clauses,
                noun(self.opaque_clauses),
                self.opaque_requires
            );
        }
        let mut text = format!("{}/{} ({:.1}%", self.pinned, self.total, self.percent());
        if self.opaque_clauses > 0 {
            let noun = if self.opaque_clauses == 1 {
                "clause"
            } else {
                "clauses"
            };
            text.push_str(&format!(", {} opaque {noun}", self.opaque_clauses));
        }
        text.push(')');
        text
    }
}

/// Label of a clause this run's real proved build proved.
pub const PROVED_NOW: &str = "[proved]";
/// Label of a clause `contracts.toml` records as proved by an earlier build, not this run.
pub const PROVED_EARLIER: &str = "[proved by an earlier build]";

/// The accepted and proved clauses as `KIND { TEXT }`, and their pinning over the recorded
/// `ok` cases. Proved clauses are marked [`PROVED_NOW`] when `proved_now` says this run proved
/// them, and otherwise [`PROVED_EARLIER`]: stored evidence, not this run's verdict.
pub fn accepted_summary(
    sig: &Sig,
    cases: &[Case],
    contracts: &ContractSet,
    proved_now: bool,
) -> (Vec<String>, Pinning) {
    let accepted: Vec<Clause> = contracts
        .clauses
        .iter()
        .filter(|clause| clause.status() != ClauseStatus::Candidate)
        .cloned()
        .collect();
    let lines = accepted
        .iter()
        .map(|clause| {
            let mut line = format!("{} {{ {} }}", clause.kind().as_str(), clause.text());
            if clause.status() == ClauseStatus::Proved {
                line.push(' ');
                line.push_str(if proved_now {
                    PROVED_NOW
                } else {
                    PROVED_EARLIER
                });
            }
            line
        })
        .collect();
    (lines, compute_pinning(sig, cases, &accepted))
}

/// Summary of an `infer` run, for human and JSON output.
#[derive(Debug, Clone, Serialize)]
pub struct InferReport {
    /// Path to the updated `contracts.toml`.
    pub contracts_file: PathBuf,
    /// Total recorded cases read.
    pub total_cases: usize,
    /// Recorded `ok` cases.
    pub ok_cases: usize,
    /// Recorded `error` cases.
    pub error_cases: usize,
    /// Resulting clauses in `contracts.toml` after merging.
    pub clauses: Vec<Clause>,
    /// Pinning achieved by accepted and proved clauses alone.
    pub pinning_accepted: Pinning,
    /// Pinning achieved by all clauses (accepted, proved, and candidate).
    pub pinning_all: Pinning,
    /// Required honesty notices.
    pub honesty: Vec<&'static str>,
}

impl InferReport {
    /// Writes a human-readable or JSON report followed by a trailing newline.
    pub fn write(&self, mut writer: impl Write, json: bool) -> io::Result<()> {
        if json {
            serde_json::to_writer(&mut writer, self)?;
            return writeln!(writer);
        }

        writeln!(
            writer,
            "Recorded cases: {} ({} ok, {} error)",
            self.total_cases, self.ok_cases, self.error_cases
        )?;
        writeln!(writer, "Contracts: {}", self.contracts_file.display())?;
        if self.clauses.is_empty() {
            writeln!(writer, "  (no candidate clauses)")?;
        } else {
            for clause in &self.clauses {
                let status = match clause.status() {
                    ClauseStatus::Candidate => "candidate",
                    ClauseStatus::Accepted => "accepted",
                    ClauseStatus::Proved => "proved",
                };
                let evidence = match clause.support {
                    Some(n) => format!("support: {n}"),
                    None => "opaque".to_owned(),
                };
                writeln!(
                    writer,
                    "  {}  [{}]  {} {{ {} }}  ({})",
                    clause.id,
                    status,
                    clause.kind().as_str(),
                    clause.text(),
                    evidence,
                )?;
            }
        }
        write_pinning_line(&mut writer, "Pinning (accepted)", self.pinning_accepted)?;
        write_pinning_line(&mut writer, "Pinning (all clauses)", self.pinning_all)?;
        for notice in &self.honesty {
            writeln!(writer, "{notice}")?;
        }
        Ok(())
    }
}

fn write_pinning_line(writer: &mut impl Write, label: &str, pinning: Pinning) -> io::Result<()> {
    writeln!(writer, "{label}: {}", pinning.summary())
}

/// Implements the `infer` subcommand.
pub fn run(g: &Global, _a: &InferArgs) -> Result<i32> {
    let dir = g.dir.as_deref().unwrap_or_else(|| Path::new("."));
    let report = match infer_project(dir) {
        Ok(report) => report,
        Err(err) => {
            eprintln!("error: {err:#}");
            return Ok(EXIT_USAGE);
        }
    };
    report
        .write(io::stdout().lock(), g.json)
        .context("writing infer report")?;
    Ok(EXIT_PASS)
}

/// Runs contract inference on a project directory and updates `contracts.toml`.
pub fn infer_project(dir: &Path) -> Result<InferReport> {
    let manifest = Manifest::load(dir)?;
    let cases_path = dir.join(CASES_FILE);
    ensure!(
        cases_path.try_exists()?,
        "{} not found; run `rattle-anything record` first",
        cases_path.display()
    );
    let cases = read_cases(&cases_path)?;
    for (index, case) in cases.iter().enumerate() {
        let line = index + 1;
        case.validate(&manifest.func, &manifest.sig)
            .with_context(|| format!("{}:{line}: invalid case", cases_path.display()))?;
    }

    let contracts_path = dir.join(CONTRACTS_FILE);
    let existing = if contracts_path.exists() {
        ContractSet::load(dir)?
    } else {
        ContractSet::default()
    };

    let candidates = infer_candidates(&manifest.sig, &cases);
    let merged = merge_contracts(&existing, candidates);
    merged.save(&contracts_path)?;

    let ok_cases = cases
        .iter()
        .filter(|c| matches!(c.outcome, OriginalOutcome::Ok(_)))
        .count();
    let error_cases = cases.len() - ok_cases;

    let accepted_clauses: Vec<Clause> = merged
        .clauses
        .iter()
        .filter(|c| c.status() != ClauseStatus::Candidate)
        .cloned()
        .collect();
    let pinning_accepted = compute_pinning(&manifest.sig, &cases, &accepted_clauses);
    let pinning_all = compute_pinning(&manifest.sig, &cases, &merged.clauses);

    Ok(InferReport {
        contracts_file: contracts_path,
        total_cases: cases.len(),
        ok_cases,
        error_cases,
        clauses: merged.clauses,
        pinning_accepted,
        pinning_all,
        honesty: vec![SUGGEST_ONLY, NOT_PROVED],
    })
}

/// Merges fresh candidate clauses into an existing contract set.
///
/// Existing `accepted` and `proved` clauses (and frozen hashes) are kept untouched in their
/// original order. Existing `candidate` clauses are replaced by `candidates`, omitting any
/// candidate whose `(kind, text)` is already present in a kept clause and disambiguating any
/// colliding clause IDs.
pub fn merge_contracts(existing: &ContractSet, candidates: Vec<Clause>) -> ContractSet {
    let mut kept: Vec<Clause> = existing
        .clauses
        .iter()
        .filter(|c| c.status() != ClauseStatus::Candidate)
        .cloned()
        .collect();

    let mut used_ids: HashSet<String> = kept.iter().map(|c| c.id.clone()).collect();
    let mut seen_clauses: HashSet<(&'static str, String)> = kept
        .iter()
        .map(|c| (c.kind().as_str(), c.text().to_owned()))
        .collect();

    for mut candidate in candidates {
        let key = (candidate.kind().as_str(), candidate.text().to_owned());
        if !seen_clauses.insert(key) {
            continue;
        }
        candidate.id = unique_id(&candidate.id, &mut used_ids);
        kept.push(candidate);
    }

    ContractSet {
        clauses_sha256: existing.clauses_sha256.clone(),
        specs_sha256: existing.specs_sha256.clone(),
        clauses: kept,
    }
}

fn unique_id(base: &str, used: &mut HashSet<String>) -> String {
    if used.insert(base.to_owned()) {
        return base.to_owned();
    }
    let mut suffix = 2usize;
    loop {
        let candidate = format!("{base}_{suffix}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        suffix += 1;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Domain {
    Nat,
    Bool,
}

impl Domain {
    fn of(ty: ScalarType) -> Self {
        match ty {
            ScalarType::Bool => Self::Bool,
            ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64 => Self::Nat,
        }
    }
}

fn scalar_max(ty: ScalarType) -> Option<u64> {
    match ty {
        ScalarType::U8 => Some(u64::from(u8::MAX)),
        ScalarType::U16 => Some(u64::from(u16::MAX)),
        ScalarType::U32 => Some(u64::from(u32::MAX)),
        ScalarType::U64 => Some(u64::MAX),
        ScalarType::Bool => None,
    }
}

fn as_uint(v: Value) -> Option<u64> {
    match v {
        Value::UInt(n) => Some(n),
        Value::Bool(_) => None,
    }
}

/// Mines candidate `requires` and `ensures` clauses from validated recorded cases.
///
/// Emits no `ensures` template falsified by any `ok` case, and no `requires` clause that
/// excludes any `ok` case or fails to exclude every `error` case.
pub fn infer_candidates(sig: &Sig, cases: &[Case]) -> Vec<Clause> {
    let mut ok_cases: Vec<(&[Value], Value)> = Vec::new();
    let mut error_cases: Vec<&[Value]> = Vec::new();

    for case in cases {
        if case.args.len() != sig.params().len() {
            continue;
        }
        match case.outcome {
            OriginalOutcome::Ok(result) => ok_cases.push((&case.args, result)),
            OriginalOutcome::Error(_) => error_cases.push(&case.args),
        }
    }

    let mut out = Vec::new();
    let params = sig.params();
    let result_domain = Domain::of(sig.result());

    // 1. Experimental `requires`: `p ≢ v` that excludes every error case and no ok case.
    if !error_cases.is_empty() && !ok_cases.is_empty() {
        let total_support = ok_cases.len() + error_cases.len();
        for (i, param) in params.iter().enumerate() {
            let forbidden = error_cases[0][i];
            let excludes_all_errors = error_cases.iter().all(|args| args[i] == forbidden);
            let excludes_no_ok = ok_cases.iter().all(|(args, _)| args[i] != forbidden);
            if excludes_all_errors && excludes_no_ok {
                out.push(Clause::candidate(
                    format!("req_{}_ne_{forbidden}", param.name),
                    ClauseKind::Requires,
                    format!("{} ≢ {forbidden}", param.name),
                    total_support,
                ));
            }
        }
    }

    if ok_cases.is_empty() {
        return out;
    }

    let ok_support = ok_cases.len();

    // 2. Constant result: `result ≡ c`.
    let first_res = ok_cases[0].1;
    if ok_cases.iter().all(|(_, res)| *res == first_res) {
        out.push(Clause::candidate(
            format!("const_{first_res}"),
            ClauseKind::Ensures,
            format!("result ≡ {first_res}"),
            ok_support,
        ));
    }

    // 3. Projections: `result ≡ p`.
    for (i, param) in params.iter().enumerate() {
        if Domain::of(param.ty) == result_domain
            && ok_cases.iter().all(|(args, res)| *res == args[i])
        {
            out.push(Clause::candidate(
                format!("eq_{}", param.name),
                ClauseKind::Ensures,
                format!("result ≡ {}", param.name),
                ok_support,
            ));
        }
    }

    // 4. `max` and `min` over unsigned integer parameters.
    if let Some(type_max) = scalar_max(sig.result()) {
        let nat_indices: Vec<usize> = params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| (Domain::of(p.ty) == Domain::Nat).then_some(i))
            .collect();

        for pos_a in 0..nat_indices.len() {
            for pos_b in (pos_a + 1)..nat_indices.len() {
                let i = nat_indices[pos_a];
                let j = nat_indices[pos_b];
                if ok_cases.iter().all(|(args, res)| {
                    match (as_uint(args[i]), as_uint(args[j]), as_uint(*res)) {
                        (Some(a), Some(b), Some(r)) => r == a.max(b),
                        _ => false,
                    }
                }) {
                    out.push(Clause::candidate(
                        format!("max_{}_{}", params[i].name, params[j].name),
                        ClauseKind::Ensures,
                        format!("result ≡ max {} {}", params[i].name, params[j].name),
                        ok_support,
                    ));
                }
                if ok_cases.iter().all(|(args, res)| {
                    match (as_uint(args[i]), as_uint(args[j]), as_uint(*res)) {
                        (Some(a), Some(b), Some(r)) => r == a.min(b),
                        _ => false,
                    }
                }) {
                    out.push(Clause::candidate(
                        format!("min_{}_{}", params[i].name, params[j].name),
                        ClauseKind::Ensures,
                        format!("result ≡ min {} {}", params[i].name, params[j].name),
                        ok_support,
                    ));
                }
            }
        }

        if nat_indices.len() == 3 {
            let (i, j, k) = (nat_indices[0], nat_indices[1], nat_indices[2]);
            if ok_cases.iter().all(|(args, res)| {
                match (
                    as_uint(args[i]),
                    as_uint(args[j]),
                    as_uint(args[k]),
                    as_uint(*res),
                ) {
                    (Some(a), Some(b), Some(c), Some(r)) => r == a.max(b.max(c)),
                    _ => false,
                }
            }) {
                out.push(Clause::candidate(
                    format!(
                        "max_{}_{}_{}",
                        params[i].name, params[j].name, params[k].name
                    ),
                    ClauseKind::Ensures,
                    format!(
                        "result ≡ max {} (max {} {})",
                        params[i].name, params[j].name, params[k].name
                    ),
                    ok_support,
                ));
            }
            if ok_cases.iter().all(|(args, res)| {
                match (
                    as_uint(args[i]),
                    as_uint(args[j]),
                    as_uint(args[k]),
                    as_uint(*res),
                ) {
                    (Some(a), Some(b), Some(c), Some(r)) => r == a.min(b.min(c)),
                    _ => false,
                }
            }) {
                out.push(Clause::candidate(
                    format!(
                        "min_{}_{}_{}",
                        params[i].name, params[j].name, params[k].name
                    ),
                    ClauseKind::Ensures,
                    format!(
                        "result ≡ min {} (min {} {})",
                        params[i].name, params[j].name, params[k].name
                    ),
                    ok_support,
                ));
            }
        }

        // 5. Bounds: `p ≤ result` and `result ≤ p` (never uses `≥`).
        for &i in &nat_indices {
            if ok_cases.iter().all(|(args, res)| {
                matches!((as_uint(args[i]), as_uint(*res)), (Some(a), Some(r)) if a <= r)
            }) {
                out.push(Clause::candidate(
                    format!("{}_le_result", params[i].name),
                    ClauseKind::Ensures,
                    format!("{} ≤ result", params[i].name),
                    ok_support,
                ));
            }
            if ok_cases.iter().all(|(args, res)| {
                matches!((as_uint(args[i]), as_uint(*res)), (Some(a), Some(r)) if r <= a)
            }) {
                out.push(Clause::candidate(
                    format!("result_le_{}", params[i].name),
                    ClauseKind::Ensures,
                    format!("result ≤ {}", params[i].name),
                    ok_support,
                ));
            }
        }

        // 6. Constant bounds. A sample may miss the true extrema, so these
        // suggestions can fail to prove. Skip constant results covered by (2).
        let (lo, hi) = ok_cases
            .iter()
            .filter_map(|(_, res)| as_uint(*res))
            .fold((type_max, 0), |(lo, hi), r| (lo.min(r), hi.max(r)));
        if lo < hi {
            if hi < type_max {
                out.push(Clause::candidate(
                    format!("result_le_{hi}"),
                    ClauseKind::Ensures,
                    format!("result ≤ {hi}"),
                    ok_support,
                ));
            }
            if lo > 0 {
                out.push(Clause::candidate(
                    format!("result_ge_{lo}"),
                    ClauseKind::Ensures,
                    format!("{lo} ≤ result"),
                    ok_support,
                ));
            }

            // 7. Clamps. A non-projection must hit its cap (hi), floor (lo), or both.
            // Since results vary, a matching clamp also returns the parameter.
            for &i in &nat_indices {
                let param = &params[i];
                if param.ty != sig.result() || ok_cases.iter().all(|(args, res)| args[i] == *res) {
                    continue;
                }
                let matches_clamp = |c, clamp: fn(u64, u64) -> u64| {
                    ok_cases.iter().all(|(args, res)| {
                        as_uint(args[i]).is_some_and(|p| *res == Value::UInt(clamp(p, c)))
                    })
                };
                if hi < type_max && matches_clamp(hi, u64::min) {
                    out.push(Clause::candidate(
                        format!("min_{}_{hi}", param.name),
                        ClauseKind::Ensures,
                        format!("result ≡ min {} {hi}", param.name),
                        ok_support,
                    ));
                } else if lo > 0 && matches_clamp(lo, u64::max) {
                    out.push(Clause::candidate(
                        format!("max_{}_{lo}", param.name),
                        ClauseKind::Ensures,
                        format!("result ≡ max {} {lo}", param.name),
                        ok_support,
                    ));
                } else if lo > 0 && hi < type_max {
                    let mut raised = false;
                    let mut lowered = false;
                    let matches_both = ok_cases.iter().all(|(args, res)| {
                        as_uint(args[i]).is_some_and(|p| {
                            if *res != Value::UInt(p.clamp(lo, hi)) {
                                return false;
                            }
                            if p < lo {
                                raised = true;
                            }
                            if p > hi {
                                lowered = true;
                            }
                            true
                        })
                    });
                    if matches_both && raised && lowered {
                        out.push(Clause::candidate(
                            format!("clamp_{}_{lo}_{hi}", param.name),
                            ClauseKind::Ensures,
                            format!("result ≡ min (max {} {lo}) {hi}", param.name),
                            ok_support,
                        ));
                    }
                }
            }
        }
    }

    // 8. Disjunctions: `result ≡ p ⊎ result ≡ q` (and 3-way if no 2-way held).
    let matching_indices: Vec<usize> = params
        .iter()
        .enumerate()
        .filter_map(|(i, p)| (Domain::of(p.ty) == result_domain).then_some(i))
        .collect();

    let mut emitted_pair_disj = false;
    for pos_a in 0..matching_indices.len() {
        for pos_b in (pos_a + 1)..matching_indices.len() {
            let i = matching_indices[pos_a];
            let j = matching_indices[pos_b];
            if ok_cases
                .iter()
                .all(|(args, res)| *res == args[i] || *res == args[j])
            {
                emitted_pair_disj = true;
                out.push(Clause::candidate(
                    format!("either_{}_{}", params[i].name, params[j].name),
                    ClauseKind::Ensures,
                    format!("result ≡ {} ⊎ result ≡ {}", params[i].name, params[j].name),
                    ok_support,
                ));
            }
        }
    }

    if !emitted_pair_disj && matching_indices.len() == 3 {
        let (i, j, k) = (
            matching_indices[0],
            matching_indices[1],
            matching_indices[2],
        );
        if ok_cases
            .iter()
            .all(|(args, res)| *res == args[i] || *res == args[j] || *res == args[k])
        {
            out.push(Clause::candidate(
                format!(
                    "either_{}_{}_{}",
                    params[i].name, params[j].name, params[k].name
                ),
                ClauseKind::Ensures,
                format!(
                    "result ≡ {} ⊎ result ≡ {} ⊎ result ≡ {}",
                    params[i].name, params[j].name, params[k].name
                ),
                ok_support,
            ));
        }
    }

    // Disambiguate any accidental ID collisions (e.g. from underscore-containing param names).
    let mut used_ids = HashSet::new();
    for clause in &mut out {
        clause.id = unique_id(&clause.id, &mut used_ids);
    }

    out
}

// ---------------------------------------------------------------------------
// Symbolic pinning engine (singletons, intervals, finite sets; never enumerates)
// ---------------------------------------------------------------------------

/// Reports whether a clause cannot be analyzed symbolically by the pinning engine.
pub fn is_clause_opaque(sig: &Sig, clause: &Clause) -> bool {
    parse_clause(sig, clause.kind(), clause.text()).is_none()
}

/// Computes symbolic pinning over the recorded `ok` cases.
pub fn compute_pinning(sig: &Sig, cases: &[Case], clauses: &[Clause]) -> Pinning {
    let inputs: Vec<&[Value]> = cases
        .iter()
        .filter(|c| matches!(c.outcome, OriginalOutcome::Ok(_)))
        .map(|c| c.args.as_slice())
        .collect();
    compute_pinning_slices(sig, &inputs, clauses)
}

/// Computes symbolic pinning over an arbitrary slice of argument tuples.
pub fn compute_pinning_inputs(sig: &Sig, inputs: &[Vec<Value>], clauses: &[Clause]) -> Pinning {
    let slices: Vec<&[Value]> = inputs.iter().map(Vec::as_slice).collect();
    compute_pinning_slices(sig, &slices, clauses)
}

fn compute_pinning_slices(sig: &Sig, inputs: &[&[Value]], clauses: &[Clause]) -> Pinning {
    let mut requires_preds = Vec::new();
    let mut ensures_preds = Vec::new();
    let mut opaque_clauses = 0usize;
    let mut opaque_requires = 0usize;

    for clause in clauses {
        match parse_clause(sig, clause.kind(), clause.text()) {
            Some(ParsedClause::Requires(pred)) => requires_preds.push(pred),
            Some(ParsedClause::Ensures(pred)) => ensures_preds.push(pred),
            None => {
                opaque_clauses += 1;
                if clause.kind() == ClauseKind::Requires {
                    opaque_requires += 1;
                }
            }
        }
    }

    // A parsed `ensures` the engine cannot evaluate, such as a disjunction of intervals, is
    // ignored like an unparsed one and counted as opaque too.
    let mut unanalysed = vec![false; ensures_preds.len()];
    let mut pinned = 0usize;
    for args in inputs {
        if args.len() != sig.params().len() {
            continue;
        }
        // Any recognized `requires` clause that rejects this input prevents pinning.
        if !requires_preds
            .iter()
            .all(|pred| eval_requires_pred(pred, args))
        {
            continue;
        }

        let mut allowed = ResultSet::full(sig.result());
        for (index, pred) in ensures_preds.iter().enumerate() {
            match eval_ensures_pred(pred, args, sig.result()) {
                Some(constraint) => allowed = allowed.intersect(constraint),
                None => unanalysed[index] = true,
            }
            if allowed.is_empty() {
                break;
            }
        }

        if allowed.is_singleton() {
            pinned += 1;
        }
    }

    Pinning {
        pinned,
        total: inputs.len(),
        opaque_clauses: opaque_clauses + unanalysed.iter().filter(|&&skipped| skipped).count(),
        opaque_requires,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ResultSet {
    Int(IntSet),
    Bool(BoolSet),
}

impl ResultSet {
    fn full(ty: ScalarType) -> Self {
        match scalar_max(ty) {
            Some(hi) => Self::Int(IntSet::interval(0, hi, Vec::new())),
            None => Self::Bool(BoolSet {
                allow_false: true,
                allow_true: true,
            }),
        }
    }

    fn empty(ty: ScalarType) -> Self {
        match scalar_max(ty) {
            Some(_) => Self::Int(IntSet::Empty),
            None => Self::Bool(BoolSet {
                allow_false: false,
                allow_true: false,
            }),
        }
    }

    fn is_empty(&self) -> bool {
        match self {
            Self::Int(s) => matches!(s, IntSet::Empty),
            Self::Bool(b) => !b.allow_false && !b.allow_true,
        }
    }

    fn is_singleton(&self) -> bool {
        match self {
            Self::Int(s) => matches!(s, IntSet::Singleton(_)),
            Self::Bool(b) => b.allow_false ^ b.allow_true,
        }
    }

    fn intersect(self, other: Self) -> Self {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => Self::Int(a.intersect(b)),
            (Self::Bool(a), Self::Bool(b)) => Self::Bool(BoolSet {
                allow_false: a.allow_false && b.allow_false,
                allow_true: a.allow_true && b.allow_true,
            }),
            (Self::Int(_), Self::Bool(_)) => Self::Int(IntSet::Empty),
            (Self::Bool(_), Self::Int(_)) => Self::Bool(BoolSet {
                allow_false: false,
                allow_true: false,
            }),
        }
    }

    fn union(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => a.union(b).map(Self::Int),
            (Self::Bool(a), Self::Bool(b)) => Some(Self::Bool(BoolSet {
                allow_false: a.allow_false || b.allow_false,
                allow_true: a.allow_true || b.allow_true,
            })),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct BoolSet {
    allow_false: bool,
    allow_true: bool,
}

/// Symbolic representation of a subset of `0..=u64::MAX`.
///
/// Invariants:
/// - `Interval { lo, hi, excluded }`: `lo <= hi`, `excluded` is sorted and deduplicated with
///   every element in `lo..=hi`, and cardinality >= 2.
/// - `Finite(vals)`: sorted, deduplicated, `vals.len() >= 2`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum IntSet {
    Empty,
    Singleton(u64),
    Interval {
        lo: u64,
        hi: u64,
        excluded: Vec<u64>,
    },
    Finite(Vec<u64>),
}

impl IntSet {
    fn interval(lo: u64, hi: u64, mut excluded: Vec<u64>) -> Self {
        if lo > hi {
            return Self::Empty;
        }
        excluded.retain(|&v| v >= lo && v <= hi);
        excluded.sort_unstable();
        excluded.dedup();
        let span = u128::from(hi) - u128::from(lo) + 1;
        let remaining = span - excluded.len() as u128;
        match remaining {
            0 => Self::Empty,
            1 => {
                // `hi - lo == excluded.len()`, so scanning takes at most `excluded.len() + 1` steps.
                let mut candidate = lo;
                for &ex in &excluded {
                    if candidate == ex {
                        candidate += 1;
                    } else {
                        break;
                    }
                }
                Self::Singleton(candidate)
            }
            _ => Self::Interval { lo, hi, excluded },
        }
    }

    fn finite(mut vals: Vec<u64>) -> Self {
        vals.sort_unstable();
        vals.dedup();
        match vals.len() {
            0 => Self::Empty,
            1 => Self::Singleton(vals[0]),
            _ => Self::Finite(vals),
        }
    }

    fn contains(&self, v: u64) -> bool {
        match self {
            Self::Empty => false,
            Self::Singleton(s) => *s == v,
            Self::Interval { lo, hi, excluded } => {
                v >= *lo && v <= *hi && excluded.binary_search(&v).is_err()
            }
            Self::Finite(vals) => vals.binary_search(&v).is_ok(),
        }
    }

    fn intersect(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Singleton(v), set) | (set, Self::Singleton(v)) => {
                if set.contains(v) {
                    Self::Singleton(v)
                } else {
                    Self::Empty
                }
            }
            (Self::Finite(a), Self::Finite(b)) => {
                let kept = a
                    .into_iter()
                    .filter(|v| b.binary_search(v).is_ok())
                    .collect();
                Self::finite(kept)
            }
            (Self::Finite(vals), set @ Self::Interval { .. })
            | (set @ Self::Interval { .. }, Self::Finite(vals)) => {
                let kept = vals.into_iter().filter(|&v| set.contains(v)).collect();
                Self::finite(kept)
            }
            (
                Self::Interval {
                    lo: lo1,
                    hi: hi1,
                    excluded: mut ex1,
                },
                Self::Interval {
                    lo: lo2,
                    hi: hi2,
                    excluded: ex2,
                },
            ) => {
                let lo = lo1.max(lo2);
                let hi = hi1.min(hi2);
                ex1.extend(ex2);
                Self::interval(lo, hi, ex1)
            }
        }
    }

    fn union(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Empty, s) | (s, Self::Empty) => Some(s),
            (Self::Singleton(a), Self::Singleton(b)) => Some(Self::finite(vec![a, b])),
            (Self::Singleton(v), Self::Finite(mut vals))
            | (Self::Finite(mut vals), Self::Singleton(v)) => {
                vals.push(v);
                Some(Self::finite(vals))
            }
            (Self::Finite(mut a), Self::Finite(b)) => {
                a.extend(b);
                Some(Self::finite(a))
            }
            // Conservatively refuse to merge arbitrary intervals so we never approximate upward.
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ParsedClause {
    Requires(Pred),
    Ensures(Pred),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Pred {
    Atom(AtomPred),
    Disj(Vec<AtomPred>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RelOp {
    Eq,
    Ne,
    Le,
    Lt,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AtomPred {
    op: RelOp,
    lhs: Term,
    rhs: Term,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Term {
    Result,
    Param(usize),
    UInt(u64),
    Bool(bool),
    Max(Box<Term>, Box<Term>),
    Min(Box<Term>, Box<Term>),
}

impl Term {
    fn mentions_result(&self) -> bool {
        match self {
            Self::Result => true,
            Self::Param(_) | Self::UInt(_) | Self::Bool(_) => false,
            Self::Max(a, b) | Self::Min(a, b) => a.mentions_result() || b.mentions_result(),
        }
    }

    fn domain(&self, sig: &Sig) -> Domain {
        match self {
            Self::Result => Domain::of(sig.result()),
            Self::Param(i) => Domain::of(sig.params()[*i].ty),
            Self::UInt(_) | Self::Max(_, _) | Self::Min(_, _) => Domain::Nat,
            Self::Bool(_) => Domain::Bool,
        }
    }

    fn eval_no_result(&self, args: &[Value]) -> Option<Value> {
        match self {
            Self::Result => None,
            Self::Param(i) => args.get(*i).copied(),
            Self::UInt(n) => Some(Value::UInt(*n)),
            Self::Bool(b) => Some(Value::Bool(*b)),
            Self::Max(a, b) => match (a.eval_no_result(args)?, b.eval_no_result(args)?) {
                (Value::UInt(x), Value::UInt(y)) => Some(Value::UInt(x.max(y))),
                _ => None,
            },
            Self::Min(a, b) => match (a.eval_no_result(args)?, b.eval_no_result(args)?) {
                (Value::UInt(x), Value::UInt(y)) => Some(Value::UInt(x.min(y))),
                _ => None,
            },
        }
    }
}

fn parse_clause(sig: &Sig, kind: ClauseKind, text: &str) -> Option<ParsedClause> {
    let allow_result = kind == ClauseKind::Ensures;
    let pred = parse_pred(sig, text, allow_result)?;
    match kind {
        ClauseKind::Requires => Some(ParsedClause::Requires(pred)),
        ClauseKind::Ensures => Some(ParsedClause::Ensures(pred)),
    }
}

fn parse_pred(sig: &Sig, text: &str, allow_result: bool) -> Option<Pred> {
    let text = strip_outer_parens(text.trim())?;
    let parts = split_top_level_char(text, '⊎')?;
    if parts.len() == 1 {
        Some(Pred::Atom(parse_atom(sig, parts[0], allow_result)?))
    } else {
        let mut atoms = Vec::with_capacity(parts.len());
        for part in parts {
            atoms.push(parse_atom(sig, part, allow_result)?);
        }
        Some(Pred::Disj(atoms))
    }
}

fn parse_atom(sig: &Sig, text: &str, allow_result: bool) -> Option<AtomPred> {
    let text = strip_outer_parens(text.trim())?;
    let (lhs_str, op, rhs_str) = split_top_level_rel(text)?;
    let lhs = parse_term(sig, lhs_str)?;
    let rhs = parse_term(sig, rhs_str)?;
    if !allow_result && (lhs.mentions_result() || rhs.mentions_result()) {
        return None;
    }
    let lhs_dom = lhs.domain(sig);
    let rhs_dom = rhs.domain(sig);
    if lhs_dom != rhs_dom {
        return None;
    }
    if matches!(op, RelOp::Le | RelOp::Lt) && lhs_dom != Domain::Nat {
        return None;
    }
    // Reject complex terms embedding `result` inside `max`/`min` so evaluation stays exact.
    if (lhs.mentions_result() && lhs != Term::Result)
        || (rhs.mentions_result() && rhs != Term::Result)
    {
        return None;
    }
    Some(AtomPred { op, lhs, rhs })
}

fn parse_term(sig: &Sig, text: &str) -> Option<Term> {
    let text = strip_outer_parens(text.trim())?;
    if text.is_empty() {
        return None;
    }
    let tokens = split_top_level_whitespace(text)?;
    match tokens.as_slice() {
        [single] => {
            if *single == "result" {
                return Some(Term::Result);
            }
            if *single == "true" {
                return Some(Term::Bool(true));
            }
            if *single == "false" {
                return Some(Term::Bool(false));
            }
            if single.bytes().all(|b| b.is_ascii_digit()) {
                return single.parse::<u64>().ok().map(Term::UInt);
            }
            sig.params()
                .iter()
                .position(|p| p.name == *single)
                .map(Term::Param)
        }
        [head, a, b] if *head == "max" || *head == "min" => {
            let ta = parse_term(sig, a)?;
            let tb = parse_term(sig, b)?;
            if ta.domain(sig) != Domain::Nat || tb.domain(sig) != Domain::Nat {
                return None;
            }
            if *head == "max" {
                Some(Term::Max(Box::new(ta), Box::new(tb)))
            } else {
                Some(Term::Min(Box::new(ta), Box::new(tb)))
            }
        }
        _ => None,
    }
}

fn strip_outer_parens(mut s: &str) -> Option<&str> {
    loop {
        s = s.trim();
        if !s.starts_with('(') {
            return check_parens_balanced(s).then_some(s);
        }
        let mut depth = 0usize;
        let mut closes_at_end = false;
        for (idx, ch) in s.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        closes_at_end = idx + ch.len_utf8() == s.len();
                        break;
                    }
                }
                _ => {}
            }
        }
        if depth != 0 {
            return None;
        }
        if closes_at_end {
            s = &s[1..s.len() - 1];
        } else {
            return check_parens_balanced(s).then_some(s);
        }
    }
}

fn check_parens_balanced(s: &str) -> bool {
    let mut depth = 0usize;
    for ch in s.chars() {
        match ch {
            '(' => depth += 1,
            ')' => {
                if let Some(d) = depth.checked_sub(1) {
                    depth = d;
                } else {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn split_top_level_char(s: &str, sep: char) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1)?,
            c if c == sep && depth == 0 => {
                parts.push(s[start..idx].trim());
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    parts.push(s[start..].trim());
    Some(parts)
}

fn split_top_level_rel(s: &str) -> Option<(&str, RelOp, &str)> {
    let mut depth = 0usize;
    let mut found: Option<(usize, usize, RelOp)> = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.checked_sub(1)?,
            _ if depth == 0 => {
                let op = match ch {
                    '≡' => Some(RelOp::Eq),
                    '≢' => Some(RelOp::Ne),
                    '≤' => Some(RelOp::Le),
                    '<' => Some(RelOp::Lt),
                    _ => None,
                };
                if let Some(op) = op {
                    if found.is_some() {
                        // Multiple top-level relation operators in one atom are opaque.
                        return None;
                    }
                    found = Some((idx, idx + ch.len_utf8(), op));
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    let (start, end, op) = found?;
    Some((s[..start].trim(), op, s[end..].trim()))
}

fn split_top_level_whitespace(s: &str) -> Option<Vec<&str>> {
    let mut tokens = Vec::new();
    let mut depth = 0usize;
    let mut start: Option<usize> = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => {
                if start.is_none() {
                    start = Some(idx);
                }
                depth += 1;
            }
            ')' => {
                depth = depth.checked_sub(1)?;
            }
            c if c.is_whitespace() && depth == 0 => {
                if let Some(st) = start.take() {
                    tokens.push(&s[st..idx]);
                }
            }
            _ => {
                if start.is_none() {
                    start = Some(idx);
                }
            }
        }
    }
    if depth != 0 {
        return None;
    }
    if let Some(st) = start {
        tokens.push(&s[st..]);
    }
    Some(tokens)
}

fn eval_requires_pred(pred: &Pred, args: &[Value]) -> bool {
    match pred {
        Pred::Atom(atom) => eval_ground_atom(atom, args).unwrap_or(true),
        Pred::Disj(atoms) => atoms
            .iter()
            .any(|atom| eval_ground_atom(atom, args).unwrap_or(true)),
    }
}

fn eval_ground_atom(atom: &AtomPred, args: &[Value]) -> Option<bool> {
    let l = atom.lhs.eval_no_result(args)?;
    let r = atom.rhs.eval_no_result(args)?;
    match atom.op {
        RelOp::Eq => Some(l == r),
        RelOp::Ne => Some(l != r),
        RelOp::Le => Some(as_uint(l)? <= as_uint(r)?),
        RelOp::Lt => Some(as_uint(l)? < as_uint(r)?),
    }
}

fn eval_ensures_pred(pred: &Pred, args: &[Value], result_ty: ScalarType) -> Option<ResultSet> {
    match pred {
        Pred::Atom(atom) => eval_ensures_atom(atom, args, result_ty),
        Pred::Disj(atoms) => {
            let mut acc = ResultSet::empty(result_ty);
            for atom in atoms {
                let set = eval_ensures_atom(atom, args, result_ty)?;
                acc = acc.union(set)?;
            }
            Some(acc)
        }
    }
}

fn eval_ensures_atom(atom: &AtomPred, args: &[Value], result_ty: ScalarType) -> Option<ResultSet> {
    match (&atom.lhs, &atom.rhs) {
        (Term::Result, Term::Result) => {
            let holds = matches!(atom.op, RelOp::Eq | RelOp::Le);
            Some(if holds {
                ResultSet::full(result_ty)
            } else {
                ResultSet::empty(result_ty)
            })
        }
        (Term::Result, other) => {
            let val = other.eval_no_result(args)?;
            Some(constraint_result_op_val(atom.op, val, result_ty))
        }
        (other, Term::Result) => {
            let val = other.eval_no_result(args)?;
            Some(constraint_val_op_result(val, atom.op, result_ty))
        }
        _ => {
            let holds = eval_ground_atom(atom, args)?;
            Some(if holds {
                ResultSet::full(result_ty)
            } else {
                ResultSet::empty(result_ty)
            })
        }
    }
}

fn constraint_result_op_val(op: RelOp, val: Value, result_ty: ScalarType) -> ResultSet {
    match (val, scalar_max(result_ty)) {
        (Value::UInt(v), Some(max_v)) => {
            let set = match op {
                RelOp::Eq => {
                    if v <= max_v {
                        IntSet::Singleton(v)
                    } else {
                        IntSet::Empty
                    }
                }
                RelOp::Ne => IntSet::interval(0, max_v, vec![v]),
                RelOp::Le => IntSet::interval(0, v.min(max_v), Vec::new()),
                RelOp::Lt => {
                    if v == 0 {
                        IntSet::Empty
                    } else {
                        IntSet::interval(0, (v - 1).min(max_v), Vec::new())
                    }
                }
            };
            ResultSet::Int(set)
        }
        (Value::Bool(b), None) => {
            let set = match op {
                RelOp::Eq => BoolSet {
                    allow_false: !b,
                    allow_true: b,
                },
                RelOp::Ne => BoolSet {
                    allow_false: b,
                    allow_true: !b,
                },
                RelOp::Le | RelOp::Lt => BoolSet {
                    allow_false: false,
                    allow_true: false,
                },
            };
            ResultSet::Bool(set)
        }
        _ => ResultSet::empty(result_ty),
    }
}

fn constraint_val_op_result(val: Value, op: RelOp, result_ty: ScalarType) -> ResultSet {
    match (val, scalar_max(result_ty)) {
        (Value::UInt(v), Some(max_v)) => {
            let set = match op {
                RelOp::Eq => {
                    if v <= max_v {
                        IntSet::Singleton(v)
                    } else {
                        IntSet::Empty
                    }
                }
                RelOp::Ne => IntSet::interval(0, max_v, vec![v]),
                RelOp::Le => IntSet::interval(v, max_v, Vec::new()),
                RelOp::Lt => {
                    if v >= max_v {
                        IntSet::Empty
                    } else {
                        IntSet::interval(v + 1, max_v, Vec::new())
                    }
                }
            };
            ResultSet::Int(set)
        }
        (Value::Bool(_), None) => constraint_result_op_val(op, val, result_ty),
        _ => ResultSet::empty(result_ty),
    }
}

/// Helper used by tests to assert no emitted clause contradicts the recording.
#[cfg(test)]
fn verify_sound_against_cases(sig: &Sig, cases: &[Case], clauses: &[Clause]) -> Result<()> {
    use anyhow::ensure;
    for clause in clauses {
        let parsed = parse_clause(sig, clause.kind(), clause.text())
            .with_context(|| format!("emitted clause {:?} was not parseable", clause.text()))?;
        match parsed {
            ParsedClause::Requires(pred) => {
                for case in cases {
                    let holds = eval_requires_pred(&pred, &case.args);
                    match case.outcome {
                        OriginalOutcome::Ok(_) => ensure!(
                            holds,
                            "requires {:?} excluded ok case {:?}",
                            clause.text(),
                            case
                        ),
                        OriginalOutcome::Error(_) => ensure!(
                            !holds,
                            "requires {:?} failed to exclude error case {:?}",
                            clause.text(),
                            case
                        ),
                    }
                }
            }
            ParsedClause::Ensures(pred) => {
                for case in cases {
                    if let OriginalOutcome::Ok(result) = case.outcome {
                        let set = eval_ensures_pred(&pred, &case.args, sig.result())
                            .with_context(|| format!("evaluating {:?}", clause.text()))?;
                        let satisfied = match (set, result) {
                            (ResultSet::Int(s), Value::UInt(v)) => s.contains(v),
                            (ResultSet::Bool(b), Value::Bool(v)) => {
                                if v {
                                    b.allow_true
                                } else {
                                    b.allow_false
                                }
                            }
                            _ => false,
                        };
                        ensure!(
                            satisfied,
                            "ensures {:?} falsified by case {:?}",
                            clause.text(),
                            case
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;
    use crate::cli::{Cli, dispatch};
    use crate::manifest::SourceLang;
    use crate::model::{ProvedBuild, write_cases};
    use clap::Parser;

    fn ok_case(func: &str, args: Vec<Value>, res: Value) -> Case {
        Case {
            func: func.to_owned(),
            args,
            outcome: OriginalOutcome::Ok(res),
        }
    }

    fn err_case(func: &str, args: Vec<Value>, msg: &str) -> Case {
        Case {
            func: func.to_owned(),
            args,
            outcome: OriginalOutcome::Error(msg.to_owned()),
        }
    }

    fn max_cases_u8() -> Vec<Case> {
        let pairs = [
            (0, 0),
            (0, 1),
            (1, 0),
            (0, 255),
            (255, 0),
            (255, 255),
            (10, 20),
            (20, 10),
            (42, 42),
            (100, 200),
            (200, 100),
            (7, 13),
        ];
        pairs
            .into_iter()
            .map(|(x, y)| {
                ok_case(
                    "max",
                    vec![Value::UInt(x), Value::UInt(y)],
                    Value::UInt(x.max(y)),
                )
            })
            .collect()
    }

    #[test]
    fn max_yields_exact_and_three_bound_clauses_and_pinning_behaves() {
        let sig: Sig = "(x: u8, y: u8) -> u8".parse().unwrap();
        let cases = max_cases_u8();
        let clauses = infer_candidates(&sig, &cases);

        let texts: Vec<(ClauseKind, &str)> = clauses.iter().map(|c| (c.kind(), c.text())).collect();
        assert_eq!(
            texts,
            vec![
                (ClauseKind::Ensures, "result ≡ max x y"),
                (ClauseKind::Ensures, "x ≤ result"),
                (ClauseKind::Ensures, "y ≤ result"),
                (ClauseKind::Ensures, "result ≡ x ⊎ result ≡ y"),
            ]
        );
        for clause in &clauses {
            assert_eq!(clause.support, Some(cases.len()));
            assert_eq!(clause.status(), ClauseStatus::Candidate);
        }
        verify_sound_against_cases(&sig, &cases, &clauses).unwrap();

        // The three bound clauses alone pin 100% of recorded inputs.
        let three_bounds: Vec<Clause> = clauses
            .iter()
            .filter(|c| c.text() != "result ≡ max x y")
            .cloned()
            .collect();
        assert_eq!(three_bounds.len(), 3);
        let pin_three = compute_pinning(&sig, &cases, &three_bounds);
        assert_eq!(pin_three.pinned, cases.len());
        assert_eq!(pin_three.total, cases.len());
        assert_eq!(pin_three.opaque_clauses, 0);
        assert_eq!(pin_three.percent(), 100.0);

        // Dropping `y ≤ result` lowers pinning (inputs with x < y admit both x and y).
        let dropped_y: Vec<Clause> = three_bounds
            .into_iter()
            .filter(|c| c.text() != "y ≤ result")
            .collect();
        let pin_dropped = compute_pinning(&sig, &cases, &dropped_y);
        assert_eq!(pin_dropped.total, cases.len());
        // Pairs with x >= y: (0,0), (1,0), (255,0), (255,255), (20,10), (42,42), (200,100) => 7/12
        assert_eq!(pin_dropped.pinned, 7);
        assert!(pin_dropped.share() < pin_three.share());

        // `result ≡ max x y` alone also pins 100%.
        let pin_exact = compute_pinning(&sig, &cases, &clauses[..1]);
        assert_eq!(pin_exact.pinned, cases.len());
        assert_eq!(pin_exact.percent(), 100.0);
    }

    #[test]
    fn u64_pinning_is_symbolic_and_never_enumerates() {
        let sig: Sig = "(x: u64, y: u64) -> u64".parse().unwrap();
        let cases = vec![
            ok_case(
                "max64",
                vec![Value::UInt(0), Value::UInt(u64::MAX)],
                Value::UInt(u64::MAX),
            ),
            ok_case(
                "max64",
                vec![Value::UInt(u64::MAX), Value::UInt(0)],
                Value::UInt(u64::MAX),
            ),
            ok_case(
                "max64",
                vec![Value::UInt(u64::MAX - 1), Value::UInt(u64::MAX)],
                Value::UInt(u64::MAX),
            ),
            ok_case(
                "max64",
                vec![Value::UInt(1_000_000_000_000), Value::UInt(42)],
                Value::UInt(1_000_000_000_000),
            ),
            ok_case(
                "max64",
                vec![Value::UInt(u64::MAX), Value::UInt(u64::MAX)],
                Value::UInt(u64::MAX),
            ),
        ];

        let clauses = infer_candidates(&sig, &cases);
        verify_sound_against_cases(&sig, &cases, &clauses).unwrap();
        let bounds: Vec<Clause> = clauses
            .iter()
            .filter(|c| c.text() != "result ≡ max x y")
            .cloned()
            .collect();
        assert_eq!(bounds.len(), 4);
        assert!(bounds.iter().any(|c| c.text() == "1000000000000 ≤ result"));

        // Full u64 domain intervals + finite sets settle immediately without enumerating.
        let pin_all = compute_pinning(&sig, &cases, &bounds);
        assert_eq!(pin_all.pinned, cases.len());
        assert_eq!(pin_all.percent(), 100.0);

        // Single lower bound `x ≤ result` on u64: only pins inputs where x == u64::MAX.
        let only_x_le = vec![Clause::candidate(
            "x_le_result",
            ClauseKind::Ensures,
            "x ≤ result",
            cases.len(),
        )];
        let pin_lower = compute_pinning(&sig, &cases, &only_x_le);
        // (u64::MAX, 0) and (u64::MAX, u64::MAX) have interval [u64::MAX, u64::MAX] => 2 pinned.
        assert_eq!(pin_lower.pinned, 2);
        assert_eq!(pin_lower.total, 5);

        // Unconstrained full u64 domain (empty clause list): 0 pinned.
        let pin_none = compute_pinning(&sig, &cases, &[]);
        assert_eq!(pin_none.pinned, 0);
        assert_eq!(pin_none.total, 5);

        // Interval with exclusion near boundary: `[0, 1]` excluding `0` collapses to singleton `1`.
        let near_zero = vec![
            Clause::candidate("ub", ClauseKind::Ensures, "result ≤ 1", 1),
            Clause::candidate("nz", ClauseKind::Ensures, "result ≢ 0", 1),
        ];
        let pin_ex = compute_pinning(&sig, &cases, &near_zero);
        assert_eq!(pin_ex.pinned, cases.len());
    }

    #[test]
    fn div_yields_requires_y_ne_zero_and_never_excludes_ok() {
        let sig: Sig = "(x: u8, y: u8) -> u8".parse().unwrap();
        let cases = vec![
            ok_case("div", vec![Value::UInt(0), Value::UInt(1)], Value::UInt(0)),
            ok_case("div", vec![Value::UInt(5), Value::UInt(2)], Value::UInt(2)),
            ok_case("div", vec![Value::UInt(15), Value::UInt(3)], Value::UInt(5)),
            ok_case(
                "div",
                vec![Value::UInt(255), Value::UInt(1)],
                Value::UInt(255),
            ),
            err_case(
                "div",
                vec![Value::UInt(0), Value::UInt(0)],
                "ZeroDivisionError",
            ),
            err_case(
                "div",
                vec![Value::UInt(5), Value::UInt(0)],
                "ZeroDivisionError",
            ),
            err_case(
                "div",
                vec![Value::UInt(255), Value::UInt(0)],
                "ZeroDivisionError",
            ),
        ];

        let clauses = infer_candidates(&sig, &cases);
        verify_sound_against_cases(&sig, &cases, &clauses).unwrap();

        let reqs: Vec<&Clause> = clauses
            .iter()
            .filter(|c| c.kind() == ClauseKind::Requires)
            .collect();
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].text(), "y ≢ 0");
        assert_eq!(reqs[0].support, Some(cases.len()));

        // `result ≤ x` also holds on all ok cases of unsigned division.
        let ensures: Vec<&str> = clauses
            .iter()
            .filter(|c| c.kind() == ClauseKind::Ensures)
            .map(Clause::text)
            .collect();
        assert_eq!(ensures, vec!["result ≤ x"]);

        // Single error case `(5, 0)` with ok `(5, 2)`: `x ≢ 5` would exclude an ok case,
        // so only `y ≢ 0` may be emitted.
        let narrow = vec![
            ok_case("div", vec![Value::UInt(5), Value::UInt(2)], Value::UInt(2)),
            err_case(
                "div",
                vec![Value::UInt(5), Value::UInt(0)],
                "ZeroDivisionError",
            ),
        ];
        let narrow_reqs: Vec<String> = infer_candidates(&sig, &narrow)
            .into_iter()
            .filter(|c| c.kind() == ClauseKind::Requires)
            .map(|c| c.text().to_owned())
            .collect();
        assert_eq!(narrow_reqs, vec!["y ≢ 0"]);

        // If an ok case ALSO has y = 0, `y ≢ 0` must NOT be emitted.
        let mut with_ok_zero = cases.clone();
        with_ok_zero.push(ok_case(
            "div",
            vec![Value::UInt(7), Value::UInt(0)],
            Value::UInt(0),
        ));
        let clauses_no_req = infer_candidates(&sig, &with_ok_zero);
        assert!(
            clauses_no_req
                .iter()
                .all(|c| c.kind() != ClauseKind::Requires)
        );
        verify_sound_against_cases(&sig, &with_ok_zero, &clauses_no_req).unwrap();

        // If an error case occurs at y = 1 as well, `y ≢ 0` does not exclude every error
        // case and must NOT be emitted.
        let mut with_other_err = cases;
        with_other_err.push(err_case(
            "div",
            vec![Value::UInt(7), Value::UInt(1)],
            "boom",
        ));
        let clauses_mixed_err = infer_candidates(&sig, &with_other_err);
        assert!(
            clauses_mixed_err
                .iter()
                .all(|c| c.kind() != ClauseKind::Requires)
        );
        verify_sound_against_cases(&sig, &with_other_err, &clauses_mixed_err).unwrap();
    }

    #[test]
    fn min_projection_constant_bool_and_arity_three_templates() {
        // min
        let sig2: Sig = "(x: u16, y: u16) -> u16".parse().unwrap();
        let min_cases = vec![
            ok_case("min", vec![Value::UInt(0), Value::UInt(5)], Value::UInt(0)),
            ok_case("min", vec![Value::UInt(5), Value::UInt(0)], Value::UInt(0)),
            ok_case("min", vec![Value::UInt(3), Value::UInt(7)], Value::UInt(3)),
            ok_case("min", vec![Value::UInt(9), Value::UInt(2)], Value::UInt(2)),
        ];
        let min_clauses = infer_candidates(&sig2, &min_cases);
        let texts: Vec<&str> = min_clauses.iter().map(Clause::text).collect();
        assert_eq!(
            texts,
            vec![
                "result ≡ min x y",
                "result ≤ x",
                "result ≤ y",
                "result ≤ 3",
                "result ≡ x ⊎ result ≡ y",
            ]
        );
        verify_sound_against_cases(&sig2, &min_cases, &min_clauses).unwrap();
        let min_bounds: Vec<Clause> = min_clauses[1..].to_vec();
        assert_eq!(
            compute_pinning(&sig2, &min_cases, &min_bounds).percent(),
            100.0
        );

        // constant
        let sig1: Sig = "(x: u8) -> u8".parse().unwrap();
        let const_cases = vec![
            ok_case("c", vec![Value::UInt(0)], Value::UInt(7)),
            ok_case("c", vec![Value::UInt(255)], Value::UInt(7)),
        ];
        let const_clauses = infer_candidates(&sig1, &const_cases);
        assert_eq!(
            const_clauses.iter().map(Clause::text).collect::<Vec<_>>(),
            vec!["result ≡ 7"]
        );
        assert_eq!(
            compute_pinning(&sig1, &const_cases, &const_clauses).percent(),
            100.0
        );

        // projection (bool) — must never emit integer operators
        let sig_bool: Sig = "(a: bool, b: u8) -> bool".parse().unwrap();
        let bool_cases = vec![
            ok_case(
                "f",
                vec![Value::Bool(true), Value::UInt(0)],
                Value::Bool(true),
            ),
            ok_case(
                "f",
                vec![Value::Bool(false), Value::UInt(1)],
                Value::Bool(false),
            ),
        ];
        let bool_clauses = infer_candidates(&sig_bool, &bool_cases);
        assert_eq!(
            bool_clauses.iter().map(Clause::text).collect::<Vec<_>>(),
            vec!["result ≡ a"]
        );
        assert_eq!(
            compute_pinning(&sig_bool, &bool_cases, &bool_clauses).percent(),
            100.0
        );

        // arity 3 max3
        let sig3: Sig = "(x: u8, y: u8, z: u8) -> u8".parse().unwrap();
        let max3_cases = vec![
            ok_case(
                "max3",
                vec![Value::UInt(1), Value::UInt(2), Value::UInt(3)],
                Value::UInt(3),
            ),
            ok_case(
                "max3",
                vec![Value::UInt(9), Value::UInt(2), Value::UInt(3)],
                Value::UInt(9),
            ),
            ok_case(
                "max3",
                vec![Value::UInt(1), Value::UInt(8), Value::UInt(3)],
                Value::UInt(8),
            ),
        ];
        let max3_clauses = infer_candidates(&sig3, &max3_cases);
        assert_eq!(
            max3_clauses.iter().map(Clause::text).collect::<Vec<_>>(),
            vec![
                "result ≡ max x (max y z)",
                "x ≤ result",
                "y ≤ result",
                "z ≤ result",
                "result ≤ 9",
                "3 ≤ result",
                "result ≡ x ⊎ result ≡ y ⊎ result ≡ z",
            ]
        );
        verify_sound_against_cases(&sig3, &max3_cases, &max3_clauses).unwrap();
        assert_eq!(
            compute_pinning(&sig3, &max3_cases, &max3_clauses[1..]).percent(),
            100.0
        );
    }

    #[test]
    fn sampled_remainder_yields_a_constant_upper_bound() {
        let sig: Sig = "(x: u16) -> u16".parse().unwrap();
        let cases: Vec<_> = crate::domain::sample(&sig, 256, crate::domain::DEFAULT_SEED)
            .into_iter()
            .map(|args| {
                let x = as_uint(args[0]).unwrap();
                ok_case("rem", args, Value::UInt(x % 10))
            })
            .collect();
        let clauses = infer_candidates(&sig, &cases);
        assert_eq!(
            clauses
                .iter()
                .map(|c| (c.id.as_str(), c.text()))
                .collect::<Vec<_>>(),
            vec![("result_le_x", "result ≤ x"), ("result_le_9", "result ≤ 9")]
        );
        verify_sound_against_cases(&sig, &cases, &clauses).unwrap();
        let pin = compute_pinning(&sig, &cases, &clauses);
        assert_eq!((pin.pinned, pin.total), (1, 256));
    }

    #[test]
    fn clamps_pin_every_u8_input() {
        let sig: Sig = "(x: u8) -> u8".parse().unwrap();
        let check = |id: &str, text: &str, f: fn(u64) -> u64| {
            let cases: Vec<_> = (0..=255)
                .map(|x| ok_case("clamp", vec![Value::UInt(x)], Value::UInt(f(x))))
                .collect();
            let clauses = infer_candidates(&sig, &cases);
            assert!(clauses.iter().any(|c| c.id == id && c.text() == text));
            verify_sound_against_cases(&sig, &cases, &clauses).unwrap();
            let pin = compute_pinning(&sig, &cases, &clauses);
            assert_eq!((pin.pinned, pin.total), (256, 256));
        };
        check("min_x_100", "result ≡ min x 100", |x| x.min(100));
        check("max_x_10", "result ≡ max x 10", |x| x.max(10));
        check("clamp_x_10_100", "result ≡ min (max x 10) 100", |x| {
            x.clamp(10, 100)
        });

        // One-sided clamps must not also emit a two-sided clamp clause, even on a
        // sample whose observed extrema are both strictly inside the type range.
        for f in [|x: u64| x.min(100), |x: u64| x.max(10)] {
            let exhaustive: Vec<_> = (0..=255)
                .map(|x| ok_case("clamp", vec![Value::UInt(x)], Value::UInt(f(x))))
                .collect();
            let clauses = infer_candidates(&sig, &exhaustive);
            assert!(
                clauses.iter().all(|c| !c.id.starts_with("clamp_")),
                "unexpected two-sided clamp for one-sided function: {clauses:?}"
            );
        }
        let sampled_one_sided: Vec<_> = [10u64, 50, 150]
            .into_iter()
            .map(|x| ok_case("clamp", vec![Value::UInt(x)], Value::UInt(x.min(100))))
            .collect();
        let sampled_clauses = infer_candidates(&sig, &sampled_one_sided);
        assert!(
            sampled_clauses
                .iter()
                .any(|c| c.id == "min_x_100" && c.text() == "result ≡ min x 100")
        );
        assert!(
            sampled_clauses.iter().all(|c| !c.id.starts_with("clamp_")),
            "unexpected two-sided clamp when floor was never hit: {sampled_clauses:?}"
        );
    }

    #[test]
    fn clamps_skip_projections_and_mismatched_widths() {
        let sig: Sig = "(x: u8, y: u16) -> u8".parse().unwrap();
        // Both min x 100 and min y 100 fit, but x is unchanged and y is wider.
        let cases = vec![
            ok_case("f", vec![Value::UInt(1), Value::UInt(1)], Value::UInt(1)),
            ok_case(
                "f",
                vec![Value::UInt(100), Value::UInt(200)],
                Value::UInt(100),
            ),
        ];
        let clauses = infer_candidates(&sig, &cases);
        for id in [
            "min_x_100",
            "max_x_1",
            "min_y_100",
            "clamp_x_1_100",
            "clamp_y_1_100",
        ] {
            assert!(clauses.iter().all(|c| c.id != id), "unexpected clamp {id}");
        }
        verify_sound_against_cases(&sig, &cases, &clauses).unwrap();
        assert_eq!(compute_pinning(&sig, &cases, &clauses).pinned, 2);

        // Two-sided clamp must also skip wider parameters even when both ends are hit.
        let wider_cases = vec![
            ok_case("f", vec![Value::UInt(5), Value::UInt(5)], Value::UInt(10)),
            ok_case("f", vec![Value::UInt(50), Value::UInt(50)], Value::UInt(50)),
            ok_case(
                "f",
                vec![Value::UInt(200), Value::UInt(300)],
                Value::UInt(100),
            ),
        ];
        let wider_clauses = infer_candidates(&sig, &wider_cases);
        assert!(
            wider_clauses
                .iter()
                .any(|c| c.id == "clamp_x_10_100" && c.text() == "result ≡ min (max x 10) 100")
        );
        assert!(wider_clauses.iter().all(|c| c.id != "clamp_y_10_100"));
        verify_sound_against_cases(&sig, &wider_cases, &wider_clauses).unwrap();
        assert_eq!(
            compute_pinning(&sig, &wider_cases, &wider_clauses).pinned,
            3
        );
    }

    #[test]
    fn no_falsified_template_is_emitted() {
        let sig: Sig = "(x: u8, y: u8) -> u8".parse().unwrap();
        // Only the observed constant bounds hold across all three cases.
        let cases = vec![
            ok_case("f", vec![Value::UInt(10), Value::UInt(20)], Value::UInt(15)),
            ok_case("f", vec![Value::UInt(20), Value::UInt(10)], Value::UInt(5)),
            ok_case("f", vec![Value::UInt(0), Value::UInt(0)], Value::UInt(99)),
        ];
        let clauses = infer_candidates(&sig, &cases);
        assert_eq!(
            clauses
                .iter()
                .map(|c| (c.id.as_str(), c.text()))
                .collect::<Vec<_>>(),
            vec![
                ("result_le_99", "result ≤ 99"),
                ("result_ge_5", "5 ≤ result")
            ]
        );
        verify_sound_against_cases(&sig, &cases, &clauses).unwrap();
        assert_eq!(compute_pinning(&sig, &cases, &clauses).pinned, 0);

        // Empty recording emits nothing.
        assert!(infer_candidates(&sig, &[]).is_empty());

        // Error-only recording emits nothing (no vacuous clauses).
        let err_only = vec![err_case("f", vec![Value::UInt(0), Value::UInt(0)], "fail")];
        assert!(infer_candidates(&sig, &err_only).is_empty());
    }

    #[test]
    fn opaque_and_vacuous_clauses_are_handled_honestly() {
        let sig: Sig = "(x: u8, y: u8) -> u8".parse().unwrap();
        let cases = max_cases_u8();

        let opaque: ContractSet = toml::from_str(
            "[[clauses]]\nid = 'hand'\nkind = 'ensures'\ntext = 'result ≡ specs.larger x y'\nstatus = 'accepted'\n",
        )
        .unwrap();
        assert!(is_clause_opaque(&sig, &opaque.clauses[0]));
        let pin = compute_pinning(&sig, &cases, &opaque.clauses);
        assert_eq!(pin.pinned, 0);
        assert_eq!(pin.total, cases.len());
        assert_eq!(pin.opaque_clauses, 1);

        // A disjunction of intervals parses, but the engine cannot evaluate it.
        let intervals = vec![Clause::candidate(
            "either",
            ClauseKind::Ensures,
            "x ≤ result ⊎ y ≤ result",
            0,
        )];
        assert!(!is_clause_opaque(&sig, &intervals[0]));
        let pin = compute_pinning(&sig, &cases, &intervals);
        assert_eq!(pin.opaque_clauses, 1);

        // Vacuous `requires { 0 ≡ 1 }` must never claim to pin ok inputs.
        let vacuous = vec![
            Clause::candidate("vac", ClauseKind::Requires, "0 ≡ 1", 0),
            Clause::candidate("exact", ClauseKind::Ensures, "result ≡ max x y", 12),
        ];
        let pin_vac = compute_pinning(&sig, &cases, &vacuous);
        assert_eq!(pin_vac.pinned, 0);
        assert_eq!(pin_vac.total, cases.len());

        // An impossible `requires` the engine cannot parse must not leave 100% pinning.
        let hidden = vec![
            Clause::candidate("never", ClauseKind::Requires, "x ≡ 0 × x ≡ 1", 0),
            Clause::candidate("same", ClauseKind::Ensures, "result ≡ x", 0),
        ];
        assert!(is_clause_opaque(&sig, &hidden[0]));
        let pin_hidden = compute_pinning(&sig, &cases, &hidden);
        assert!(!pin_hidden.known());
        assert_eq!(pin_hidden.opaque_requires, 1);
        assert_eq!(
            pin_hidden.summary(),
            format!(
                "unknown (at most {0}/{0}; 1 opaque clause, 1 of them requires)",
                cases.len()
            )
        );
        assert!(!pin_hidden.summary().contains('%'));
        assert!(pin.known());
    }

    #[test]
    fn infer_run_writes_contracts_preserves_accepted_proved_and_prints_honesty() {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();

        let manifest = Manifest {
            lang: SourceLang::Python,
            file: PathBuf::from("original/max.py"),
            func: "max".to_owned(),
            sig: "(x: u8, y: u8) -> u8".parse().unwrap(),
            port: Default::default(),
            worker: None,
            workers: Default::default(),
        };
        manifest.create(dir).unwrap();
        let cases = max_cases_u8();
        write_cases(&dir.join(CASES_FILE), &cases).unwrap();

        // Pre-seed contracts.toml with one proved clause, one hand-written opaque accepted
        // clause, one stale candidate, and frozen hashes.
        let mut proved = Clause::candidate("max_x_y", ClauseKind::Ensures, "result ≡ max x y", 10);
        proved.accept();
        proved
            .mark_proved(&ProvedBuild::real_worker("real-build-1", dir).unwrap())
            .unwrap();
        let opaque_accepted: ContractSet = toml::from_str(
            "[[clauses]]\nid = 'x_le_result'\nkind = 'ensures'\ntext = 'result ≡ specs.larger x y'\nstatus = 'accepted'\n",
        )
        .unwrap();
        let stale_candidate = Clause::candidate("stale", ClauseKind::Ensures, "result ≡ 0", 1);

        let mut initial = ContractSet {
            clauses: vec![
                proved.clone(),
                opaque_accepted.clauses[0].clone(),
                stale_candidate,
            ],
            ..ContractSet::default()
        };
        initial.clauses_sha256 = Some(initial.accepted_clauses_sha256());
        initial.specs_sha256 = Some("a".repeat(64));
        initial.save(&dir.join(CONTRACTS_FILE)).unwrap();

        // Run infer_project and check report + saved contracts.toml.
        let report = infer_project(dir).unwrap();
        let loaded = ContractSet::load(dir).unwrap();

        // Frozen hashes and accepted/proved clauses are untouched.
        assert_eq!(loaded.clauses_sha256, initial.clauses_sha256);
        assert_eq!(loaded.specs_sha256, initial.specs_sha256);
        assert_eq!(
            loaded.accepted_clauses_sha256(),
            initial.accepted_clauses_sha256()
        );
        assert_eq!(loaded.clauses[0], proved);
        assert_eq!(loaded.clauses[1], opaque_accepted.clauses[0]);

        // Stale candidate was dropped; `result ≡ max x y` was not duplicated; the three bound
        // clauses were added with colliding id `x_le_result` disambiguated to `x_le_result_2`.
        let new_candidates: Vec<(&str, &str)> = loaded.clauses[2..]
            .iter()
            .map(|c| (c.id.as_str(), c.text()))
            .collect();
        assert_eq!(
            new_candidates,
            vec![
                ("x_le_result_2", "x ≤ result"),
                ("y_le_result", "y ≤ result"),
                ("either_x_y", "result ≡ x ⊎ result ≡ y"),
            ]
        );
        assert!(
            loaded.clauses[2..]
                .iter()
                .all(|c| c.status() == ClauseStatus::Candidate && c.support == Some(cases.len()))
        );

        // Both text and JSON reports include the required honesty notices.
        let mut text_out = Vec::new();
        report.write(&mut text_out, false).unwrap();
        let text = String::from_utf8(text_out).unwrap();
        assert!(text.contains(NOT_PROVED));
        assert!(text.contains(SUGGEST_ONLY));
        assert!(text.contains("1 opaque clause"));

        let mut json_out = Vec::new();
        report.write(&mut json_out, true).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&json_out).unwrap();
        assert_eq!(
            json["honesty"],
            serde_json::json!([SUGGEST_ONLY, NOT_PROVED])
        );
        assert_eq!(json["pinning_accepted"]["opaque_clauses"], 1);
        assert_eq!(json["pinning_all"]["pinned"], cases.len());

        // CLI dispatch through `infer::run` succeeds with exit 0 and is idempotent.
        let before_bytes = fs::read(dir.join(CONTRACTS_FILE)).unwrap();
        let cli = Cli::try_parse_from([
            "rattle-anything",
            "-C",
            dir.to_str().unwrap(),
            "infer",
            "--json",
        ])
        .unwrap();
        assert_eq!(dispatch(&cli).unwrap(), EXIT_PASS);
        assert_eq!(fs::read(dir.join(CONTRACTS_FILE)).unwrap(), before_bytes);
    }

    #[test]
    fn symbolic_pinning_handles_contradictions_boundaries_and_booleans() {
        let sig_u64: Sig = "(x: u64) -> u64".parse().unwrap();
        let inputs = vec![vec![Value::UInt(0)], vec![Value::UInt(u64::MAX)]];

        // Contradictory clauses admit 0 results, not 1 => 0 pinned.
        let contra = vec![
            Clause::candidate("a", ClauseKind::Ensures, "result ≡ 0", 1),
            Clause::candidate("b", ClauseKind::Ensures, "result ≡ 1", 1),
        ];
        assert_eq!(compute_pinning_inputs(&sig_u64, &inputs, &contra).pinned, 0);

        // Strict upper/lower boundaries at 0 and u64::MAX.
        let lt_zero = vec![Clause::candidate(
            "lt0",
            ClauseKind::Ensures,
            "result < 0",
            1,
        )];
        assert_eq!(
            compute_pinning_inputs(&sig_u64, &inputs, &lt_zero).pinned,
            0
        );
        let gt_max = vec![Clause::candidate(
            "gtmax",
            ClauseKind::Ensures,
            "18446744073709551615 < result",
            1,
        )];
        assert_eq!(compute_pinning_inputs(&sig_u64, &inputs, &gt_max).pinned, 0);

        // Boolean inequality pins the remaining boolean value.
        let sig_bool: Sig = "(b: bool) -> bool".parse().unwrap();
        let bool_inputs = vec![vec![Value::Bool(false)], vec![Value::Bool(true)]];
        let ne_true = vec![Clause::candidate(
            "ne_t",
            ClauseKind::Ensures,
            "result ≢ true",
            2,
        )];
        assert_eq!(
            compute_pinning_inputs(&sig_bool, &bool_inputs, &ne_true).pinned,
            2
        );
    }

    #[test]
    fn infer_rejects_invalid_cases_and_missing_manifest() {
        let empty = tempfile::tempdir().unwrap();
        let cli = Cli::try_parse_from([
            "rattle-anything",
            "-C",
            empty.path().to_str().unwrap(),
            "infer",
        ])
        .unwrap();
        assert_eq!(dispatch(&cli).unwrap(), EXIT_USAGE);

        let manifest = Manifest {
            lang: SourceLang::Python,
            file: PathBuf::from("original/max.py"),
            func: "max".to_owned(),
            sig: "(x: u8, y: u8) -> u8".parse().unwrap(),
            port: Default::default(),
            worker: None,
            workers: Default::default(),
        };
        manifest.create(empty.path()).unwrap();
        // Missing cases.jsonl fails without creating contracts.toml.
        assert!(infer_project(empty.path()).is_err());
        assert!(!empty.path().join(CONTRACTS_FILE).exists());

        // Case with mismatched function name fails without creating contracts.toml.
        write_cases(
            &empty.path().join(CASES_FILE),
            &[ok_case(
                "wrong_fn",
                vec![Value::UInt(1), Value::UInt(2)],
                Value::UInt(2),
            )],
        )
        .unwrap();
        assert!(infer_project(empty.path()).is_err());
        assert!(!empty.path().join(CONTRACTS_FILE).exists());
    }
}
