# How it works

## Pipeline

```text
init -> record -> scaffold -> compare -> infer -> accept -> prove -> gate
```

1. **init** writes `rattle-anything.toml`: language (`python` or `cmd`), source file, function name, signature. Generated clauses name parameters as they are, so a parameter cannot be a Rust or Rattle keyword (`ghost` included), `max`, `min`, a word AnTT reserves (`data`, `record`, `module`, `package`, `open`, `elim`, `axiom`, `abbrev`, `unfold`, `unfolding`, `unfoldable`, `ruleset`, `mutual`, `infix`, `infixl`, `infixr`, `Type`, `coe`, `fcoe`, `tcoe`, `com`, `hcom`), `deriving`, `tt`, `specs`, `types` or `contracts`.
2. **record** runs the original and writes `cases.jsonl` (one line per case: `{"fn","args","ok"}` or `{"fn","args","error"}`) plus a lock holding the sha256 of the cases, original, signature, driver and seed. A crash, timeout or nondeterministic original aborts `record`. Change the original or signature and the lock is stale.
3. **scaffold** generates the `rattle/` workspace (below). It never overwrites without `--force`.
4. You write the port in `rattle/port/src/lib.rt`, with no clauses at first.
5. **compare** replays recorded cases against the port.
6. **infer** mines the recording for candidate clauses and writes `contracts.toml`. [Contract inference](inference.md) lists the templates and the file format.
7. **accept** installs chosen candidates into the port, freezes them, and regenerates the guard. It is atomic: a failure leaves files untouched.
8. **prove** runs the proved build on the worker and prints open goals. It never synthesises proofs. `--only PREFIX` is a trial; Rattle names a function in a submodule `module-function`, so `--only util-max` selects `util::max`.
9. **gate** runs every check.

## Workspace

`rattle/` holds `MODULE.bazel`, `.bazelrc`, `.bazelversion` and three crates. Bazel reads toolchain registrations and `.bazelrc` options only from the root module, so `MODULE.bazel` registers the nightly Rust toolchain that Rattle's own `MODULE.bazel` pins for AnTT, and `.bazelrc` repeats the options of Rattle's (`channel=nightly`, `--incompatible_strict_action_env`, no network in the sandbox, `--keep_going`, so a failing build still reports every open goal). Both repeat Rattle at the revision the scripts in `scripts/worker/` pin; Rattle itself checks such an outside root only with `bazel build --nobuild`.

- `port/` is yours: `src/**/*.rt`, `specs/**/*.antt`, `proofs/**/*.antt`.
- `guard/` is generated: a wrapper per function that tests the accepted `requires` and returns `None` when it does not hold.
- `harness/` is generated: a `harness` binary (and `harness.fast`, which is not proved). It calls only `guard`, never a function with a `requires` directly.

Every `BUILD.bazel` is generated, so the rule attributes a port may need go in a `[port]` table of `rattle-anything.toml`, and `scaffold --force` renders them:

```toml
[port]
const_eval = true                 # thread_local!, or a constant or static that calls the library
axioms = ["Prim.Axiom.lem"]       # classical axioms: Prim.Axiom.lem and Prim.Axiom.ac only
```

`const_eval` goes on the port. `axioms` goes on the port, the guard and both harness binaries, since every crate that depends on the port has to list them; the gate's verdict line then ends with `assuming the axioms ...`. Both change `port/BUILD.bazel`, so they are part of the port fingerprint that a `proved` status is bound to. Rattle's `logic` (custom AnTT libraries) and `unproved` (modules a theorem leaves out) attributes are not offered: the first needs targets outside the generated workspace, and the second would let a verdict leave part of the port unproved.

## Outcome matrix

The original gives `ok` or `error`. The port gives `ok`, `skip` (guard refused), `abort` (a panic: SIGILL; exit 101 on the fake), `overflow` (Rattle's runtime overflow, out of stack, a type too deep or too large, or out of table space: SIGTRAP; Rust's stack-overflow abort on the fake), `crash` (SIGBUS, SIGFPE or SIGSEGV) or `timeout`. A harness that ends any other way, such as SIGKILL, is a replay error, not an answer.

Plain Rattle does not check arithmetic or indices at run time: an overflow, a division by zero or a bad index is a proof obligation, so a proved build refuses a port that could hit one, and an unproved build, such as `harness.fast`, guarantees nothing about it. It may wrap or crash. Only `#![dialect(Rust)]` modules panic instead. The fake follows suit: it compiles the port without overflow checks, so arithmetic wraps, unless some port module declares `#![dialect(Rust)]`; rustc has one setting per crate, so then all of the port's arithmetic panics on overflow. Division by zero panics on the fake either way.

- An `ok` matches an equal `ok`.
- An `error` matches `skip` or `abort`.
- Everything else fails, `crash` included. A `requires` that skips an input where the original returned `ok` therefore fails.

Both kinds of case are counted. A lost worker connection exits 3.

## Gate checks

| Check | What it verifies |
| --- | --- |
| `recording` | The lock still matches cases, original, signature, driver and seed, and the original still gives the recorded answer for every recorded input. |
| `held-out` | Inputs never recorded: all of them if the domain is at most 2^20, otherwise seeded, boundary and neighbour values. Without `--held-out-seed` the seed is drawn at random and printed, so a run can be repeated but not predicted. |
| `tables` | No recorded answers spelled out in the port in the shapes it recognises: at least 3 argument-result pairs, 8 consecutive results, or more than 128 literal match arms and `==` comparisons on literals at any depth. Redundant parentheses, as in `0 => (9)` or `x == (42)`, do not hide a literal, and a guarded arm `_ if x == 1 =>` counts its comparison once. A table that avoids these shapes is caught only by the held-out inputs. Pairs already in the original are excused, but the 128 cap applies even when the original spells the same table. A correct truth table over the whole domain, such as `match (a, b)` over four `bool` pairs, a large honest decision tree, or a constant answer written out eight times in recording order, is flagged too. |
| `sources` | Everything except your `port/` globs is byte-equal to regenerated output; no stray files (Finder's `.DS_Store` is ignored). Every port source must be valid UTF-8 and lex as rustc lexes it (an unterminated literal, an unknown escape or a reserved prefix such as `x"…"` fails), with no non-ASCII character outside comments, string and character literals, and the bodies of `requires` and `ensures` clauses: rustc reads some, such as U+200E, as whitespace. The port does not name the recording, even through escapes such as `\u{2e}`, and does not declare `#![dialect(Rust)]` in `port/src/lib.rt` (on a crate root it leaves every function without an IO clause unconfined, so the confined guard could not call the port; put it in a submodule's file instead, for helpers the plain root calls), does not use `unsafe`, `extern`, `std` or `macro_rules` (as any identifier, so a variable named `std` fails too), a `#[path]` attribute, a call to `include!`, `include_bytes!`, `include_str!`, `env!` or `option_env!` (comments and whitespace before the `!` do not matter), a `use` item naming one of those macros, or `process`, `fs` or `env` as a path segment. |
| `contracts` | Accepted clauses are verbatim on the one `pub fn NAME` at the top level of `port/src/lib.rt`, and the stored hashes match. That function may carry only `#[total]`, `#[inline]`, `#[cold]`, `#[must_use]`, `#[track_caller]`, `#[doc]` and lint attributes (`allow`, `expect`, `warn`, `deny`, `forbid`); `#[test]`, `#[bench]` and any other attribute fail. Across every port source, read with the same lexer as `sources` and failing on the same unlexable source or stray non-ASCII character: exactly one `fn NAME` exists, even inside a module; no `const`, `static`, `type`, `mod`, `struct`, `enum`, `union` or `trait` is named `NAME`; nothing is renamed to `NAME` with `as`; no `use` item names `NAME` or imports with `*`; no attribute, `use` item or macro call names `cfg`, `cfg_attr` or another `cfg…` macro (a variable named `cfg` is fine); there is no macro definition and no macro call that names `NAME`. The check lists every accepted clause and their pinning. Clauses the port adds on its own, such as a vacuous `requires`, fail here; `compare` installs only accepted clauses in the guard, so it does not see them. |
| `verdict` | A real `proved` build exists on a worker that passed the `doctor` checks, recording and sources passed, and that binary is the one replayed. The line names the worker, where it was configured, and the Rattle revision. |

`gate --simulated` checks behavior only, skips the verdict, prints `SIMULATED — nothing was proved`, and records no status. Plain `gate` needs a real `proved` verdict.
