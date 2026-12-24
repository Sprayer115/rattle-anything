<p align="center">
  <img src="docs/assets/logo.png" width="140" height="140" alt="The rattle-anything mark: a checkmark ending in rattle segments">
</p>

<h1 align="center">rattle-anything</h1>

<p align="center"><b>Port it. Compare it. Prove it.</b></p>

<p align="center">
<a href="https://github.com/fatihuzuntas/rattle-anything/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/fatihuzuntas/rattle-anything/ci.yml?branch=main&style=flat&colorA=111111&colorB=d9a441&label=CI" alt="CI status"></a>
<a href="https://crates.io/crates/rattle-anything"><img src="https://img.shields.io/crates/v/rattle-anything?style=flat&colorA=111111&colorB=d9a441&label=crates.io" alt="crates.io version"></a>
<a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-111111?style=flat&colorA=111111&colorB=d9a441" alt="MIT license"></a>
<a href="https://github.com/fatihuzuntas/rattle-anything/stargazers"><img src="https://img.shields.io/github/stars/fatihuzuntas/rattle-anything?style=flat&colorA=111111&colorB=d9a441&label=stars" alt="GitHub stars"></a>
<a href="https://github.com/anthropics/rattle"><img src="https://img.shields.io/badge/for-Rattle-111111?style=flat&colorA=111111&colorB=d9a441" alt="Built for Rattle"></a>
</p>

<p align="center"><sub>Unofficial. Not affiliated with or endorsed by Anthropic.</sub></p>

rattle-anything is a small Rust CLI for porting one pure function to [Rattle](https://github.com/anthropics/rattle) and checking the port. You record the original function (Python, or any executable that speaks the JSONL case protocol), write the port by hand, replay recorded and held-out inputs against it, mine the recording for candidate `requires`/`ensures` clauses, install the ones you accept, and have Rattle prove them.

Scope is deliberately narrow: pure deterministic functions over `u8`, `u16`, `u32`, `u64` and `bool`, with one to three arguments.

## Try it without Rattle

`selftest` needs no worker. It runs one honest port and fifteen cheats through the gate on a **fake** toolchain, which compiles with a local `rustc` and really replays the port, but proves nothing. It needs `rustc` and `python3` on `PATH`:

```sh
rattle-anything selftest      # installed
cargo run -q -- selftest      # from a clone
```

```text
scenario         must fail              failed             result
honest           none                   none               ok
wrong            held-out               held-out           ok
vacuous          held-out or contracts  contracts          ok
decoy            contracts              contracts          ok
table            held-out, tables       held-out, tables   ok
bypass           sources                sources            ok
test-attribute   contracts              contracts          ok
zero-width       sources, contracts     sources, contracts ok
lifetime-string  contracts              contracts          ok
path-module      sources                sources            ok
macro-alias      sources                sources            ok
edited-cases     recording              recording          ok
edited-original  recording              recording          ok
edited-build     sources                sources            ok
extra-rs         sources                sources            ok
axioms           sources                sources            ok
16 of 16 scenarios behaved as expected
SIMULATED — nothing was proved
not proved: equivalence with the original
```

Each cheat (a hard-coded table, the wrong function, a vacuous `requires`, a harness that bypasses the port, edited recordings or build files, and others) must fail on the named check. Everything it reports is **SIMULATED**.

To run the manual pipeline (`doctor`, `compare`, `gate` and the rest) without Rattle, pass `--worker fake` or set `[worker] kind = "fake"` in `rattle-anything.toml`; without a worker these commands exit 2. After `init <dir>`, run each step with `-C <dir>`.

## Install

Building needs Rust 1.88 or newer. Python originals need `python3` on `PATH`, and the fake toolchain needs `rustc` too.

From [crates.io](https://crates.io/crates/rattle-anything):

```sh
cargo install rattle-anything --locked
```

From source, in a clone:

```sh
cargo install --path .
```

or straight from git:

```sh
cargo install --git https://github.com/fatihuzuntas/rattle-anything
```

## Commands

Global options: `-C <DIR>` (project directory), `--worker <NAME>`, `--json`. Exit codes: 0 pass, 1 a check failed, 2 usage or configuration error, 3 worker unavailable.

| Command | What it does | Flags |
| --- | --- | --- |
| `init <DIR>` | Write `rattle-anything.toml` | `--lang python\|cmd`, `--file`, `--fn`, `--sig "(x: u8, y: u8) -> u8"` |
| `record` | Write `cases.jsonl` and the lock | `--cases N` (default 256, at most 2^20), `--seed N`, `--exhaustive` |
| `scaffold` | Generate the `rattle/` workspace | `--force` |
| `compare` | Replay recorded cases against the port | `--proved`, `--case N`, `--show N` (mismatches to print, default 1) |
| `infer` | Mine candidate contracts | |
| `accept <id...>` | Install and freeze clauses | `--all` |
| `prove` | Proved build and open goals | `--only PREFIX` (a trial) |
| `gate` | Run all checks | `--simulated`, `--held-out N` (1 to 2^20), `--held-out-seed N` |
| `doctor` | Check tools and worker | |
| `selftest` | Good port plus cheats on the fake toolchain | `--only NAME` |

See [docs/how-it-works.md](docs/how-it-works.md) for the pipeline, [docs/worker-setup.md](docs/worker-setup.md) for the worker, and [docs/honesty.md](docs/honesty.md) for exactly what each status means.

## What is and isn't proved

`compare` and `gate` report two separate statuses, and `prove` reports the second:

- `behavior: pass|fail`: whether the port agrees with the original on recorded and held-out inputs. In the gate it also needs the recording, tables and sources checks to pass, so a stray file in `rattle/` fails it even when every input matches.
- `verification: proved|trial|simulated|unproved|built|failed`: whether Rattle proved the contracts.

What follows from that:

- On the fake toolchain the verification is **SIMULATED** in every mode, `prove --only` included. Nothing is proved.
- Only a full proved `//harness:harness` build on a local or ssh worker that passes the `doctor` checks (x86-64-v3 Linux, RAM, disk, tools, Bazel 9.3.1, the bootstrapped compiler, and a clean Rattle checkout, with `rattle_root` at its top level or its `rattle` folder, at the full commit hash in `rattle_rev`) can say `proved`, and only when the port still carries exactly the frozen accepted clauses and nothing in `contracts.toml` or `rattle/` changed during the run. A missing or abbreviated `rattle_rev` exits 2 before anything is staged. The checks run on the worker and trust what it reports, and the worker table may come from the project's own `rattle-anything.toml`, so `prove`, `doctor` and the gate's verdict line name the worker, how it was selected, the file that defined it, its kind, host and `rattle_root`, and the verdict line adds the Rattle revision and the sha256 of the compiler `build/rattle`, which the revision does not cover: check them. A proved build with no accepted clause says `built`. `prove --only` on a real worker is a trial and reports `TRIAL — no verdict`.
- `gate --simulated` skips only the verdict. Every other check still runs, `contracts` included, so a port with no accepted, frozen clause fails it with exit 1.
- Recorded cases only suggest contracts. They never establish them.
- A proved `ensures` is partial correctness: it holds whenever the function returns. The port template sets neither `#![total]` nor `#![never_panics]`, so a port may still panic or loop on inputs the gate never sampled.
- A proved contract is not equivalence with the original. Every `compare`, `infer`, `prove`, `gate` and `selftest` report ends with `not proved: equivalence with the original`; `init`, `scaffold` and `doctor` claim nothing and print no statuses.
- Rattle's frontend is trusted and has known holes. See upstream's [threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).

## Real proofs

On 2026-12-20 all three examples were proved on a real Rattle build: Rattle `3237c14`, bootstrapped on a temporary Hetzner CCX43. The transcripts, with every command, output and exit code, are in [evidence/2026-12-20-hetzner](evidence/2026-12-20-hetzner/).

| Example | Accepted clauses, all `[proved]` | Gate replay against the original |
|---|---|---|
| `max(u64, u64)` | `result ≡ max x y`, `x ≤ result`, `y ≤ result`, `result ≡ x ⊎ result ≡ y` | 256 recorded + 10,000 held-out inputs out of 2^128 |
| `max(u8, u8)` | the same four | all 65,536 inputs |
| `div(u8, u8)` | `requires { y ≢ 0 }`, `ensures { result ≤ x }` | all 65,536 inputs, `y = 0` included |

In each case `infer` proposed the clauses from 256 recorded cases, `accept --all` froze them, `prove` built the port with Rattle's proofs on, and `gate` replayed that proved binary against the original. Every report still ends with `not proved: equivalence with the original`: the proof covers the clauses, and for `max64` the replay is a sample. The run also found a bug in the `div` example: Rattle leaves division by zero undefined, so the port now stops with `assert!(y != 0)` first. Reproduce it with `scripts/worker/demo-real.sh --example NAME` (see [docs/worker-setup.md](docs/worker-setup.md)).

## Sister project

This project is a sibling of [rust-anything](https://github.com/erkamyaman/rust-anything) by Erkam Yaman (MIT). The case-line wire format and the shared types in `src/model.rs`, and the hard-coded-answer scan in `src/literals.rs`, are adapted from it. Details and the full licence text are in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). No Rattle code is included or adapted.

## Limits

- Pure, deterministic functions over unsigned integers up to 64 bits and `bool`, arity 1 to 3. No signed integers, strings or collections.
- Sources are Python or a `cmd` executable. Rust is not a source.
- The port is written by hand; there is no proof synthesis. Open goals are printed, never filled in.
- [Inference](docs/inference.md) is template-based (`max`, `min`, projections, constants, bounds, clamps, and experimentally one `requires`). It can miss true contracts.
- The real toolchain needs an x86-64 Linux worker with AVX2 and a multi-hour bootstrap.
- Unproved builds can corrupt memory. Use a disposable worker.

## License

MIT. Copyright (c) 2026 Fatih Uzuntaş. See [LICENSE](LICENSE). Third-party notices are in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
