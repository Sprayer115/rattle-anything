# Contract inference

`infer` reads `cases.jsonl`, tries a fixed list of clause templates, and writes the ones that no recorded case contradicts to `contracts.toml` as candidates. A candidate is a suggestion: you choose with `accept`, and only a real `prove` proves it.

```text
$ rattle-anything infer        # (x: u8, y: u8) -> u8, return max(x, y)
Recorded cases: 256 (256 ok, 0 error)
Contracts: ./contracts.toml
  max_x_y  [candidate]  ensures { result ≡ max x y }  (support: 256)
  x_le_result  [candidate]  ensures { x ≤ result }  (support: 256)
  y_le_result  [candidate]  ensures { y ≤ result }  (support: 256)
  either_x_y  [candidate]  ensures { result ≡ x ⊎ result ≡ y }  (support: 256)
Pinning (accepted): 0/256 (0.0%)
Pinning (all clauses): 256/256 (100.0%)
recorded cases only suggest contracts
not proved: equivalence with the original
```

`accept max_x_y` takes the id at the start of a line. Running `infer` again replaces the candidates and keeps what you accepted.

## Templates

An `ensures` template must hold for every recorded `ok` case. Error cases are used only for `requires`.

| Template | Example clause | Id | When it is proposed |
| --- | --- | --- | --- |
| Forbidden argument (experimental) | `requires { y ≢ 0 }` | `req_y_ne_0` | Every error case has the same value for this parameter, and no `ok` case has it |
| Constant | `ensures { result ≡ 7 }` | `const_7` | Every result is the same |
| Projection | `ensures { result ≡ x }` | `eq_x` | The result always equals one parameter |
| Maximum, minimum | `ensures { result ≡ max x y }`, `ensures { result ≡ min x (min y z) }` | `max_x_y`, `min_x_y_z` | For each pair of integer parameters, and for all three |
| Bound by a parameter | `ensures { x ≤ result }`, `ensures { result ≤ x }` | `x_le_result`, `result_le_x` | The parameter is never above, or never below, the result |
| Constant bound | `ensures { result ≤ 10 }`, `ensures { 1 ≤ result }` | `result_le_10`, `result_ge_1` | The results vary, and their largest or smallest value is not already the limit of the type |
| Clamp | `ensures { result ≡ min x 100 }`, `ensures { result ≡ max x 5 }`, `ensures { result ≡ min (max x 5) 100 }` | `min_x_100`, `max_x_5`, `clamp_x_5_100` | The parameter has the type of the result, and capping it at the largest result, raising it to the smallest, or clamping it to both (when both ends are hit) gives every result |
| One of the parameters | `ensures { result ≡ x ⊎ result ≡ y }` | `either_x_y`, `either_x_y_z` | The result always equals one of them. Three parameters are tried only when no pair fits |

Maxima, bounds and clamps are for unsigned integers. A function that returns `bool` can get a `requires`, a constant, a projection or "one of the parameters". If two clauses would get the same id, the second ends in `_2`.

A constant bound comes from the recording. If the recording is a sample, the bound may be only the largest value that was sampled, and false for the function. `record --exhaustive` rules that out where the domain is small enough.

## Support

`support` is the number of recorded cases the clause was checked against. For an `ensures` that is every `ok` case. For a `requires` it is every case, since it must admit the `ok` ones and reject the errors:

```text
Recorded cases: 256 (250 ok, 6 error)
  req_y_ne_0  [candidate]  requires { y ≢ 0 }  (support: 256)
  result_le_x  [candidate]  ensures { result ≤ x }  (support: 250)
```

A high number says the recording is large. It does not say the clause is strong or true.

## Pinning

Pinning says how strong the clauses are. An input is pinned when the clauses leave exactly one possible result for it.

- `Pinning (accepted)` counts only the accepted and proved clauses.
- `Pinning (all clauses)` adds the candidates: the most you can get from this list.

For `max` above, all 256 inputs are pinned, by `max_x_y` alone. For `x // y` the two clauses pin 7 of 250 inputs: `result ≤ x` leaves one choice only when `x` is 0. A port that always returns 0 satisfies that contract too, so the replay against the original still matters.

The engine reads comparisons (`≡`, `≢`, `≤`, `<`) between `result`, parameters, literals, `max` and `min`, joined by `⊎`. It cannot evaluate anything else, and counts such a clause as **opaque**. An opaque `ensures` is left out, so the real pinning may be higher. An opaque `requires` may reject any input, so the count is only an upper limit and is printed as:

```text
unknown (at most P/T; 1 opaque clause, 1 of them requires)
```

Every template above can be read, so `infer` itself never proposes an opaque `requires`.

## When inference finds nothing

Many functions fit no template. `abs(x - y)` with `(x: u32, y: u32) -> u32` is one:

```text
Recorded cases: 256 (256 ok, 0 error)
Contracts: ./contracts.toml
  (no candidate clauses)
Pinning (accepted): 0/256 (0.0%)
Pinning (all clauses): 0/256 (0.0%)
```

`compare` and the gate's held-out inputs still check the behavior of the port. The gate as a whole fails, because it needs an accepted clause:

```text
$ rattle-anything --worker fake gate --simulated
recording pass  lock matches cases, original, signature, driver and seed
held-out  pass  256/256 recorded and 10000/10000 held-out inputs match the original (…)
tables    pass  no recorded answers spelled out in 1 port source(s)
sources   pass  9 generated file(s) equal scaffold output; 1 port file(s) are yours
contracts fail  contracts are not frozen; run `rattle-anything accept`
verdict   skip  --simulated checks behavior only; no verdict
behavior: pass
verification: simulated
```

There is no command to add a clause of your own.

## contracts.toml

`infer`, `accept` and `prove` write this file. Don't edit it to make a check pass: the gate compares it with the port and with the hashes it holds.

```toml
clauses_sha256 = "0c700ac7114b0731ea63313960b4bea7e93659da188b2a250f47dceeb86c91d3"
specs_sha256 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

[[clauses]]
id = "req_y_ne_0"
kind = "requires"
text = "y ≢ 0"
support = 256
status = "accepted"
```

| Key | Meaning |
| --- | --- |
| `clauses_sha256` | Hash of the kind and text of the accepted clauses, in order. Written by `accept` |
| `specs_sha256` | Hash of `rattle/port/specs/`. Written by `accept` |
| `clauses.id` | The name `accept` takes. Unique in the file |
| `clauses.kind` | `requires` or `ensures` |
| `clauses.text` | The predicate, as it stands between the braces in the port |
| `clauses.support` | See [Support](#support) |
| `clauses.status` | `candidate`, `accepted` or `proved` |
| `clauses.proof` | Only on a proved clause: `digest` (hash of the clause), `build` (the build that proved it), `workspace` (hash of `rattle/port/`) and `compiler` (hash of the worker's `build/rattle`) |

Unknown keys are rejected, and so are two clauses with the same id.

| Status | Set by | Meaning |
| --- | --- | --- |
| `candidate` | `infer` | No recorded case contradicts it |
| `accepted` | `accept` | You chose it, and it is installed in the port |
| `proved` | a full proved build on a real worker | Rattle proved it for the port as it was then |

A `proved` clause goes back to `accepted` when `rattle/port/` changes, when you accept another clause, or when a later proved build fails. The label is a note about an earlier build. The gate's verdict never relies on it: see [honesty.md](honesty.md).
