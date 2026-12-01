# pull-lean

A Lean 4 model of Blueshift's [Pull](https://github.com/blueshift-gg/solana-pull-program)
program, the debit-mandate engine: `Open`, `Create`, `Pull`, `Close`, `Invalidate`.

The model is pinned to commit `448b96502a7a76e81ea71f01ddb4c1e4c6a7f99f`
(30 Nov 2026, "Merge pull request #5 from blueshift-gg/trim"). The pre-fix
`Create`, the one in issue #3, is commit `0bf2bbdf95aae945de587fc53af263aeff2374fd`.
The program is not deployed. This is a hand-written model of that source, not a
translation of the sBPF.

113 theorems, 0 `sorry`. The terms codec matches the program's own generator on
every vector it prints: `2000/2000`.

## Build and check

Lean `v4.36.0`, from `lean-toolchain`. No Mathlib.

```bash
lake build                              # typechecks every proof
lake exe pull-fixtures                  # 2000/2000 against fixtures/terms.jsonl
lake env lean scripts/Axioms.lean       # axioms of the headline theorems
./scripts/build.sh                      # all three
```

`fixtures/terms.jsonl` is the stdout of `tests/src/bin/vectors.rs` at the pin
(2,000 lines, seed `0x2545F4914F6CDD1D`). The license is `fixtures/LICENSE`.
For each line the model's `decode` agrees with the recorded `valid` flag, and
when the line is valid `encode (decode bytes) = bytes`.

## What is modeled

| Piece | Where | Source at the pin |
|---|---|---|
| Little-endian bytes, `i64` bitcast, pubkeys | `PullModel/Basic.lean` | the codec's integer layout |
| `Terms`, `valid`, `encode`/`decode`, `window` | `PullModel/Terms.lean` | `packages/pull-core/src/terms.rs` |
| Codec round trip | `PullModel/TermsProof.lean` | `Terms::write` / `Terms::decode` |
| Profiles, mandates, token accounts, fees | `PullModel/World.lean` | `state.rs`, SPL `TransferChecked` |
| The five handlers, plus legacy `Create` and the guarded `Pull` | `PullModel/Ix.lean` | `program/src/*.rs` |
| Concrete runs, including issue #3 and the window rewind | `PullModel/Examples.lean` | |
| Window totals over a run | `PullModel/Limit.lean` | `Mandate::spent`, `Pull` |

`Version.legacy` is `Create` at `0bf2bbd`: no stale word, the next index is whatever
`mandates + 1` is when the instruction lands. `Version.fixed` is `448b965`: the
instruction carries the `stale` it was signed under and is refused with `Stale`
when the profile's has changed.

`Semantics.upstream` is `Mandate::spent` as written: a different window id starts
the allowance over. `Semantics.guarded` is the check in
[`repro/fix-window-rewind.patch`](repro/fix-window-rewind.patch).

An instruction that returns an error does not return a new world. That is the
model of Solana rolling the instruction back.

## Theorems

`scripts/Axioms.lean` prints the axioms for the headline theorems. Each one
depends only on `propext`, `Classical.choice` and `Quot.sound`. The rest of the
113 are lemmas those proofs use (byte round trips, the `u64` check, the window bounds).

| Theorem | What it says |
|---|---|
| `decode_encode` | For a canonical term that passes `valid` and fits in the integer widths, `decode (encode t) = ok t`. Absent fields are zeroes, and a present zero key, a zero expiry, a zero period or a zero per-pull cap is not a value `decode` returns. |
| `encode_decode` | The other way: if every byte is below 256 and `decode b = ok t`, then `encode t = b`. `decode` returns `ok` only for a term that passes `valid`. |
| `window_mono`, `window_fits_u64` | For `now` at or after `not_before`, the window id is monotone in `now` and below `2^64`. The difference fits in `i64` inside `0 ..= MAX_TIME`. |
| `valid_max_pos`, `valid_cap`, `valid_notBefore`, `valid_notAfter`, `valid_in`, `valid_bound` | A term the decoder accepts has a positive limit, a per-pull cap at most that limit, timestamps inside the allowed range with the expiry strictly after the start, a non-zero `in` account when `in` is present, and at least one of spender, destination, `in`. |
| `open_fresh` | `Open` of an empty profile writes `(mandates, stale) = (0, 0)` and requires both signatures. |
| `fixed_create_requires_current_stale` | On the fixed program, `Create` is `Stale` when the word it carries is not the profile's `stale`. |
| `legacy_create_ignores_stale_mismatch` | On the pre-fix program the same mismatch still creates the mandate, at `mandates + 1`. |
| `invalidate_raises` | `Invalidate` sets both counters to `mandates + 1`. While `stale ≤ mandates`, that value is strictly larger. |
| `held_create_rejected_after_invalidate` | After that `Invalidate`, a fixed `Create` still carrying the old `stale` is `Stale`, whatever index it asks for. |
| `legacy_held_create_pulls` | The issue #3 run at `0bf2bbd`: create 1, invalidate, create aimed at 3, pull 10. The pull pays. |
| `fixed_held_create_rejected` | The same run at `448b965` stops at `Stale`. |
| `close_deletes` | The authority's `Close` removes the mandate. |
| `spent_respects_max`, `checkedAdd_spec` | The amount recorded for a pull is `already + amount`, it does not wrap past `2^64`, and it is at most `max`. |
| `upstream_rewind_triples_the_allowance` | Period 1, max 10, clocks 5 then 4 then 5. Three pulls of 10 all succeed. |
| `guarded_rewind_rejected`, `guarded_forward` | With the patch, the step backward is refused, and a guarded pull never stores an earlier window than it read. |
| `fee_le_amount` | A transfer fee of at most 100% basis points comes out of the amount, so the debit is the amount the limit counts. |
| `gRun_bound` | From a world where every live mandate's log totals at most `max` in every window, and the stored window is the highest with a non-zero total, any successful run of guarded pulls and clock moves, in either direction, ends in a world with the same property. |
| `bookPull_upstream`, `uRun_bound` | The same bound for one upstream pull, and for a whole run, when the clock does not move backwards. A tick earlier than the clock is refused. The stored window is `0`, or it equals `window t` for some `not_before ≤ t ≤ clock`. |

## What a passing vector check does and does not say

It says the model's decoder and the Rust decoder in `pull-core` at the pin judge
the same 2,000 encodings, and that the valid ones re-encode byte for byte. Those
encodings are what `vectors.rs` writes: random field values, lengths 132 and 172
only. It does not run `Pull`. The handlers are checked by the theorems, not by
those lines.

`decode (encode t) = ok t` is `decode_encode`, for every canonical, in-range, valid
term. `encode (decode b) = b` is `encode_decode`, for every byte string `decode`
accepts. The 2,000 lines check the same pair of functions against `pull-core`.

## Trust assumptions

- The model is written against the Rust, not extracted from it. A handler that
  disagrees with the source is a bug in this repository.
- Profile and mandate addresses are `profilePda` and `mandatePda` in
  `World.lean`. The handlers test equality with those functions. They are not
  `find_program_address`. `mandatePda_index` says the index component of the
  model's function is injective. A collision in Solana's real derivation is
  outside the proofs.
- `doTransfer` is SPL `TransferChecked` with the Token-2022 fee taken out of the
  transferred amount, and with the engine required to be the delegate on the way
  out. Basis points above 10,000 are refused. Transfer hooks are not modeled;
  the program passes them no accounts, so a hook mint fails closed.
- The signature is a boolean the caller supplies. The theorems that mention a
  signed `stale` assume the instruction bytes are covered by that signature, so
  a relayer cannot rewrite the word.
- Events, logs, compute units, the rent sysvar's minimum, and the engine bump
  `255` are not modeled. `engine` in the model is the delegate key the transfer
  checks against, not the base58 constant.
- Upstream `Pull` enforces "at most `max` in the window id it just computed".
  It does not, by itself, stop the same id being spent again after a lower id
  has been visited. `gRun_bound` is that bound for the guarded program, with the
  clock free to move either way. `uRun_bound` is the same bound for the program
  as written, when the clock does not move backwards. See FINDINGS.md.

## What is not proved

- Byte-for-byte account layouts of a whole LiteSVM journey. The codec offsets
  are the ones in the encoder (spender at the start of the terms, which sit at
  byte 89 of the mandate). The vector file is terms only.
- The system program's rent exemption arithmetic, beyond "the payer signed" and
  "close moves the mandate's lamports to the recorded payer, or overflows".
- That the sBPF in `target/deploy/pull_program.so` implements this Lean.

## The finding

[`FINDINGS.md`](FINDINGS.md). Short version: `spent` grants a new allowance
whenever the window id changes, including a decrease, and coming back grants the
later window a second time. The patch is `repro/fix-window-rewind.patch`. The
Lean statements are `upstream_rewind_triples_the_allowance` and
`guarded_rewind_rejected`. Issue #3 is reproduced on both sides of PR #4.
