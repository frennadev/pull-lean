# Findings

Pinned program: [blueshift-gg/solana-pull-program](https://github.com/blueshift-gg/solana-pull-program)
`448b96502a7a76e81ea71f01ddb4c1e4c6a7f99f` (30 Nov 2026). The program is not deployed.

## A backwards clock refreshes a spent window

`Mandate::spent` (`packages/pull-core/src/state.rs`) returns the recorded `consumed`
only when the computed window id is exactly the stored one. Any other id, higher or
lower, is treated as unused:

```rust
pub fn spent(&self, window: u64) -> u64 {
    if window == self.window() { self.consumed() } else { 0 }
}
```

`Pull` then records that fresh total (`program/src/pull.rs`). So a step from window
`w` into an earlier window `w' < w` forgets what `w` had used. Stepping forward to
`w` again finds a different stored id and forgets `w'` as well. Each visit can take
`out.max`.

The model runs this. A mandate with `period = 1`, `max = 10`, `not_before = 0`:

1. clock 5, pull 10 (window 5)
2. clock 4, pull 10 (window 4, stored id differs, allowance reads as 0)
3. clock 5, pull 10 (window 5 again)

`upstream_rewind_triples_the_allowance` is the proof that the merchant's balance is
30. `guarded_rewind_rejected` is the same run with the guard below: the second pull
is `ClockRegressed`. `guarded_forward` says a successful guarded pull never moves
the stored window backwards, so on a monotone clock the guard agrees with today's
code (`window_mono`).

Solana's bank timestamp has not been allowed to decrease since the timestamp-bounding
change in 2020, so this is not a mainnet exploit against the current runtime. It is
a property of the program: the limit is "at most `max` per window id" only if those
ids never decrease. LiteSVM and Mollusk will set the clock either way, and a one-second
period makes a one-second step the whole allowance. The guard removes the assumption.

`repro/fix-window-rewind.patch` adds the check in front of `spent`, and a
`ClockRegressed` variant at the end of `PullError` so the existing codes stay put.
`repro/window_rewind.rs` is the same scenario in the program's LiteSVM tests.

Both sbf binaries were built at `448b965` (`cargo build-sbf` on `program` and
`tests/caller`, platform-tools v1.57) and the test was copied to
`tests/tests/window_rewind.rs`. Unpatched, the third pull is accepted:

```
thread 'a_backwards_step_does_not_refresh_the_allowance' panicked at tests/tests/window_rewind.rs:48:5:
balance after the backwards pull: 30000000
test a_backwards_step_does_not_refresh_the_allowance ... FAILED
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.25s
```

30,000,000 is 30 USDC. With `repro/fix-window-rewind.patch` applied and the program
rebuilt, the same test is:

```
test a_backwards_step_does_not_refresh_the_allowance ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.25s
```

## Issue #3, before and after

At `0bf2bbd` a `Create` takes `mandates + 1` at the moment it lands and checks only
that the account is the PDA for that number. `Invalidate` burns a single number. A
`Create` signed for a later number therefore survives the invalidates that do not
reach it, and the mandate it creates sits strictly above `stale`, so it can be pulled.

`legacy_held_create_pulls` is that run: open, create index 1, invalidate (profile
`(2, 2)`), create aimed at 3, pull 10. The pull pays.

`8d3ee83` (PR #4, in `448b965`) puts the profile's `stale` in the `Create` data and
refuses the instruction when it has changed. `fixed_create_requires_current_stale`
is that check. `invalidate_raises` says one `Invalidate` sets `stale` to
`mandates + 1`, which is strictly above the previous `stale` whenever
`stale ≤ mandates` (true of every profile these handlers write).
`held_create_rejected_after_invalidate` composes them: the `Create` that still
carries the old `stale` is `Stale`. `fixed_held_create_rejected` is the same concrete
run as the legacy one.

## Looked at, not a defect

- A token account that leaves its owner and later comes back can be pulled again,
  once the original owner approves the engine. The mandate is the owner's, and the
  pull reads the owner at that moment. The README says a new owner does not revive
  the previous owner's mandates; it does not say the original owner's die.
- `out.from` may be the zero key. `Create` accepts it, `Pull` fails with
  `InvalidTarget`. The rent sits until the authority closes the mandate.
- `in`'s received amount is the balance change of `pay_to` around the payment
  transfer only, after the outgoing transfer. Tokens that just arrived in `pay_to`
  because it was also `to` are not counted toward `in.min`.
- The engine delegate and the source balance are enforced by the token program.
  The model checks them in `doTransfer` and does not treat a missing approval as a
  successful pull.
