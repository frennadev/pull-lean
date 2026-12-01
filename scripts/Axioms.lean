-- Prints the axioms each headline theorem depends on.
-- propext, Classical.choice and Quot.sound are Lean's three standard axioms.
-- Run: lake env lean scripts/Axioms.lean
import PullModel

open Pull

#print axioms decode_encode
#print axioms encode_decode
#print axioms window_mono
#print axioms window_fits_u64
#print axioms valid_max_pos
#print axioms valid_cap
#print axioms valid_notBefore
#print axioms valid_notAfter
#print axioms open_fresh
#print axioms fixed_create_requires_current_stale
#print axioms legacy_create_ignores_stale_mismatch
#print axioms invalidate_raises
#print axioms held_create_rejected_after_invalidate
#print axioms close_deletes
#print axioms spent_respects_max
#print axioms checkedAdd_spec
#print axioms guarded_forward
#print axioms fee_le_amount
#print axioms legacy_held_create_pulls
#print axioms fixed_held_create_rejected
#print axioms upstream_rewind_triples_the_allowance
#print axioms guarded_rewind_rejected
#print axioms bookPull_guarded
#print axioms bookPull_upstream
#print axioms gRun_bound
#print axioms uRun_bound
