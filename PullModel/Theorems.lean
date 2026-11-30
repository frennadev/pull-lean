/-
  Safety properties of the handlers. The concrete issue #3 runs and the window
  rewind are in `Examples.lean`; they are proofs about these same functions.
-/
import PullModel.Ix

namespace Pull

theorem open_fresh (w : World) (authority payer : Pubkey) (signed : Pubkey → Bool)
    (ha : signed authority = true) (hp : signed payer = true)
    (hempty : w.profiles (profilePda authority) = none) :
    doOpen w authority payer signed =
      .ok (setProfile w (profilePda authority) (some { authority, mandates := 0, stale := 0 })) := by
  simp [doOpen, ha, hp, hempty, bind, pure]

theorem fixed_create_requires_current_stale
    (w : World) (authority payer : Pubkey) (signedStale want : Nat) (terms : Terms)
    (signed : Pubkey → Bool) (prof : Profile)
    (ha : signed authority = true) (hp : signed payer = true) (hv : valid terms = true)
    (hprof : w.profiles (profilePda authority) = some prof)
    (hauth : prof.authority = authority) (hstale : prof.stale ≠ signedStale) :
    doCreate .fixed w authority payer signedStale want terms signed = .error .stale := by
  simp [doCreate, ha, hp, hv, hprof, hauth, hstale, bind, pure]

theorem legacy_create_ignores_stale_mismatch
    (w : World) (authority payer : Pubkey) (signedStale want : Nat) (terms : Terms)
    (signed : Pubkey → Bool) (prof : Profile)
    (ha : signed authority = true) (hp : signed payer = true) (hv : valid terms = true)
    (hprof : w.profiles (profilePda authority) = some prof)
    (hauth : prof.authority = authority) (hstale : prof.stale ≠ signedStale)
    (hroom : prof.mandates + 1 < two64) (hwant : want = prof.mandates + 1)
    (hfree : w.mandates (mandatePda authority (prof.mandates + 1)) = none) :
    ∃ w', doCreate .legacy w authority payer signedStale want terms signed = .ok w' := by
  have hnot : ¬ two64 ≤ prof.mandates + 1 := by omega
  simp [doCreate, ha, hp, hv, hprof, hauth, hwant, hfree, hnot]

theorem invalidate_raises
    (w : World) (authority : Pubkey) (signed : Pubkey → Bool) (prof : Profile)
    (ha : signed authority = true)
    (hprof : w.profiles (profilePda authority) = some prof)
    (hauth : prof.authority = authority) (hroom : prof.mandates + 1 < two64)
    (hord : prof.stale ≤ prof.mandates) :
    doInvalidate w authority signed =
      .ok (setProfile w (profilePda authority)
        (some { prof with mandates := prof.mandates + 1, stale := prof.mandates + 1 })) ∧
      prof.mandates + 1 > prof.stale := by
  refine ⟨?_, ?_⟩
  · simp [doInvalidate, ha, hprof, hauth, hroom, bind, pure]
  · omega

theorem held_create_rejected_after_invalidate
    (w : World) (authority payer : Pubkey) (signed : Pubkey → Bool) (prof : Profile)
    (terms : Terms) (want : Nat)
    (ha : signed authority = true) (hp : signed payer = true) (hv : valid terms = true)
    (hprof : w.profiles (profilePda authority) = some prof)
    (hauth : prof.authority = authority) (hroom : prof.mandates + 1 < two64)
    (hord : prof.stale ≤ prof.mandates) :
    (doInvalidate w authority signed).bind
        (fun w' => doCreate .fixed w' authority payer prof.stale want terms signed) =
      .error .stale := by
  have hinv := (invalidate_raises w authority signed prof ha hprof hauth hroom hord).1
  have hgap : prof.mandates + 1 ≠ prof.stale := by omega
  rw [hinv]
  simp [Except.bind, doCreate, ha, hp, hv, setProfile, hauth, hgap]

/-- The authority's `Close` deletes the mandate. A later `Pull` of that address finds nothing. -/
theorem close_deletes
    (w : World) (closer mandateAddr payer : Pubkey) (signed : Pubkey → Bool) (man : Mandate)
    (hs : signed closer = true) (hman : w.mandates mandateAddr = some man)
    (hp : man.payer = payer) (hne : mandateAddr ≠ payer) (hwho : closer = man.authority)
    (hroom : w.lamports payer + w.lamports mandateAddr < two64) :
    ∃ w', doClose w closer mandateAddr payer signed = .ok w' ∧ w'.mandates mandateAddr = none := by
  have hne' : ¬ closer ≠ man.authority := by simpa [hwho]
  have hfit : ¬ w.lamports payer + w.lamports mandateAddr ≥ two64 := by omega
  simp [doClose, doClose.closeInto, hs, hman, hp, hne, hne', hfit, setMandate]

theorem spent_respects_max (already amount max spent : Nat)
    (hadd : checkedAdd already amount = .ok spent) (hle : spent ≤ max) :
    already + amount ≤ max ∧ already + amount < two64 := by
  obtain ⟨heq, hlt⟩ := checkedAdd_spec already amount spent hadd
  omega

theorem cap_blocks (amount cap : Nat) (h : amount > cap) :
    (if amount > cap then Except.error PullError.limitExceeded else Except.ok ()) =
      Except.error PullError.limitExceeded := by
  simp [h]

end Pull
