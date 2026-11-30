/-
  Concrete runs. `native_decide` evaluates the handlers, so these are proofs about
  the same functions the theorems quantify over.

  The held-Create numbers are the ones in issue #3: a profile that has handed out
  index 1, a Create aimed at index 3, one Invalidate, then that Create.
-/
import PullModel.Ix

namespace Pull

def kN (n : Nat) : Pubkey := ⟨n, 0, 0, 0⟩

def demoOwner : Pubkey := kN 10
def demoSpender : Pubkey := kN 11
def demoMint : Pubkey := kN 20
def demoFrom : Pubkey := kN 21
def demoTo : Pubkey := kN 22

def demoSigned (k : Pubkey) : Bool :=
  k = demoOwner || k = demoSpender

def demoTerms : Terms where
  spender := some demoSpender
  notBefore := 0
  notAfter := none
  source := demoFrom
  dest := none
  max := 10
  period := none
  maxPerPull := none
  inn := none

def periodTerms : Terms where
  spender := some demoSpender
  notBefore := 0
  notAfter := none
  source := demoFrom
  dest := none
  max := 10
  period := some 1
  maxPerPull := none
  inn := none

def demoTok (owner amount : Nat) (del : Option Pubkey) : Tok where
  mint := demoMint
  owner := kN owner
  amount := amount
  delegate := del
  delegated := 1000

def demoWorld : World where
  profiles := fun _ => none
  mandates := fun _ => none
  tokens := fun a =>
    if a = demoFrom then some (demoTok 10 100 (some engine))
    else if a = demoTo then some (demoTok 11 0 none)
    else none
  mints := fun a => if a = demoMint then some { feeBps := 0, feeCap := 0 } else none
  lamports := fun _ => 5
  clock := 1000
  log := []

def pullIx (sem : Semantics) (index amount : Nat) : PullIx where
  sem := sem
  spender := demoSpender
  mandateAddr := mandatePda demoOwner index
  profileAddr := profilePda demoOwner
  fromAddr := demoFrom
  mintAddr := demoMint
  toAddr := demoTo
  payFrom := demoTo
  payMint := demoMint
  payTo := demoFrom
  amount := amount
  pay := 0

def balanceTo (w : World) : Nat :=
  match w.tokens demoTo with
  | some t => t.amount
  | none => 0

/-- Issue #3 at 0bf2bbd: the Create aimed two ahead lands after one Invalidate, and pulls. -/
def legacyHeld : Except PullError Nat := do
  let w ← doOpen demoWorld demoOwner demoOwner demoSigned
  let w ← doCreate .legacy w demoOwner demoOwner 0 1 demoTerms demoSigned
  let w ← doInvalidate w demoOwner demoSigned
  let w ← doCreate .legacy w demoOwner demoOwner 0 3 demoTerms demoSigned
  let w ← doPull w (pullIx .upstream 3 10) demoSigned
  pure (balanceTo w)

/-- The same steps at 448b965. The held Create carries stale 0 and is refused. -/
def fixedHeld : Except PullError Nat := do
  let w ← doOpen demoWorld demoOwner demoOwner demoSigned
  let w ← doCreate .fixed w demoOwner demoOwner 0 1 demoTerms demoSigned
  let w ← doInvalidate w demoOwner demoSigned
  let w ← doCreate .fixed w demoOwner demoOwner 0 3 demoTerms demoSigned
  let w ← doPull w (pullIx .upstream 3 10) demoSigned
  pure (balanceTo w)

/-- Clock 5, then 4, then 5 again. Upstream grants the allowance three times. -/
def rewindUpstream : Except PullError Nat := do
  let w0 := setClock demoWorld 5
  let w ← doOpen w0 demoOwner demoOwner demoSigned
  let w ← doCreate .fixed w demoOwner demoOwner 0 1 periodTerms demoSigned
  let w ← doPull w (pullIx .upstream 1 10) demoSigned
  let w := setClock w 4
  let w ← doPull w (pullIx .upstream 1 10) demoSigned
  let w := setClock w 5
  let w ← doPull w (pullIx .upstream 1 10) demoSigned
  pure (balanceTo w)

/-- The guarded spender refuses the step backward, so the second pull does not land. -/
def rewindGuarded : Except PullError Nat := do
  let w0 := setClock demoWorld 5
  let w ← doOpen w0 demoOwner demoOwner demoSigned
  let w ← doCreate .fixed w demoOwner demoOwner 0 1 periodTerms demoSigned
  let w ← doPull w (pullIx .guarded 1 10) demoSigned
  let w := setClock w 4
  let _ ← doPull w (pullIx .guarded 1 10) demoSigned
  pure (0 : Nat)

def isOk (n : Nat) : Except PullError Nat → Bool
  | .ok m => m == n
  | .error _ => false

def isErr (e : PullError) : Except PullError Nat → Bool
  | .error e' => e == e'
  | .ok _ => false

theorem demo_terms_valid : valid demoTerms = true := by decide

theorem period_terms_valid : valid periodTerms = true := by decide

theorem legacy_held_create_pulls : isOk 10 legacyHeld = true := by decide

theorem fixed_held_create_rejected : isErr .stale fixedHeld = true := by decide

theorem upstream_rewind_triples_the_allowance : isOk 30 rewindUpstream = true := by decide

theorem guarded_rewind_rejected : isErr .clockRegressed rewindGuarded = true := by decide

end Pull
