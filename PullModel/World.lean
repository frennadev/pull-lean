/-
  Accounts the handlers read and write. Addresses of profiles and mandates are the
  images of `profilePda` and `mandatePda`. Those functions are not Solana's
  `find_program_address`; the handlers only test equality with them, which is what
  the program's seed check decides. Injectivity of the real PDA map is a hypothesis
  where a theorem needs it (`mandatePda_index`).
-/
import PullModel.Terms

namespace Pull

def engine : Pubkey := ⟨7, 0, 0, 0⟩

def profilePda (authority : Pubkey) : Pubkey := ⟨authority.w0, 1, 0, 0⟩

def mandatePda (authority : Pubkey) (index : Nat) : Pubkey := ⟨authority.w0, 2, index, 0⟩

theorem mandatePda_index {a b : Pubkey} {i j : Nat}
    (h : mandatePda a i = mandatePda b j) : i = j := by
  simpa [mandatePda] using congrArg (fun k : Pubkey => k.w2) h

theorem profile_ne_mandate (a b : Pubkey) (i : Nat) : profilePda a ≠ mandatePda b i := by
  intro h
  simp [profilePda, mandatePda] at h

structure Profile where
  authority : Pubkey
  mandates : Nat
  stale : Nat
deriving DecidableEq, Repr

def Profile.ok (p : Profile) : Prop := p.stale ≤ p.mandates ∧ p.mandates < two64

structure Mandate where
  authority : Pubkey
  payer : Pubkey
  index : Nat
  consumed : Nat
  win : Nat
  terms : Terms
deriving DecidableEq, Repr

structure Tok where
  mint : Pubkey
  owner : Pubkey
  amount : Nat
  delegate : Option Pubkey
  delegated : Nat
deriving DecidableEq, Repr

structure MintInfo where
  feeBps : Nat
  feeCap : Nat
deriving DecidableEq, Repr

/-- One recorded pull: mandate address, window id, amount. -/
abbrev Ev := Pubkey × Nat × Nat

structure World where
  profiles : Pubkey → Option Profile
  mandates : Pubkey → Option Mandate
  tokens : Pubkey → Option Tok
  mints : Pubkey → Option MintInfo
  lamports : Pubkey → Nat
  clock : Int
  log : List Ev

def World.empty : World where
  profiles := fun _ => none
  mandates := fun _ => none
  tokens := fun _ => none
  mints := fun _ => none
  lamports := fun _ => 0
  clock := 0
  log := []

def sumWindow (log : List Ev) (addr : Pubkey) (win : Nat) : Nat :=
  match log with
  | [] => 0
  | ⟨a, w, n⟩ :: rest =>
    (if a = addr ∧ w = win then n else 0) + sumWindow rest addr win

theorem sumWindow_cons_eq (rest : List Ev) (addr : Pubkey) (win n : Nat) :
    sumWindow (⟨addr, win, n⟩ :: rest) addr win = n + sumWindow rest addr win := by
  simp [sumWindow]

theorem sumWindow_cons_ne {e : Ev} {rest : List Ev} {addr : Pubkey} {win : Nat}
    (h : ¬ (e.1 = addr ∧ e.2.1 = win)) :
    sumWindow (e :: rest) addr win = sumWindow rest addr win := by
  cases e with
  | mk a p =>
    cases p with
    | mk w n =>
      simp [sumWindow, h]

def checkedAdd (a b : Nat) : Except PullError Nat :=
  if h : a + b < two64 then .ok (a + b) else .error .overflow

theorem checkedAdd_eq (a b : Nat) (h : a + b < two64) : checkedAdd a b = .ok (a + b) := by
  simp [checkedAdd, h]

theorem checkedAdd_spec (a b n : Nat) (h : checkedAdd a b = .ok n) :
    n = a + b ∧ n < two64 := by
  simp [checkedAdd] at h
  split at h
  · cases h; simp_all
  · cases h

/-- `upstream` is the pinned program: a different window id starts the allowance over.
`guarded` is the FINDINGS.md patch: a smaller id is refused. -/
inductive Semantics where
  | upstream
  | guarded
deriving DecidableEq, Repr

/-- `legacy` is commit 0bf2bbd (Create carries no stale). `fixed` is 448b965. -/
inductive Version where
  | legacy
  | fixed
deriving DecidableEq, Repr

def baseSpent (sem : Semantics) (recorded consumed window : Nat) : Except PullError Nat :=
  match sem with
  | .upstream => .ok (if window = recorded then consumed else 0)
  | .guarded =>
    if window < recorded then .error .clockRegressed
    else if window = recorded then .ok consumed else .ok 0

theorem guarded_forward {recorded consumed window n : Nat}
    (h : baseSpent .guarded recorded consumed window = .ok n) : recorded ≤ window := by
  simp [baseSpent] at h
  split at h
  · cases h
  · split at h
    · cases h; omega
    · cases h; omega

def feeOf (m : MintInfo) (amount : Nat) : Nat :=
  min m.feeCap ((amount * m.feeBps) / 10000)

theorem fee_le_amount (m : MintInfo) (amount : Nat) (h : m.feeBps ≤ 10000) :
    feeOf m amount ≤ amount := by
  unfold feeOf
  have hmul : amount * m.feeBps ≤ amount * 10000 := Nat.mul_le_mul_left amount h
  have hdiv : (amount * m.feeBps) / 10000 ≤ (amount * 10000) / 10000 := Nat.div_le_div_right hmul
  have hcancel : (amount * 10000) / 10000 = amount := Nat.mul_div_cancel amount (by decide)
  have : (amount * m.feeBps) / 10000 ≤ amount := by simpa [hcancel] using hdiv
  exact Nat.le_trans (Nat.min_le_right _ _) this

end Pull
