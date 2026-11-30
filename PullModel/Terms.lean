/-
  Terms, the canonical codec and the spending window.

  Pinned source: packages/pull-core/src/terms.rs at
  448b96502a7a76e81ea71f01ddb4c1e4c6a7f99f.
  An absent value is all zeroes. `in` is a suffix, present only when the bytes are 172 long.
-/
import PullModel.Basic

namespace Pull

structure InPay where
  to : Pubkey
  minAmt : Nat
deriving DecidableEq, Repr

/-- What `Create` stores and `Pull` reads. Field names follow `terms.rs`. -/
@[ext]
structure Terms where
  spender : Option Pubkey
  notBefore : Int
  notAfter : Option Int
  source : Pubkey
  dest : Option Pubkey
  max : Nat
  period : Option Nat
  maxPerPull : Option Nat
  inn : Option InPay
deriving DecidableEq, Repr

def TimeOk (t : Int) : Prop := 0 ≤ t ∧ t ≤ maxTime

def Terms.fits (t : Terms) : Prop :=
  t.source.ok ∧
  (∀ k, t.spender = some k → k.ok) ∧
  (∀ k, t.dest = some k → k.ok) ∧
  t.max < two64 ∧
  (∀ p, t.period = some p → p < two32 ∧ 0 < p) ∧
  (∀ m, t.maxPerPull = some m → m < two64 ∧ 0 < m) ∧
  (∀ i, t.inn = some i → i.to.ok ∧ i.minAmt < two64) ∧
  0 ≤ t.notBefore ∧ t.notBefore < (two63 : Int) ∧
  (∀ a, t.notAfter = some a → 0 ≤ a ∧ a < (two63 : Int))

/-- Zero never stands for a present value. `decode` only returns terms like this. -/
def Canonical (t : Terms) : Prop :=
  (∀ k, t.spender = some k → k ≠ Pubkey.zero) ∧
  (∀ k, t.dest = some k → k ≠ Pubkey.zero) ∧
  (∀ a, t.notAfter = some a → a ≠ 0) ∧
  (∀ p, t.period = some p → p ≠ 0) ∧
  (∀ m, t.maxPerPull = some m → m ≠ 0) ∧
  (∀ i, t.inn = some i → i.to ≠ Pubkey.zero)

def timeOk (t : Int) : Bool :=
  decide (0 ≤ t) && decide (t ≤ maxTime)

def valid (t : Terms) : Bool :=
  timeOk t.notBefore &&
  (match t.notAfter with
    | none => true
    | some a => decide (t.notBefore < a) && timeOk a) &&
  decide (0 < t.max) &&
  (match t.maxPerPull with
    | none => true
    | some m => decide (m ≤ t.max)) &&
  (match t.inn with
    | none => true
    | some i => decide (i.to ≠ Pubkey.zero) && decide (0 < i.minAmt)) &&
  (decide t.spender.isSome || decide t.dest.isSome || decide t.inn.isSome)

private theorem and_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp_all

private theorem and_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp_all

theorem valid_notBefore (t : Terms) (h : valid t = true) : 0 ≤ t.notBefore ∧ t.notBefore ≤ maxTime := by
  -- `&&` associates left; `timeOk` is the innermost left conjunct.
  have h := and_true_left (and_true_left (and_true_left (and_true_left h)))
  have h := and_true_left h
  simp only [timeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem valid_max_pos (t : Terms) (h : valid t = true) : 0 < t.max := by
  have h := and_true_right (and_true_left (and_true_left (and_true_left h)))
  simpa [decide_eq_true_eq] using h

theorem valid_cap (t : Terms) (h : valid t = true) (m : Nat) (hm : t.maxPerPull = some m) : m ≤ t.max := by
  have h := and_true_right (and_true_left (and_true_left h))
  simp [hm, decide_eq_true_eq] at h
  exact h

theorem valid_notAfter (t : Terms) (h : valid t = true) (a : Int) (ha : t.notAfter = some a) :
    t.notBefore < a ∧ 0 ≤ a ∧ a ≤ maxTime := by
  have h := and_true_left (and_true_left (and_true_left (and_true_left h)))
  have h := and_true_right h
  simp [ha, timeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem valid_in (t : Terms) (h : valid t = true) (i : InPay) (hi : t.inn = some i) :
    i.to ≠ Pubkey.zero ∧ 0 < i.minAmt := by
  have h := and_true_right (and_true_left h)
  simp [hi, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem valid_bound (t : Terms) (h : valid t = true) :
    (t.spender.isSome = true ∨ t.dest.isSome = true) ∨ t.inn.isSome = true := by
  have h := and_true_right h
  simpa [Bool.or_eq_true] using h

/-! ## Encoding -/

def encOptKey : Option Pubkey → List Nat
  | none => encKey Pubkey.zero
  | some k => encKey k

def encStamp (i : Int) : List Nat := wordBytes (encI64 i)

def encOptStamp : Option Int → List Nat
  | none => wordBytes 0
  | some i => encStamp i

def encU32 (n : Nat) : List Nat := toBytes n 4

def encOptU32 : Option Nat → List Nat
  | none => encU32 0
  | some n => encU32 n

def encOptU64 : Option Nat → List Nat
  | none => wordBytes 0
  | some n => wordBytes n

def encIn : Option InPay → List Nat
  | none => []
  | some i => encKey i.to ++ wordBytes i.minAmt

def encode (t : Terms) : List Nat :=
  encOptKey t.spender ++
    (encStamp t.notBefore ++
      (encOptStamp t.notAfter ++
        (encKey t.source ++
          (encOptKey t.dest ++
            (wordBytes t.max ++
              (encOptU32 t.period ++
                (encOptU64 t.maxPerPull ++ encIn t.inn)))))))

def field (b : List Nat) (off len : Nat) : List Nat := (b.drop off).take len

def decodeFields (b : List Nat) (hasIn : Bool) : Terms where
  spender := optKey (readKey (field b 0 32))
  notBefore := decI64 (ofBytes (field b 32 8))
  notAfter :=
    let na := decI64 (ofBytes (field b 40 8))
    if na = 0 then none else some na
  source := readKey (field b 48 32)
  dest := optKey (readKey (field b 80 32))
  max := ofBytes (field b 112 8)
  period :=
    let p := ofBytes (field b 120 4)
    if p = 0 then none else some p
  maxPerPull :=
    let m := ofBytes (field b 124 8)
    if m = 0 then none else some m
  inn :=
    if hasIn then
      some { to := readKey (field b 132 32), minAmt := ofBytes (field b 164 8) }
    else none

/-- `Terms::decode`. Wrong lengths are `MalformedTerms`; a broken rule is `InvalidTerms`. -/
def decode (b : List Nat) : Except PullError Terms :=
  let parsed : Option (Bool × Terms) :=
    if b.length = termsLen then some (false, decodeFields b false)
    else if b.length = termsLen + inLen then some (true, decodeFields b true)
    else none
  match parsed with
  | none => .error .malformedTerms
  | some (_, t) => if valid t then .ok t else .error .invalidTerms

/-! ## Window. `terms.rs`: `(now - not_before).div_euclid(period)`.
For a non-negative difference this is ordinary division. The program calls it only
once `now ≥ not_before`. -/

def window (t : Terms) (now : Int) : Nat :=
  match t.period with
  | none => 0
  | some s =>
    if s = 0 then 0
    else if now < t.notBefore then 0
    else (now - t.notBefore).toNat / s

theorem window_mono (t : Terms) (now1 now2 : Int)
    (h0 : t.notBefore ≤ now1) (h1 : now1 ≤ now2) :
    window t now1 ≤ window t now2 := by
  match hp : t.period with
  | none => simp [window, hp]
  | some s =>
    by_cases hs : s = 0
    · simp [window, hp, hs]
    · have n1 : ¬ now1 < t.notBefore := by omega
      have n2 : ¬ now2 < t.notBefore := by omega
      simp [window, hp, hs, n1, n2]
      apply Nat.div_le_div_right
      exact Int.toNat_le_toNat (by omega)

theorem window_bound (t : Terms) (now : Int) (h0 : 0 ≤ t.notBefore) (h1 : t.notBefore ≤ now)
    (hnow : now ≤ maxTime) : window t now ≤ maxTime.toNat := by
  match hp : t.period with
  | none => simp [window, hp]
  | some s =>
    by_cases hs : s = 0
    · simp [window, hp, hs]
    · have n1 : ¬ now < t.notBefore := by omega
      have hdiff : (now - t.notBefore).toNat ≤ maxTime.toNat := Int.toNat_le_toNat (by omega)
      have hdiv : (now - t.notBefore).toNat / s ≤ (now - t.notBefore).toNat := Nat.div_le_self _ _
      simp [window, hp, hs, n1]
      exact Nat.le_trans hdiv hdiff

theorem window_fits_u64 (t : Terms) (now : Int) (h0 : 0 ≤ t.notBefore) (h1 : t.notBefore ≤ now)
    (hnow : now ≤ maxTime) : window t now < two64 := by
  have h := window_bound t now h0 h1 hnow
  have hm : maxTime.toNat < two64 := by simp [maxTime, two64]
  exact Nat.lt_of_le_of_lt h hm

end Pull
