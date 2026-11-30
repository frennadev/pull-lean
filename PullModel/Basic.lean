/-
  Bytes, little-endian integers and the error codes of Blueshift's Pull program.

  Pinned source: packages/pull-core/src/constants.rs and errors.rs at
  448b96502a7a76e81ea71f01ddb4c1e4c6a7f99f.
-/
namespace Pull

/-- 9999-12-31T23:59:59Z. `constants.rs`: `MAX_TIME`. -/
def maxTime : Int := 253402300799

def termsLen : Nat := 132
def inLen : Nat := 40
def mandateHeader : Nat := 89
def profileLen : Nat := 49

def two64 : Nat := 2 ^ 64
def two63 : Nat := 2 ^ 63
def two32 : Nat := 2 ^ 32

/-! ## Little-endian byte lists -/

def toBytes (n k : Nat) : List Nat :=
  match k with
  | 0 => []
  | k + 1 => (n % 256) :: toBytes (n / 256) k

def ofBytes : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * ofBytes bs

theorem toBytes_length (n k : Nat) : (toBytes n k).length = k := by
  induction k generalizing n with
  | zero => simp [toBytes]
  | succ k ih => simp [toBytes, ih]

theorem ofBytes_toBytes (n k : Nat) (h : n < 256 ^ k) : ofBytes (toBytes n k) = n := by
  induction k generalizing n with
  | zero =>
    simp [toBytes, ofBytes]
    omega
  | succ k ih =>
    simp [toBytes, ofBytes]
    have hdiv : n / 256 < 256 ^ k := by
      have : 256 ^ (k + 1) = 256 ^ k * 256 := by simp [Nat.pow_succ]
      omega
    rw [ih (n / 256) hdiv]
    omega

theorem ofBytes_lt (bs : List Nat) (h : ∀ b ∈ bs, b < 256) : ofBytes bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [ofBytes]
  | cons b bs ih =>
    have hb : b < 256 := h b (by simp)
    have htail : ∀ x ∈ bs, x < 256 := fun x hx => h x (by simp [hx])
    have ihlt := ih htail
    have hexp : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : b + 256 * ofBytes bs < 256 * (ofBytes bs + 1) := by omega
    have hle : ofBytes bs + 1 ≤ 256 ^ bs.length := by omega
    have hmul : 256 * (ofBytes bs + 1) ≤ 256 * 256 ^ bs.length := Nat.mul_le_mul_left 256 hle
    simp [ofBytes, List.length, hexp]
    omega

theorem toBytes_ofBytes (bs : List Nat) (h : ∀ b ∈ bs, b < 256) :
    toBytes (ofBytes bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b < 256 := h b (by simp)
    have htail : ∀ x ∈ bs, x < 256 := fun x hx => h x (by simp [hx])
    have ih' := ih htail
    have hmod : (b + 256 * ofBytes bs) % 256 = b := by omega
    have hdiv : (b + 256 * ofBytes bs) / 256 = ofBytes bs := by omega
    simp [ofBytes, toBytes, List.length, hmod, hdiv, ih']

def wordBytes (n : Nat) : List Nat := toBytes n 8

theorem wordBytes_length (n : Nat) : (wordBytes n).length = 8 := toBytes_length n 8

theorem ofBytes_wordBytes (n : Nat) (h : n < two64) : ofBytes (wordBytes n) = n := by
  simpa [wordBytes, two64] using ofBytes_toBytes n 8 h

def allBelow (bs : List Nat) : Prop := ∀ b ∈ bs, b < 256

theorem wordBytes_below (n : Nat) : allBelow (wordBytes n) := by
  intro b hb
  unfold wordBytes toBytes at hb
  simp [toBytes] at hb
  omega

theorem wordBytes_ofBytes (bs : List Nat) (hlen : bs.length = 8) (h : allBelow bs) :
    wordBytes (ofBytes bs) = bs := by
  simpa [wordBytes, hlen] using toBytes_ofBytes bs h

/-! ## `i64` bitcast, matching `u64::from_le_bytes(_) as i64`. -/

def encI64 (i : Int) : Nat :=
  if i < 0 then ((two64 : Int) + i).toNat else i.toNat

def decI64 (n : Nat) : Int :=
  if n < two63 then (n : Int) else (n : Int) - (two64 : Int)

theorem encI64_decI64 (n : Nat) (h : n < two64) : encI64 (decI64 n) = n := by
  by_cases hn : n < two63
  · have hdec : decI64 n = (n : Int) := by
      unfold decI64
      exact ite_eq_left hn
    rw [hdec]
    unfold encI64
    have : ¬ ((n : Int) < 0) := by omega
    rw [ite_eq_right this]
    exact Int.toNat_natCast n
  · have hdec : decI64 n = (n : Int) - (two64 : Int) := by
      unfold decI64
      exact ite_eq_right hn
    rw [hdec]
    unfold encI64
    have hneg : ((n : Int) - (two64 : Int)) < 0 := by
      have hge : two63 ≤ n := Nat.le_of_not_lt hn
      simp [two63, two64] at hge h ⊢
      omega
    rw [ite_eq_left hneg]
    have heq : (two64 : Int) + ((n : Int) - (two64 : Int)) = (n : Int) := by omega
    rw [heq]
    exact Int.toNat_natCast n

theorem decI64_encI64_nonneg (i : Int) (h0 : 0 ≤ i) (h1 : i < (two63 : Int)) :
    decI64 (encI64 i) = i := by
  unfold encI64 decI64
  have hnn : ¬ i < 0 := by omega
  simp [hnn]
  have hn : i.toNat < two63 := by
    simp [two63] at h1 ⊢
    omega
  simp [hn]
  omega

theorem encI64_of_nonneg (i : Int) (h0 : 0 ≤ i) : encI64 i = i.toNat := by
  unfold encI64
  have : ¬ i < 0 := by omega
  simp [this]

theorem encI64_lt_nonneg (i : Int) (h0 : 0 ≤ i) (h1 : i < (two63 : Int)) : encI64 i < two64 := by
  rw [encI64_of_nonneg i h0]
  have : i.toNat < two63 := by simp [two63] at h1 ⊢; omega
  simp [two63, two64] at this ⊢
  omega

/-! ## Pubkeys: four little-endian `u64` limbs. -/

structure Pubkey where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
deriving DecidableEq, Repr, Inhabited

def Pubkey.zero : Pubkey := ⟨0, 0, 0, 0⟩

def Pubkey.ok (k : Pubkey) : Prop :=
  k.w0 < two64 ∧ k.w1 < two64 ∧ k.w2 < two64 ∧ k.w3 < two64

/-- Right-nested, so each `drop 8` peels one limb. -/
def encKey (k : Pubkey) : List Nat :=
  wordBytes k.w0 ++ (wordBytes k.w1 ++ (wordBytes k.w2 ++ wordBytes k.w3))

def readWord (bs : List Nat) : Nat := ofBytes (bs.take 8)

def readKey (bs : List Nat) : Pubkey :=
  ⟨readWord bs, readWord (bs.drop 8), readWord (bs.drop 16), readWord (bs.drop 24)⟩

def optKey (k : Pubkey) : Option Pubkey :=
  if k = Pubkey.zero then none else some k

theorem append_take_left {α} (l r : List α) : (l ++ r).take l.length = l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem append_drop_left {α} (l r : List α) : (l ++ r).drop l.length = r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem take_word (n : Nat) (rest : List Nat) : (wordBytes n ++ rest).take 8 = wordBytes n := by
  simpa [wordBytes_length] using append_take_left (wordBytes n) rest

theorem drop_word (n : Nat) (rest : List Nat) : (wordBytes n ++ rest).drop 8 = rest := by
  simpa [wordBytes_length] using append_drop_left (wordBytes n) rest

theorem encKey_length (k : Pubkey) : (encKey k).length = 32 := by
  simp [encKey, wordBytes_length]

theorem enc_drop8 (k : Pubkey) :
    (encKey k).drop 8 = wordBytes k.w1 ++ (wordBytes k.w2 ++ wordBytes k.w3) := by
  simp [encKey, drop_word]

theorem enc_drop16 (k : Pubkey) :
    (encKey k).drop 16 = wordBytes k.w2 ++ wordBytes k.w3 := by
  have h8 := enc_drop8 k
  have h : (encKey k).drop 16 = ((encKey k).drop 8).drop 8 := by
    simpa using (List.drop_drop (encKey k) 8 8).symm
  simpa [h, h8, drop_word]

theorem enc_drop24 (k : Pubkey) : (encKey k).drop 24 = wordBytes k.w3 := by
  have h16 := enc_drop16 k
  have h : (encKey k).drop 24 = ((encKey k).drop 16).drop 8 := by
    simpa using (List.drop_drop (encKey k) 16 8).symm
  simpa [h, h16, drop_word]

theorem readKey_encKey (k : Pubkey) (h : k.ok) : readKey (encKey k) = k := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold readKey readWord
  have t0 : (encKey k).take 8 = wordBytes k.w0 := by simp [encKey, take_word]
  have t1 : ((encKey k).drop 8).take 8 = wordBytes k.w1 := by rw [enc_drop8, take_word]
  have t2 : ((encKey k).drop 16).take 8 = wordBytes k.w2 := by rw [enc_drop16, take_word]
  have t3 : ((encKey k).drop 24).take 8 = wordBytes k.w3 := by
    rw [enc_drop24]
    simpa [wordBytes_length] using List.take_of_length_le (l := wordBytes k.w3) (i := 8) (by simp [wordBytes_length])
  rw [t0, t1, t2, t3]
  simp [ofBytes_wordBytes _ h0, ofBytes_wordBytes _ h1, ofBytes_wordBytes _ h2, ofBytes_wordBytes _ h3]

/-! ## Errors. Discriminants match `#[repr(u32)]` in `errors.rs`, in order.
`invalidInstructionData` and `notEnoughAccountKeys` are `ProgramError`s, not custom codes.
`clockRegressed` is the guard proposed in FINDINGS.md; it is not in the pinned source. -/

inductive PullError where
  | notSigner
  | notMutable
  | invalidAccountOwner
  | invalidAccountLength
  | invalidTag
  | invalidSeeds
  | alreadyInitialized
  | malformedTerms
  | invalidTerms
  | notYetValid
  | expired
  | invalidSpender
  | notClosable
  | invalidPayer
  | invalidPull
  | limitExceeded
  | invalidTarget
  | overflow
  | notReceived
  | invalidEventAuthority
  | invalidProfile
  | stale
  | invalidDestination
  | zeroAmount
  | invalidInstructionData
  | notEnoughAccountKeys
  | arithmeticOverflow
  | tokenMismatch
  | tokenFunds
  | clockRegressed
deriving DecidableEq, Repr, Inhabited

def PullError.code : PullError → Nat
  | .notSigner => 0
  | .notMutable => 1
  | .invalidAccountOwner => 2
  | .invalidAccountLength => 3
  | .invalidTag => 4
  | .invalidSeeds => 5
  | .alreadyInitialized => 6
  | .malformedTerms => 7
  | .invalidTerms => 8
  | .notYetValid => 9
  | .expired => 10
  | .invalidSpender => 11
  | .notClosable => 12
  | .invalidPayer => 13
  | .invalidPull => 14
  | .limitExceeded => 15
  | .invalidTarget => 16
  | .overflow => 17
  | .notReceived => 18
  | .invalidEventAuthority => 19
  | .invalidProfile => 20
  | .stale => 21
  | .invalidDestination => 22
  | .zeroAmount => 23
  | .invalidInstructionData => 100
  | .notEnoughAccountKeys => 101
  | .arithmeticOverflow => 102
  | .tokenMismatch => 103
  | .tokenFunds => 104
  | .clockRegressed => 24

end Pull
