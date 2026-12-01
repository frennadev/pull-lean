/-
  The terms codec is canonical. `decode (encode t) = ok t` for a canonical term that
  passes `valid`, and `decode b = ok t` implies `encode t = b`.
-/
import PullModel.Terms

namespace Pull

theorem Pubkey.zero_ok : Pubkey.zero.ok := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Pubkey.zero, two64]

theorem optKey_zero : optKey Pubkey.zero = none := by simp [optKey]

theorem optKey_of_ne (k : Pubkey) (h : k ≠ Pubkey.zero) : optKey k = some k := by
  simp [optKey, h]

theorem encOptKey_length (o : Option Pubkey) : (encOptKey o).length = 32 := by
  cases o <;> simp [encOptKey, encKey_length]

theorem encStamp_length (i : Int) : (encStamp i).length = 8 := by simp [encStamp, wordBytes_length]

theorem encOptStamp_length (o : Option Int) : (encOptStamp o).length = 8 := by
  cases o <;> simp [encOptStamp, encStamp_length, wordBytes_length]

theorem encU32_length (n : Nat) : (encU32 n).length = 4 := by simp [encU32, toBytes_length]

theorem encOptU32_length (o : Option Nat) : (encOptU32 o).length = 4 := by
  cases o <;> simp [encOptU32, encU32_length]

theorem encOptU64_length (o : Option Nat) : (encOptU64 o).length = 8 := by
  cases o <;> simp [encOptU64, wordBytes_length]

theorem len_add4 (a b c d : Nat) (ha : a = 32) (hb : b = 8) (hc : c = 8) (hd : d = 32) :
    a + (b + (c + d)) = 80 := by omega

theorem encode_length (t : Terms) :
    (encode t).length = if t.inn.isSome then termsLen + inLen else termsLen := by
  cases hi : t.inn with
  | none =>
    simp [encode, hi, encIn, termsLen, inLen, encOptKey_length, encStamp_length,
      encOptStamp_length, encKey_length, encOptU32_length, encOptU64_length, wordBytes_length]
  | some i =>
    simp [encode, hi, encIn, termsLen, inLen, encOptKey_length, encStamp_length,
      encOptStamp_length, encKey_length, encOptU32_length, encOptU64_length, wordBytes_length]

theorem field_at (pre chunk rest : List Nat) (hc : chunk.length = n) (hp : pre.length = off) :
    field (pre ++ (chunk ++ rest)) off n = chunk := by
  simpa [field, hp, hc] using
    And.intro (append_drop_left pre (chunk ++ rest)) (append_take_left chunk rest)

/-- `append_drop_left` and `append_take_left` as one equality. -/
theorem field_at' (pre chunk rest : List Nat) (hc : chunk.length = n) (hp : pre.length = off) :
    field (pre ++ (chunk ++ rest)) off n = chunk := by
  have hd : (pre ++ (chunk ++ rest)).drop pre.length = chunk ++ rest := append_drop_left _ _
  have ht : ((chunk ++ rest).take chunk.length) = chunk := append_take_left _ _
  simp [field, hp, hc, hd, ht]

theorem encI64_stamp (i : Int) (h0 : 0 ≤ i) (h1 : i < (two63 : Int)) :
    ofBytes (encStamp i) = encI64 i := by
  simpa [encStamp] using ofBytes_wordBytes (encI64 i) (encI64_lt_nonneg i h0 h1)

theorem dec_enc_stamp (i : Int) (h0 : 0 ≤ i) (h1 : i < (two63 : Int)) :
    decI64 (ofBytes (encStamp i)) = i := by
  rw [encI64_stamp i h0 h1]
  exact decI64_encI64_nonneg i h0 h1

theorem ofBytes_word (n : Nat) (h : n < two64) : ofBytes (wordBytes n) = n := ofBytes_wordBytes n h

theorem ofBytes_u32 (n : Nat) (h : n < two32) : ofBytes (encU32 n) = n := by
  simpa [encU32, two32] using ofBytes_toBytes n 4 h

/-! ### Reading an encoding -/

theorem decodeFields_encode (t : Terms) (hc : Canonical t) (hf : t.fits) :
    decodeFields (encode t) t.inn.isSome = t := by
  rcases t with ⟨spender, notBefore, notAfter, source, dest, limit, period, maxPerPull, inn⟩
  rcases hf with ⟨hsrc, hsp, hdest, hmax, hper, hmpp, hinn, hnb0, hnb1, hna⟩
  rcases hc with ⟨csp, cdest, cna, cper, cmpp, cin⟩
  let t' : Terms := ⟨spender, notBefore, notAfter, source, dest, limit, period, maxPerPull, inn⟩
  let p0 := encOptKey spender
  let p1 := encStamp notBefore
  let p2 := encOptStamp notAfter
  let p3 := encKey source
  let p4 := encOptKey dest
  let p5 := wordBytes limit
  let p6 := encOptU32 period
  let p7 := encOptU64 maxPerPull
  let p8 := encIn inn
  let rest1 := p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ p8))))))
  let rest2 := p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ p8)))))
  let rest3 := p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ p8))))
  let rest4 := p4 ++ (p5 ++ (p6 ++ (p7 ++ p8)))
  let rest5 := p5 ++ (p6 ++ (p7 ++ p8))
  let rest6 := p6 ++ (p7 ++ p8)
  let rest7 := p7 ++ p8
  have henc : encode t' = p0 ++ rest1 := by
    simp [t', encode, p0, rest1, p1, p2, p3, p4, p5, p6, p7, p8]
  have l0 : p0.length = 32 := encOptKey_length _
  have l1 : p1.length = 8 := encStamp_length _
  have l2 : p2.length = 8 := encOptStamp_length _
  have l3 : p3.length = 32 := encKey_length _
  have l4 : p4.length = 32 := encOptKey_length _
  have l5 : p5.length = 8 := wordBytes_length _
  have l6 : p6.length = 4 := encOptU32_length _
  have l7 : p7.length = 8 := encOptU64_length _
  have f0 : field (encode t') 0 32 = p0 := by
    rw [henc]; exact field_at' [] p0 rest1 l0 rfl
  have pre1 : p0.length = 32 := l0
  have f1 : field (encode t') 32 8 = p1 := by
    rw [henc]; simp only [rest1]; exact field_at' p0 p1 rest2 l1 pre1
  have pre2 : (p0 ++ p1).length = 40 := by simp [l0, l1]
  have f2 : field (encode t') 40 8 = p2 := by
    rw [henc]; simp only [rest1, rest2]; rw [← List.append_assoc]
    exact field_at' (p0 ++ p1) p2 rest3 l2 pre2
  have pre3 : ((p0 ++ p1) ++ p2).length = 48 := by simp [l0, l1, l2]
  have f3 : field (encode t') 48 32 = p3 := by
    rw [henc]; simp only [rest1, rest2, rest3]
    rw [← List.append_assoc, ← List.append_assoc]
    exact field_at' ((p0 ++ p1) ++ p2) p3 rest4 l3 pre3
  have pre4 : (((p0 ++ p1) ++ p2) ++ p3).length = 80 := by simp [l0, l1, l2, l3]
  have f4 : field (encode t') 80 32 = p4 := by
    rw [henc]; simp only [rest1, rest2, rest3, rest4]
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact field_at' (((p0 ++ p1) ++ p2) ++ p3) p4 rest5 l4 pre4
  have pre5 : ((((p0 ++ p1) ++ p2) ++ p3) ++ p4).length = 112 := by simp [l0, l1, l2, l3, l4]
  have f5 : field (encode t') 112 8 = p5 := by
    rw [henc]; simp only [rest1, rest2, rest3, rest4, rest5]
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact field_at' ((((p0 ++ p1) ++ p2) ++ p3) ++ p4) p5 rest6 l5 pre5
  have pre6 : (((((p0 ++ p1) ++ p2) ++ p3) ++ p4) ++ p5).length = 120 := by simp [l0, l1, l2, l3, l4, l5]
  have f6 : field (encode t') 120 4 = p6 := by
    rw [henc]; simp only [rest1, rest2, rest3, rest4, rest5, rest6]
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc]
    exact field_at' (((((p0 ++ p1) ++ p2) ++ p3) ++ p4) ++ p5) p6 rest7 l6 pre6
  have pre7 : ((((((p0 ++ p1) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6).length = 124 := by
    simp [l0, l1, l2, l3, l4, l5, l6]
  have f7 : field (encode t') 124 8 = p7 := by
    rw [henc]; simp only [rest1, rest2, rest3, rest4, rest5, rest6, rest7]
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc]
    exact field_at' ((((((p0 ++ p1) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) p7 p8 l7 pre7
  -- Spender.
  have hs : (decodeFields (encode t') inn.isSome).spender = spender := by
    cases spender with
    | none => simp [decodeFields, f0, p0, encOptKey, readKey_encKey _ Pubkey.zero_ok, optKey_zero]
    | some k =>
      simp [decodeFields, f0, p0, encOptKey, readKey_encKey _ (hsp k rfl), optKey_of_ne _ (csp k rfl)]
  have hnb : (decodeFields (encode t') inn.isSome).notBefore = notBefore := by
    simp [decodeFields, f1, p1, dec_enc_stamp _ hnb0 hnb1]
  have hna' : (decodeFields (encode t') inn.isSome).notAfter = notAfter := by
    cases notAfter with
    | none =>
      simp [decodeFields, f2, p2, encOptStamp, encStamp, ofBytes_wordBytes 0 (by simp [two64]),
        decI64, two63]
    | some a =>
      have ⟨ha0, ha1⟩ := hna a rfl
      have hne : a ≠ 0 := cna a rfl
      simp [decodeFields, f2, p2, encOptStamp, dec_enc_stamp _ ha0 ha1, hne]
  have hsource : (decodeFields (encode t') inn.isSome).source = source := by
    simp [decodeFields, f3, p3, readKey_encKey _ hsrc]
  have hdest' : (decodeFields (encode t') inn.isSome).dest = dest := by
    cases dest with
    | none => simp [decodeFields, f4, p4, encOptKey, readKey_encKey _ Pubkey.zero_ok, optKey_zero]
    | some k =>
      simp [decodeFields, f4, p4, encOptKey, readKey_encKey _ (hdest k rfl), optKey_of_ne _ (cdest k rfl)]
  have hmx : (decodeFields (encode t') inn.isSome).max = limit := by
    simp [decodeFields, f5, p5, ofBytes_word _ hmax]
  have hperiod : (decodeFields (encode t') inn.isSome).period = period := by
    cases period with
    | none =>
      simp [decodeFields, f6, p6, encOptU32, encU32, ofBytes_toBytes 0 4 (by simp), two32]
    | some p =>
      obtain ⟨hp, hp0⟩ := hper p rfl
      have hne : p ≠ 0 := cper p rfl
      simp [decodeFields, f6, p6, encOptU32, ofBytes_u32 _ hp, hne]
  have hpull : (decodeFields (encode t') inn.isSome).maxPerPull = maxPerPull := by
    cases maxPerPull with
    | none =>
      simp [decodeFields, f7, p7, encOptU64, ofBytes_wordBytes 0 (by simp [two64])]
    | some m =>
      obtain ⟨hm, hm0⟩ := hmpp m rfl
      have hne : m ≠ 0 := cmpp m rfl
      simp [decodeFields, f7, p7, encOptU64, ofBytes_word _ hm, hne]
  have hinn' : (decodeFields (encode t') inn.isSome).inn = inn := by
    cases inn with
    | none => simp [decodeFields]
    | some i =>
      have hoff : (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ p7))))))).length = 132 := by
        simp [l0, l1, l2, l3, l4, l5, l6, l7]
      have fi : field (encode t') 132 32 = encKey i.to := by
        have h := field_at' (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ p7)))))))
          (encKey i.to) (wordBytes i.minAmt) (encKey_length _) hoff
        simpa [henc, rest1, rest2, rest3, rest4, rest5, rest6, rest7, p8, encIn] using h
      have hoff2 : (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ encKey i.to)))))))).length = 164 := by
        simp [l0, l1, l2, l3, l4, l5, l6, l7, encKey_length]
      have fm : field (encode t') 164 8 = wordBytes i.minAmt := by
        have h := field_at' (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ encKey i.to))))))))
          (wordBytes i.minAmt) [] (wordBytes_length _) hoff2
        simpa [henc, rest1, rest2, rest3, rest4, rest5, rest6, rest7, p8, encIn] using h
      obtain ⟨hto, hmin⟩ := hinn i rfl
      simp [decodeFields, fi, fm, readKey_encKey _ hto, ofBytes_word _ hmin]
  exact Terms.ext hs hnb hna' hsource hdest' hmx hperiod hpull hinn'

theorem decode_encode (t : Terms) (hv : valid t = true) (hc : Canonical t) (hf : t.fits) :
    decode (encode t) = .ok t := by
  have hflds := decodeFields_encode t hc hf
  have hlen := encode_length t
  cases hi : t.inn with
  | none =>
    have hflag : t.inn.isSome = false := by simp [hi]
    simp [decode, hlen, hflag, termsLen, inLen]
    rw [← hflag, hflds]
    simp [hv]
  | some i =>
    have hflag : t.inn.isSome = true := by simp [hi]
    have hne : t.inn ≠ none := by simp [hi]
    simp [decode, hlen, hflag, hne, termsLen, inLen]
    rw [← hflag, hflds]
    simp [hv]
    exact hne

/-! ### `encode (decode b) = b`

A list `decode` accepts is a canonical encoding: each field's bytes are what `encode`
writes for the value it read, sentinels included. Bytes are `Nat`s, so the statement
asks them to be below 256. -/

theorem allBelow_drop (b : List Nat) (hb : allBelow b) (n : Nat) : allBelow (b.drop n) := by
  intro x hx
  exact hb x (List.mem_of_mem_drop hx)

theorem allBelow_take (b : List Nat) (hb : allBelow b) (n : Nat) : allBelow (b.take n) := by
  intro x hx
  exact hb x (List.mem_of_mem_take hx)

theorem allBelow_field (b : List Nat) (hb : allBelow b) (off len : Nat) :
    allBelow (field b off len) :=
  allBelow_take _ (allBelow_drop b hb off) _

theorem drop_eq_field (b : List Nat) (off len : Nat) :
    b.drop off = field b off len ++ b.drop (off + len) := by
  simpa [field, List.drop_drop] using (List.take_append_drop len (b.drop off)).symm

theorem field_length (b : List Nat) (off len : Nat) (h : off + len ≤ b.length) :
    (field b off len).length = len := by
  have : len ≤ (b.drop off).length := by simp; omega
  simp [field, List.length_take_of_le this]

theorem slice_back (bs : List Nat) (k : Nat) (hlen : bs.length = k) (hb : allBelow bs)
    (hz : ofBytes bs = 0) : toBytes 0 k = bs := by
  simpa [hlen, hz] using toBytes_ofBytes bs hb

theorem word_slice (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 8 ≤ b.length) :
    wordBytes (ofBytes (field b off 8)) = field b off 8 := by
  exact wordBytes_ofBytes (field b off 8) (field_length b off 8 hlen) (allBelow_field b hb off 8)

theorem u32_slice (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 4 ≤ b.length) :
    toBytes (ofBytes (field b off 4)) 4 = field b off 4 := by
  simpa [field_length b off 4 hlen] using
    toBytes_ofBytes (field b off 4) (allBelow_field b hb off 4)

theorem decI64_eq_zero {n : Nat} (h : n < two64) : decI64 n = 0 ↔ n = 0 := by
  constructor
  · intro hz
    by_cases hn : n < two63
    · unfold decI64 at hz
      rw [ite_eq_left hn] at hz
      omega
    · unfold decI64 at hz
      rw [ite_eq_right hn] at hz
      simp [two63, two64] at hn h hz
      omega
  · intro hz
    simp [decI64, hz, two63]

theorem ofBytes_field_u64 (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 8 ≤ b.length) :
    ofBytes (field b off 8) < two64 := by
  have hlt := ofBytes_lt (field b off 8) (allBelow_field b hb off 8)
  have hl := field_length b off 8 hlen
  have hexp : 256 ^ 8 = two64 := by decide
  simpa [hl, hexp] using hlt

theorem encStamp_slice (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 8 ≤ b.length) :
    encStamp (decI64 (ofBytes (field b off 8))) = field b off 8 := by
  have hn := ofBytes_field_u64 b off hb hlen
  simp only [encStamp]
  rw [encI64_decI64 _ hn]
  exact word_slice b off hb hlen

theorem encOptStamp_slice (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 8 ≤ b.length) :
    encOptStamp (let na := decI64 (ofBytes (field b off 8)); if na = 0 then none else some na) =
      field b off 8 := by
  simp only
  by_cases hz : decI64 (ofBytes (field b off 8)) = 0
  · have hn := ofBytes_field_u64 b off hb hlen
    have h0 : ofBytes (field b off 8) = 0 := (decI64_eq_zero hn).mp hz
    have hlenf := field_length b off 8 hlen
    have hbytes := toBytes_ofBytes (field b off 8) (allBelow_field b hb off 8)
    rw [h0, hlenf] at hbytes
    simp [hz, encOptStamp, wordBytes]
    exact hbytes
  · simp [hz, encOptStamp, encStamp_slice b off hb hlen]

theorem split32 (b : List Nat) (h : b.length = 32) :
    b = field b 0 8 ++ (field b 8 8 ++ (field b 16 8 ++ field b 24 8)) := by
  have d0 := drop_eq_field b 0 8
  have d1 := drop_eq_field b 8 8
  have d2 := drop_eq_field b 16 8
  have d3 := drop_eq_field b 24 8
  have tail : b.drop 32 = [] := by simp [h]
  calc
    b = field b 0 8 ++ b.drop 8 := by simpa using d0
    _ = field b 0 8 ++ (field b 8 8 ++ b.drop 16) := by rw [d1]
    _ = field b 0 8 ++ (field b 8 8 ++ (field b 16 8 ++ b.drop 24)) := by rw [d2]
    _ = field b 0 8 ++ (field b 8 8 ++ (field b 16 8 ++ (field b 24 8 ++ b.drop 32))) := by rw [d3]
    _ = field b 0 8 ++ (field b 8 8 ++ (field b 16 8 ++ field b 24 8)) := by simp [tail]

theorem encKey_readKey (b : List Nat) (hlen : b.length = 32) (hb : allBelow b) :
    encKey (readKey b) = b := by
  have limb (off : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
      wordBytes ((readKey (b.drop off)).w0) = field b off 8 := by
    have hlen' : off + 8 ≤ b.length := by omega
    have hw : (readKey (b.drop off)).w0 = ofBytes (field b off 8) := by
      simp [readKey, readWord, field]
    rw [hw]
    exact word_slice b off hb hlen'
  have e0 := limb 0 (by simp)
  have e8 := limb 8 (by simp)
  have e16 := limb 16 (by simp)
  have e24 := limb 24 (by simp)
  simp only [encKey, readKey, List.drop_zero] at e0 e8 e16 e24 ⊢
  rw [e0, e8, e16, e24]
  exact (split32 b hlen).symm

theorem encOptKey_slice (b : List Nat) (hlen : b.length = 32) (hb : allBelow b) :
    encOptKey (optKey (readKey b)) = b := by
  by_cases hz : readKey b = Pubkey.zero
  · simp [optKey, hz, encOptKey]
    simpa [hz] using encKey_readKey b hlen hb
  · simp [optKey, hz, encOptKey, encKey_readKey b hlen hb]

theorem word_at (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 8 ≤ b.length) :
    wordBytes (ofBytes (field b off 8)) = field b off 8 :=
  word_slice b off hb hlen

theorem encOptU64_slice (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 8 ≤ b.length) :
    encOptU64 (let m := ofBytes (field b off 8); if m = 0 then none else some m) = field b off 8 := by
  by_cases hz : ofBytes (field b off 8) = 0
  · have hlenf := field_length b off 8 hlen
    have hbytes := toBytes_ofBytes (field b off 8) (allBelow_field b hb off 8)
    rw [hz, hlenf] at hbytes
    simp [hz, encOptU64, wordBytes]
    exact hbytes
  · simp [hz, encOptU64, word_at b off hb hlen]

theorem encOptU32_slice (b : List Nat) (off : Nat) (hb : allBelow b) (hlen : off + 4 ≤ b.length) :
    encOptU32 (let p := ofBytes (field b off 4); if p = 0 then none else some p) = field b off 4 := by
  by_cases hz : ofBytes (field b off 4) = 0
  · have hlenf := field_length b off 4 hlen
    have hbytes := toBytes_ofBytes (field b off 4) (allBelow_field b hb off 4)
    rw [hz, hlenf] at hbytes
    simp [hz, encOptU32, encU32]
    exact hbytes
  · simp [hz, encOptU32, encU32, u32_slice b off hb hlen]

theorem rebuild132 (b : List Nat) (h : b.length = 132) :
    b = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
      (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++ field b 124 8)))))) := by
  have d0 := drop_eq_field b 0 32
  have d1 := drop_eq_field b 32 8
  have d2 := drop_eq_field b 40 8
  have d3 := drop_eq_field b 48 32
  have d4 := drop_eq_field b 80 32
  have d5 := drop_eq_field b 112 8
  have d6 := drop_eq_field b 120 4
  have d7 := drop_eq_field b 124 8
  have tail : b.drop 132 = [] := by simp [h]
  calc
    b = field b 0 32 ++ b.drop 32 := by simpa using d0
    _ = field b 0 32 ++ (field b 32 8 ++ b.drop 40) := by rw [d1]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ b.drop 48)) := by rw [d2]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++ b.drop 80))) := by rw [d3]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ b.drop 112)))) := by rw [d4]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ b.drop 120))))) := by rw [d5]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++ b.drop 124)))))) := by rw [d6]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++ (field b 124 8 ++ b.drop 132))))))) := by rw [d7]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++ field b 124 8)))))) := by simp [tail]

theorem field_take (b : List Nat) (n off len : Nat) (hl : off + len ≤ n) :
    field (b.take n) off len = field b off len := by
  simp only [field]
  rw [List.drop_take]
  have hmin : min len (n - off) = len := by omega
  simp [List.take_take, hmin]

theorem rebuild172 (b : List Nat) (h : b.length = 172) :
    b = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
      (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++ (field b 124 8 ++
        (field b 132 32 ++ field b 164 8)))))))) := by
  have head := rebuild132 (b.take 132) (by simp [h])
  rw [field_take b 132 0 32 (by omega), field_take b 132 32 8 (by omega),
    field_take b 132 40 8 (by omega), field_take b 132 48 32 (by omega),
    field_take b 132 80 32 (by omega), field_take b 132 112 8 (by omega),
    field_take b 132 120 4 (by omega), field_take b 132 124 8 (by omega)] at head
  have tail := drop_eq_field b 132 32
  have last := drop_eq_field b 164 8
  have dend : b.drop 172 = [] := by simp [h]
  calc
    b = b.take 132 ++ b.drop 132 := (List.take_append_drop 132 b).symm
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++ field b 124 8)))))) ++
          b.drop 132 := by rw [head]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++ (field b 124 8 ++ b.drop 132))))))) := by
        simp [List.append_assoc]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++
            (field b 124 8 ++ (field b 132 32 ++ b.drop 164)))))))) := by rw [tail]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++
            (field b 124 8 ++ (field b 132 32 ++ (field b 164 8 ++ b.drop 172))))))))) := by rw [last]
    _ = field b 0 32 ++ (field b 32 8 ++ (field b 40 8 ++ (field b 48 32 ++
          (field b 80 32 ++ (field b 112 8 ++ (field b 120 4 ++
            (field b 124 8 ++ (field b 132 32 ++ field b 164 8)))))))) := by simp [dend]

theorem encode_fields_out (b : List Nat) (hb : allBelow b) (hlen : b.length = 132) :
    encode (decodeFields b false) = b := by
  simp only [encode, decodeFields, encIn]
  rw [encOptKey_slice (field b 0 32) (field_length b 0 32 (by omega)) (allBelow_field b hb 0 32)]
  rw [encStamp_slice b 32 hb (by omega)]
  rw [encOptStamp_slice b 40 hb (by omega)]
  rw [encKey_readKey (field b 48 32) (field_length b 48 32 (by omega)) (allBelow_field b hb 48 32)]
  rw [encOptKey_slice (field b 80 32) (field_length b 80 32 (by omega)) (allBelow_field b hb 80 32)]
  rw [word_at b 112 hb (by omega)]
  rw [encOptU32_slice b 120 hb (by omega)]
  rw [encOptU64_slice b 124 hb (by omega)]
  have hf : ¬ (false = true) := by decide
  simp [hf, encIn]
  exact (rebuild132 b hlen).symm

theorem encode_fields_in (b : List Nat) (hb : allBelow b) (hlen : b.length = 172) :
    encode (decodeFields b true) = b := by
  simp only [encode, decodeFields]
  rw [encOptKey_slice (field b 0 32) (field_length b 0 32 (by omega)) (allBelow_field b hb 0 32)]
  rw [encStamp_slice b 32 hb (by omega)]
  rw [encOptStamp_slice b 40 hb (by omega)]
  rw [encKey_readKey (field b 48 32) (field_length b 48 32 (by omega)) (allBelow_field b hb 48 32)]
  rw [encOptKey_slice (field b 80 32) (field_length b 80 32 (by omega)) (allBelow_field b hb 80 32)]
  rw [word_at b 112 hb (by omega)]
  rw [encOptU32_slice b 120 hb (by omega)]
  rw [encOptU64_slice b 124 hb (by omega)]
  simp only [if_true, encIn]
  rw [encKey_readKey (field b 132 32) (field_length b 132 32 (by omega)) (allBelow_field b hb 132 32)]
  rw [word_at b 164 hb (by omega)]
  exact (rebuild172 b hlen).symm

/-- A byte list `decode` accepts is the encoding of the term it returns. -/
theorem encode_decode (b : List Nat) (hb : allBelow b) (t : Terms)
    (h : decode b = .ok t) : encode t = b := by
  by_cases h132 : b.length = 132
  · simp [decode, h132, termsLen, inLen] at h
    split at h
    · cases h
      exact encode_fields_out b hb h132
    · cases h
  · by_cases h172 : b.length = 172
    · simp [decode, h132, h172, termsLen, inLen] at h
      split at h
      · cases h
        exact encode_fields_in b hb h172
      · cases h
    · simp [decode, h132, h172, termsLen, inLen] at h

end Pull
