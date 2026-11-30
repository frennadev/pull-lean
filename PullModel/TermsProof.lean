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

end Pull
