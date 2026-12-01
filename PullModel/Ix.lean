/-
  Open, Create, Pull, Close and Invalidate.

  Each handler is the successful end state of the instruction, or an error and no
  state. That is Solana's per-instruction atomicity: a failing instruction does
  not keep the writes it made before the error. Events are omitted; they do not
  change accounts.

  Line references are `program/src/*.rs` at 448b96502a7a76e81ea71f01ddb4c1e4c6a7f99f.
  `Version.legacy` drops the stale word added by 8d3ee83 (the fix for issue #3),
  which is how Create behaved at 0bf2bbd.
-/
import PullModel.World

namespace Pull

def upd {α β} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem upd_same {α β} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

@[simp] theorem upd_other {α β} [DecidableEq α] (f : α → β) (a a' : α) (b : β) (h : a' ≠ a) :
    upd f a b a' = f a' := by
  simp [upd, h]

def setProfile (w : World) (k : Pubkey) (p : Option Profile) : World :=
  { w with profiles := upd w.profiles k p }

def setMandate (w : World) (k : Pubkey) (m : Option Mandate) : World :=
  { w with mandates := upd w.mandates k m }

def setToken (w : World) (k : Pubkey) (t : Option Tok) : World :=
  { w with tokens := upd w.tokens k t }

/-- `open.rs`. The profile starts at zero and is never replaced. -/
def doOpen (w : World) (authority payer : Pubkey) (signed : Pubkey → Bool) : Except PullError World :=
  if !signed authority then .error .notSigner
  else if !signed payer then .error .notSigner
  else
    let addr := profilePda authority
    if (w.profiles addr).isSome then .error .alreadyInitialized
    else .ok (setProfile w addr (some { authority, mandates := 0, stale := 0 }))

/-- `create.rs`. `fixed` refuses a signature whose stale is no longer current. -/
def doCreate (ver : Version) (w : World) (authority payer : Pubkey) (signedStale want : Nat)
    (terms : Terms) (signed : Pubkey → Bool) : Except PullError World :=
  if !signed authority then .error .notSigner
  else if !signed payer then .error .notSigner
  else if valid terms ≠ true then .error .invalidTerms
  else
    match w.profiles (profilePda authority) with
    | none => .error .invalidProfile
    | some prof =>
      if prof.authority ≠ authority then .error .invalidProfile
      else if ver = .fixed && prof.stale ≠ signedStale then .error .stale
      else if prof.mandates + 1 ≥ two64 then .error .overflow
      else
        let index := prof.mandates + 1
        if want ≠ index then .error .invalidSeeds
        else if (w.mandates (mandatePda authority index)).isSome then .error .alreadyInitialized
        else
          let w := setProfile w (profilePda authority) (some { prof with mandates := index })
          .ok (setMandate w (mandatePda authority index) (some {
            authority, payer, index, consumed := 0, win := 0, terms }))

/-- `invalidate.rs`. One number is burned, so `stale` rises every time. -/
def doInvalidate (w : World) (authority : Pubkey) (signed : Pubkey → Bool) : Except PullError World :=
  if !signed authority then .error .notSigner
  else
    match w.profiles (profilePda authority) with
    | none => .error .invalidProfile
    | some prof =>
      if prof.authority ≠ authority then .error .invalidProfile
      else if prof.mandates + 1 ≥ two64 then .error .overflow
      else
        let n := prof.mandates + 1
        .ok (setProfile w (profilePda authority) (some { prof with mandates := n, stale := n }))

def debitDelegate (t : Tok) (amount : Nat) (asDelegate : Bool) : Tok :=
  if !asDelegate then t
  else
    let left := t.delegated - amount
    { t with delegated := left, delegate := if left = 0 then none else t.delegate }

/-- SPL `TransferChecked`, fee taken out of `amount` (Token-2022). The engine
must be the delegate; a spender paying `in` must own the source. -/
def doTransfer (w : World) (fromAddr toAddr authority : Pubkey) (amount : Nat) (asEngine : Bool) :
    Except PullError World := do
  let some src := w.tokens fromAddr | throw .invalidTarget
  let some dst := w.tokens toAddr | throw .invalidTarget
  if src.mint ≠ dst.mint then throw .invalidTarget
  let some mint := w.mints src.mint | throw .invalidTarget
  if asEngine then
    if authority ≠ engine then throw .tokenMismatch
    if src.delegate ≠ some engine then throw .tokenMismatch
    if src.delegated < amount then throw .tokenFunds
  else
    if src.owner ≠ authority then throw .tokenMismatch
  if src.amount < amount then throw .tokenFunds
  let fee := feeOf mint amount
  if fee > amount then throw .overflow
  let credit := amount - fee
  if fromAddr = toAddr then
    let src' := debitDelegate { src with amount := src.amount - fee } amount asEngine
    pure (setToken w fromAddr (some src'))
  else
    if dst.amount + credit ≥ two64 then throw .overflow
    let src' := debitDelegate { src with amount := src.amount - amount } amount asEngine
    let dst' := { dst with amount := dst.amount + credit }
    pure (setToken (setToken w fromAddr (some src')) toAddr (some dst'))

structure PullIx where
  sem : Semantics
  spender : Pubkey
  mandateAddr : Pubkey
  profileAddr : Pubkey
  fromAddr : Pubkey
  mintAddr : Pubkey
  toAddr : Pubkey
  payFrom : Pubkey
  payMint : Pubkey
  payTo : Pubkey
  amount : Nat
  pay : Nat
deriving Repr

def commitPull (w : World) (addr : Pubkey) (man : Mandate) (win spent amount : Nat) : World :=
  let w := setMandate w addr (some { man with consumed := spent, win := win })
  { w with log := ⟨addr, win, amount⟩ :: w.log }

/-- The allowance check in `pull.rs`: this window's prior spend, plus `amount`, at most `max`. -/
def limitOf (sem : Semantics) (man : Mandate) (now : Int) (amount : Nat) :
    Except PullError (Nat × Nat) :=
  let win := window man.terms now
  match baseSpent sem man.win man.consumed win with
  | .error e => .error e
  | .ok already =>
    match checkedAdd already amount with
    | .error e => .error e
    | .ok spent =>
      if spent > man.terms.max then .error .limitExceeded else .ok (win, spent)

theorem limitOf_spec (sem : Semantics) (man : Mandate) (now : Int) (amount win spent : Nat)
    (h : limitOf sem man now amount = .ok (win, spent)) :
    win = window man.terms now ∧ spent ≤ man.terms.max ∧
      ∃ already, baseSpent sem man.win man.consumed win = .ok already ∧
        checkedAdd already amount = .ok spent := by
  simp [limitOf] at h
  split at h
  · cases h
  · rename_i already hbase
    split at h
    · cases h
    · rename_i spent' hadd
      split at h
      · cases h
      · cases h
        exact ⟨rfl, by omega, already, hbase, hadd⟩

/-- `pull.rs`. The limit is recorded only together with a transfer that succeeded. -/
def doPull (w : World) (ix : PullIx) (signed : Pubkey → Bool) : Except PullError World := do
  if !signed ix.spender then throw .notSigner
  if ix.amount = 0 then throw .zeroAmount
  if ix.mandateAddr = ix.profileAddr then throw .invalidProfile
  let some man := w.mandates ix.mandateAddr | throw .invalidTag
  let terms := man.terms
  if valid terms ≠ true then throw .invalidTerms
  if ix.profileAddr ≠ profilePda man.authority then throw .invalidProfile
  let some prof := w.profiles ix.profileAddr | throw .invalidProfile
  if prof.authority ≠ man.authority then throw .invalidProfile
  if man.index ≤ prof.stale then throw .stale
  if w.clock < terms.notBefore then throw .notYetValid
  if let some t := terms.notAfter then
    if w.clock ≥ t then throw .expired
  if let some s := terms.spender then
    if s ≠ ix.spender then throw .invalidSpender
  if terms.source ≠ ix.fromAddr then throw .invalidPull
  if let some d := terms.dest then
    if d ≠ ix.toAddr then throw .invalidDestination
  if let some m := terms.maxPerPull then
    if ix.amount > m then throw .limitExceeded
  let (win, spent) ← limitOf ix.sem man w.clock ix.amount
  let some src := w.tokens ix.fromAddr | throw .invalidTarget
  if src.mint ≠ ix.mintAddr || src.owner ≠ man.authority then throw .invalidTarget
  let w ← doTransfer w ix.fromAddr ix.toAddr engine ix.amount true
  match terms.inn with
  | none =>
    if ix.pay ≠ 0 then throw .invalidInstructionData
    pure (commitPull w ix.mandateAddr man win spent ix.amount)
  | some inn => do
    if inn.to ≠ ix.payTo then throw .invalidTarget
    let some recv := w.tokens ix.payTo | throw .invalidTarget
    if recv.mint ≠ ix.payMint || recv.owner ≠ man.authority then throw .invalidTarget
    let before := recv.amount
    let w ← doTransfer w ix.payFrom ix.payTo ix.spender ix.pay false
    let some recv' := w.tokens ix.payTo | throw .invalidTarget
    if recv'.amount < before then throw .notReceived
    if recv'.amount - before < inn.minAmt then throw .notReceived
    pure (commitPull w ix.mandateAddr man win spent ix.amount)

/-- `close.rs`. A stranger may close only a mandate that can no longer pull. -/
def doClose (w : World) (closer mandateAddr payer : Pubkey) (signed : Pubkey → Bool) :
    Except PullError World :=
  if !signed closer then .error .notSigner
  else
    match w.mandates mandateAddr with
    | none => .error .invalidTag
    | some man =>
      if man.payer ≠ payer then .error .invalidPayer
      else if mandateAddr = payer then .error .invalidPayer
      else if closer ≠ man.authority then
        let expired := match man.terms.notAfter with
          | some t => decide (w.clock ≥ t)
          | none => false
        let usedUp := man.terms.period.isNone && decide (man.consumed ≥ man.terms.max)
        match w.profiles (profilePda man.authority) with
        | none => .error .invalidProfile
        | some prof =>
          if prof.authority ≠ man.authority then .error .invalidProfile
          else if !expired && !usedUp && decide (man.index > prof.stale) then .error .notClosable
          else closeInto w mandateAddr payer
      else closeInto w mandateAddr payer
where
  closeInto (w : World) (mandateAddr payer : Pubkey) : Except PullError World :=
    let add := w.lamports mandateAddr
    if w.lamports payer + add ≥ two64 then .error .arithmeticOverflow
    else
      let w := setMandate w mandateAddr none
      .ok { w with lamports := fun k =>
        if k = payer then w.lamports payer + add
        else if k = mandateAddr then 0
        else w.lamports k }

def setClock (w : World) (now : Int) : World := { w with clock := now }

end Pull
