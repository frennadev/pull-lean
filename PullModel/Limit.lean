/-
  What a window has been pulled, summed from the log `commitPull` writes.

  `Bound` says every window id on a live mandate totals at most `max`, and the
  stored window is the highest one with a non-zero total. `commitPull` preserves
  it when the new id is at least the stored one. Guarded `limitOf` enforces that.
  Upstream `limitOf` does too when the clock has not moved below an earlier pull,
  because `window` is monotone.
-/
import PullModel.Ix

namespace Pull

def Bound (w : World) : Prop :=
  ∀ addr m, w.mandates addr = some m →
    sumWindow w.log addr m.win = m.consumed ∧
    m.consumed ≤ m.terms.max ∧
    (∀ win, sumWindow w.log addr win ≤ m.terms.max) ∧
    (∀ win, 0 < sumWindow w.log addr win → win ≤ m.win)

def Anchored (w : World) : Prop :=
  ∀ addr m, w.mandates addr = some m →
    m.win = 0 ∨ ∃ t, m.terms.notBefore ≤ t ∧ t ≤ w.clock ∧ window m.terms t = m.win

theorem bound_empty : Bound World.empty := by
  intro _ _ h
  simp [World.empty] at h

theorem anchored_empty : Anchored World.empty := by
  intro _ _ h
  simp [World.empty] at h

theorem sum_skip_addr {log : List Ev} {addr addr' : Pubkey} {win win' amount : Nat}
    (h : addr' ≠ addr) :
    sumWindow (⟨addr, win, amount⟩ :: log) addr' win' = sumWindow log addr' win' := by
  refine sumWindow_cons_ne ?_
  intro hc
  exact h hc.1.symm

theorem sum_skip_win {log : List Ev} {addr : Pubkey} {win win' amount : Nat}
    (h : win' ≠ win) :
    sumWindow (⟨addr, win, amount⟩ :: log) addr win' = sumWindow log addr win' := by
  refine sumWindow_cons_ne ?_
  intro hc
  exact h hc.2.symm

theorem baseSpent_upstream (recorded consumed window : Nat) :
    baseSpent .upstream recorded consumed window =
      .ok (if window = recorded then consumed else 0) := by
  simp [baseSpent]

theorem upstream_window_ge (man : Mandate) (now : Int)
    (hanch : man.win = 0 ∨
      ∃ t, man.terms.notBefore ≤ t ∧ t ≤ now ∧ window man.terms t = man.win) :
    man.win ≤ window man.terms now := by
  cases hanch with
  | inl h =>
    have : window man.terms now ≥ 0 := Nat.zero_le _
    omega
  | inr h =>
    obtain ⟨t, ht0, ht1, htw⟩ := h
    have := window_mono man.terms t now ht0 ht1
    omega

theorem limitOf_upstream_forward (man : Mandate) (now : Int) (amount win spent : Nat)
    (hanch : man.win = 0 ∨
      ∃ t, man.terms.notBefore ≤ t ∧ t ≤ now ∧ window man.terms t = man.win)
    (h : limitOf .upstream man now amount = .ok (win, spent)) :
    man.win ≤ win ∧ spent ≤ man.terms.max ∧
      spent = (if win = man.win then man.consumed else 0) + amount ∧ spent < two64 := by
  obtain ⟨hw, hle, already, hbase, hadd⟩ := limitOf_spec _ _ _ _ _ _ h
  have hge := upstream_window_ge man now hanch
  have hge' : man.win ≤ win := by simpa [hw] using hge
  rw [baseSpent_upstream] at hbase
  cases hbase
  obtain ⟨heq, hlt⟩ := checkedAdd_spec _ _ _ hadd
  refine ⟨hge', hle, ?_, hlt⟩
  -- `already` is the `if`, including when the window moved forward.
  by_cases heqW : win = man.win
  · simp [heqW] at heq
    simp [heqW, heq]
  · have hgt : man.win < win := by omega
    simp [heqW] at heq
    simp [heqW, heq]

theorem limitOf_guarded_forward (man : Mandate) (now : Int) (amount win spent : Nat)
    (h : limitOf .guarded man now amount = .ok (win, spent)) :
    man.win ≤ win ∧ spent ≤ man.terms.max ∧
      spent = (if win = man.win then man.consumed else 0) + amount ∧ spent < two64 := by
  obtain ⟨hw, hle, already, hbase, hadd⟩ := limitOf_spec _ _ _ _ _ _ h
  have hge := guarded_forward hbase
  rw [hw] at hge ⊢
  simp [baseSpent] at hbase
  split at hbase
  · cases hbase
  · rename_i hlt
    split at hbase
    · cases hbase
      obtain ⟨heq, hlt64⟩ := checkedAdd_spec _ _ _ hadd
      simp [heq]
      omega
    · cases hbase
      obtain ⟨heq, hlt64⟩ := checkedAdd_spec _ _ _ hadd
      have hne : window man.terms now ≠ man.win := by omega
      simp [hne] at heq
      simp [hne, heq]
      omega

theorem commit_bound (w : World) (addr : Pubkey) (man : Mandate) (win spent amount : Nat)
    (hb : Bound w) (hm : w.mandates addr = some man)
    (hge : man.win ≤ win) (hle : spent ≤ man.terms.max)
    (heq : spent = (if win = man.win then man.consumed else 0) + amount) :
    Bound (commitPull w addr man win spent amount) := by
  have hman := hb addr man hm
  obtain ⟨hsum, _hcons, hall, hhigh⟩ := hman
  intro addr' m' hm'
  by_cases hsame : addr' = addr
  · rw [hsame] at hm' ⊢
    have hhere : (commitPull w addr man win spent amount).mandates addr =
        some { man with consumed := spent, win := win } := by
      simp [commitPull, setMandate]
    rw [hhere] at hm'
    cases hm'
    have hlog : (commitPull w addr man win spent amount).log =
        (⟨addr, win, amount⟩ : Ev) :: w.log := by
      unfold commitPull
      rfl
    refine ⟨?_, hle, ?_, ?_⟩
    · rw [hlog]
      have hs := sumWindow_cons_eq w.log addr win amount
      by_cases hwin : win = man.win
      · rw [hwin, hsum] at hs
        simpa [Nat.add_comm, hwin, heq] using hs
      · have hzero : sumWindow w.log addr win = 0 := by
          have hnot : ¬ 0 < sumWindow w.log addr win := by
            intro hlt
            exact absurd (hhigh win hlt) (by omega)
          omega
        rw [hzero] at hs
        simpa [hwin, heq] using hs
    · intro win'
      rw [hlog]
      by_cases hthis : win' = win
      · rw [hthis]
        have hs := sumWindow_cons_eq w.log addr win amount
        by_cases hwin : win = man.win
        · have hspent : spent = man.consumed + amount := by simpa [hwin] using heq
          rw [hwin] at hs ⊢
          rw [hsum] at hs
          rw [hs, Nat.add_comm, ← hspent]
          exact hle
        · have hzero : sumWindow w.log addr win = 0 := by
            have hnot : ¬ 0 < sumWindow w.log addr win := by
              intro hlt
              have := hhigh win hlt
              omega
            omega
          rw [hzero] at hs
          have hspent : spent = amount := by simpa [hwin] using heq
          rw [hs, Nat.add_zero, ← hspent]
          exact hle
      · have hsk := sum_skip_win (log := w.log) (addr := addr) (win := win) (win' := win')
          (amount := amount) (by omega)
        rw [hsk]
        exact hall win'
    · intro win' hpos
      rw [hlog] at hpos
      by_cases hthis : win' = win
      · rw [hthis]
        simp
      · have hsk := sum_skip_win (log := w.log) (addr := addr) (win := win) (win' := win')
          (amount := amount) (by omega)
        have hpos' : 0 < sumWindow w.log addr win' := by rw [← hsk]; exact hpos
        exact Nat.le_trans (hhigh win' hpos') hge
  · have hthere : (commitPull w addr man win spent amount).mandates addr' = w.mandates addr' := by
      simp [commitPull, setMandate, upd, hsame]
    have hlog' : (commitPull w addr man win spent amount).log =
        (⟨addr, win, amount⟩ : Ev) :: w.log := by
      unfold commitPull
      rfl
    rw [hthere] at hm'
    rw [hlog'] at *
    have hold := hb addr' m' hm'
    obtain ⟨hsum', hcons', hall', hhigh'⟩ := hold
    refine ⟨?_, hcons', ?_, ?_⟩
    · rw [sum_skip_addr (log := w.log) (h := hsame)]
      exact hsum'
    · intro win'
      rw [sum_skip_addr (log := w.log) (h := hsame)]
      exact hall' win'
    · intro win' hpos
      have hpos' : 0 < sumWindow w.log addr' win' := by
        rw [sum_skip_addr (log := w.log) (h := hsame)] at hpos
        exact hpos
      exact hhigh' win' hpos'

theorem fresh_bound (w : World) (addr : Pubkey) (man : Mandate)
    (hb : Bound w) (hempty : w.mandates addr = none)
    (hlog : ∀ win, sumWindow w.log addr win = 0)
    (hzero : man.consumed = 0) (hwin : man.win = 0) (hmax : 0 ≤ man.terms.max) :
    Bound (setMandate w addr (some man)) := by
  intro addr' m hm
  simp [setMandate, upd] at hm
  by_cases hsame : addr' = addr
  · subst hsame
    simp [setMandate, hempty] at hm
    cases hm
    simp [setMandate, hzero, hwin, hmax, hlog]
  · simp [hsame] at hm
    exact hb addr' m hm

def bookPull (sem : Semantics) (w : World) (addr : Pubkey) (amount : Nat) : Except PullError World :=
  match w.mandates addr with
  | none => .error .invalidTag
  | some man =>
    match limitOf sem man w.clock amount with
    | .error e => .error e
    | .ok (win, spent) => .ok (commitPull w addr man win spent amount)

theorem bookPull_guarded (w w' : World) (addr : Pubkey) (amount : Nat)
    (hb : Bound w) (h : bookPull .guarded w addr amount = .ok w') : Bound w' := by
  cases hm : w.mandates addr with
  | none => simp [bookPull, hm] at h
  | some man =>
    cases hlim : limitOf .guarded man w.clock amount with
    | error e => simp [bookPull, hm, hlim] at h
    | ok pair =>
      rcases pair with ⟨win, spent⟩
      simp [bookPull, hm, hlim] at h
      cases h
      obtain ⟨hge, hle, heq, _⟩ := limitOf_guarded_forward man w.clock amount win spent hlim
      exact commit_bound w addr man win spent amount hb hm hge hle heq

theorem bookPull_upstream (w w' : World) (addr : Pubkey) (amount : Nat)
    (hb : Bound w) (ha : Anchored w)
    (h : bookPull .upstream w addr amount = .ok w') : Bound w' := by
  cases hm : w.mandates addr with
  | none => simp [bookPull, hm] at h
  | some man =>
    have hanch : man.win = 0 ∨
        ∃ t, man.terms.notBefore ≤ t ∧ t ≤ w.clock ∧ window man.terms t = man.win :=
      ha addr man hm
    cases hlim : limitOf .upstream man w.clock amount with
    | error e => simp [bookPull, hm, hlim] at h
    | ok pair =>
      rcases pair with ⟨win, spent⟩
      simp [bookPull, hm, hlim] at h
      cases h
      obtain ⟨hge, hle, heq, _⟩ :=
        limitOf_upstream_forward man w.clock amount win spent hanch hlim
      exact commit_bound w addr man win spent amount hb hm hge hle heq

theorem bound_setClock (w : World) (n : Int) (hb : Bound w) : Bound (setClock w n) := by
  intro addr m hm
  exact hb addr m (by simpa [setClock] using hm)

theorem anchored_setClock (w : World) (n : Int) (ha : Anchored w) (h : w.clock ≤ n) :
    Anchored (setClock w n) := by
  intro addr m hm
  have hm' : w.mandates addr = some m := by simpa [setClock] using hm
  cases ha addr m hm' with
  | inl p => exact Or.inl p
  | inr p =>
    obtain ⟨t, ht0, ht1, htw⟩ := p
    exact Or.inr ⟨t, ht0, Int.le_trans ht1 h, htw⟩

/-- Guarded pulls, with the clock free to move either way. -/
inductive GStep where
  | pull (addr : Pubkey) (amount : Nat)
  | tick (now : Int)

def gRun (w : World) : List GStep → Except PullError World
  | [] => .ok w
  | .tick n :: rest => gRun (setClock w n) rest
  | .pull addr amount :: rest =>
    match bookPull .guarded w addr amount with
    | .error e => .error e
    | .ok w' => gRun w' rest

/-- Upstream pulls. A tick earlier than the clock is refused, so time does not go backwards. -/
def uRun (w : World) : List GStep → Except PullError World
  | [] => .ok w
  | .tick n :: rest =>
    if n < w.clock then .error .clockRegressed else uRun (setClock w n) rest
  | .pull addr amount :: rest =>
    match bookPull .upstream w addr amount with
    | .error e => .error e
    | .ok w' => uRun w' rest

theorem gRun_bound (w w' : World) (steps : List GStep) (hb : Bound w)
    (h : gRun w steps = .ok w') : Bound w' := by
  induction steps generalizing w w' with
  | nil =>
    simp [gRun] at h
    cases h
    exact hb
  | cons s rest ih =>
    cases s with
    | tick n =>
      simp [gRun] at h
      exact ih (setClock w n) w' (bound_setClock w n hb) h
    | pull addr amount =>
      simp [gRun] at h
      cases hp : bookPull .guarded w addr amount with
      | error e => simp [hp] at h
      | ok w1 =>
        simp [hp] at h
        exact ih w1 w' (bookPull_guarded w w1 addr amount hb hp) h

theorem anchored_book_upstream (w : World) (addr : Pubkey) (amount : Nat) (w' : World)
    (ha : Anchored w) (h : bookPull .upstream w addr amount = .ok w') : Anchored w' := by
  cases hm : w.mandates addr with
  | none => simp [bookPull, hm] at h
  | some man =>
    cases hlim : limitOf .upstream man w.clock amount with
    | error e => simp [bookPull, hm, hlim] at h
    | ok pair =>
      rcases pair with ⟨win, spent⟩
      simp [bookPull, hm, hlim] at h
      cases h
      intro addr' m hm'
      by_cases hsame : addr' = addr
      · rw [hsame] at hm'
        have hhere : (commitPull w addr man win spent amount).mandates addr =
            some { man with consumed := spent, win := win } := by
          simp [commitPull, setMandate]
        rw [hhere] at hm'
        cases hm'
        have hw : win = window man.terms w.clock := (limitOf_spec _ _ _ _ _ _ hlim).1
        by_cases hopen : man.terms.notBefore ≤ w.clock
        · exact Or.inr ⟨w.clock, hopen, Int.le_refl _, hw.symm⟩
        · have hlt : w.clock < man.terms.notBefore := by omega
          have hzero : window man.terms w.clock = 0 := by
            cases hp : man.terms.period with
            | none => simp [window, hp]
            | some s =>
              by_cases hs : s = 0
              · simp [window, hp, hs]
              · simp [window, hp, hs, hlt]
          exact Or.inl (by
            show win = 0
            rw [hw, hzero])
      · have hthere : (commitPull w addr man win spent amount).mandates addr' =
            w.mandates addr' := by simp [commitPull, setMandate, upd, hsame]
        rw [hthere] at hm'
        exact ha addr' m hm'

theorem uRun_bound (w w' : World) (steps : List GStep) (hb : Bound w) (ha : Anchored w)
    (h : uRun w steps = .ok w') : Bound w' := by
  induction steps generalizing w w' with
  | nil =>
    simp [uRun] at h
    cases h
    exact hb
  | cons s rest ih =>
    cases s with
    | tick n =>
      simp [uRun] at h
      split at h
      · cases h
      · exact ih (setClock w n) w' (bound_setClock w n hb)
          (anchored_setClock w n ha (by omega)) h
    | pull addr amount =>
      simp [uRun] at h
      cases hp : bookPull .upstream w addr amount with
      | error e => simp [hp] at h
      | ok w1 =>
        simp [hp] at h
        exact ih w1 w' (bookPull_upstream w w1 addr amount hb ha hp)
          (anchored_book_upstream w addr amount w1 ha hp) h

end Pull
