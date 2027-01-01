import Host.Machine
import Web.Laws

/-!
# The choices of a page

Where a page waits, the choices that the machine accepts are exactly the ones that `Web.need` says (spec 050 FR3). For the next
work these are the ones that `State.offers` lists, so a checker that tries those neither misses a run within the scenario nor
explores an impossible one. The time of the wall clock, a random number and what garbage is taken have no list: a checker tries
the ones that its scenario names, and a theorem holds within those.

What `State.offers` lists for the work in parallel is what the standards say about it: a timer whose time has come and that no
older one holds back, and an answer of the server to a request that waits for one. And each of these choices does something.
-/

namespace Web

open Ecma Ecma.Machine Host

variable {M : Model} {P : Program}

/-- spec 014 FR3, spec 050 FR3: an operation accepts a choice exactly when `need` allows it. -/
theorem need_exact {more : StoreOps M} {assembly : AssemblyOps M} {alg : AlgId} {args : List (Value M)} {step : Nat} {σ : M.Store} {s : State M} {answer}
    (h : (environment M more assembly).op alg args step σ s = .choose answer) (ch : Choice) :
    (answer ch).isSome = (need alg args σ).allows s ch :=
  (good_op more assembly alg args).exact_ h ch

/-- spec 050 FR3: where the run waits, there is a call that says what it needs, and a choice is accepted exactly when it is that. -/
theorem choices_complete {more : StoreOps M} {assembly : AssemblyOps M} {c c₀ : Config M (environment M more assembly).toOps}
    {k : Choice → Option (Config M (environment M more assembly).toOps)} (h : step P (environment M more assembly).toOps c = .needs c₀ k) :
    ∃ (alg : AlgId) (args : List (Value M)) (σ : M.Store), ∀ ch, (k ch).isSome = (need alg args σ).allows c.host ch := by
  obtain ⟨alg, args, σ, answer, ho, hk⟩ := needs_from_op h
  exact ⟨alg, args, σ, fun ch => (hk ch).trans ((good_op more assembly alg args).exact_ ho ch)⟩

/-- spec 014 FR14 (High Resolution Time §2.1): a reading of the monotonic clock gives the time that is chosen, which isn't before the one that the clock showed, and the clock shows it from then on. Nothing else
of the page changes. So of two readings the second one never gives an earlier time. -/
theorem reading_the_clock {step : Nat} {σ σ' : M.Store} {s s' : State M} {answer} {ch : Choice} {v : Value M} (h : unsafeSharedCurrentTime step σ s = .choose answer)
    (ha : answer ch = some (v, σ', s')) : ∃ ns, ch = .now ns ∧ s.clock ≤ ns ∧ v = milliseconds ns ∧ σ' = σ ∧ s' = { s with clock := ns } := by
  simp only [unsafeSharedCurrentTime, HostAnswer.choose.injEq] at h
  subst h
  obtain ⟨hc, he⟩ := choose_valid.mp ha
  obtain ⟨ns, rfl, hn⟩ := isTimeFrom_iff.1 hc
  simp only [Prod.mk.injEq] at he
  exact ⟨ns, rfl, hn, he.1.symm, he.2.1.symm, he.2.2.symm⟩

/-- spec 014 FR14: the clock can stand still while a task runs. The answer of `Need.still` is allowed wherever the clock is read, and changes nothing. -/
theorem still_is_allowed {need : Need} {s : State M} {ch : Choice} (h : need.still s = some ch) : need.allows s ch = true := by
  cases need <;> cases h
  exact Nat.ble_eq_true_of_le (Nat.le_refl _)

namespace State

/-! ## What is offered -/

theorem not_mem_runnable {tasks : List (Task M)} {ch : Choice} (h : ∀ i, ch ≠ .nextTask i) :
    ∀ {sources : List Name} {index : Nat}, ch ∉ runnable tasks sources index
  | [], _ => by simp [runnable]
  | source :: rest, i => by
    simp only [runnable]
    split
    · simp only [List.mem_cons, not_or]; exact ⟨h i, not_mem_runnable h⟩
    · exact not_mem_runnable h

/-- No task is among the tasks of ports that may come, but by its place. -/
theorem not_mem_delivered {ch : Choice} (h : ∀ i, ch ≠ .nextTask i) : ∀ {mail : List (Letter M)} {older : List Mailbox} {index : Nat}, ch ∉ delivered older mail index
  | [], _, _ => by simp [delivered]
  | l :: ls, older, i => by
    simp only [delivered]
    split
    · simp only [List.mem_cons, not_or]; exact ⟨h i, not_mem_delivered h⟩
    · exact not_mem_delivered h

theorem not_mem_happening {ch : Choice} (h : ∀ ev, ch ≠ .userEvent ev) : ∀ {events : List (UserEvent × Nat)}, ch ∉ happening events
  | [] => by simp [happening]
  | (ev, n) :: evs => by
    simp only [happening]
    split
    · exact not_mem_happening h
    · simp only [List.mem_cons, not_or]; exact ⟨h ev, not_mem_happening h⟩

/-- A choice that is about work in parallel is offered because of a piece of it: `older` are the pieces that started before. -/
theorem mem_arriving {s : State M} {ch : Choice} : ∀ {ps older : List (Parallel M)}, ch ∈ arriving s older ps →
    ∃ before p after, ps = before ++ p :: after ∧ mayQueue p.source p.since s.tasks = true ∧
      ch ∈ goingOn s (before.reverse ++ older) p
  | [], _, h => by simp [arriving] at h
  | p :: ps, older, h => by
    simp only [arriving] at h
    split at h
    · next hq =>
      rcases List.mem_append.mp h with h | h
      · exact ⟨[], p, ps, rfl, hq, h⟩
      · obtain ⟨before, q, after, he, hq, hm⟩ := mem_arriving h
        exact ⟨p :: before, q, after, by simp [he], hq, by simpa using hm⟩
    · obtain ⟨before, q, after, he, hq, hm⟩ := mem_arriving h
      exact ⟨p :: before, q, after, by simp [he], hq, by simpa using hm⟩

/-- What is offered and is neither a task, nor the user, nor the clock, is about work in parallel. -/
theorem of_offers {s : State M} {ch : Choice} (h : ch ∈ s.offers) (h₁ : ∀ i, ch ≠ .nextTask i) (h₂ : ∀ ev, ch ≠ .userEvent ev)
    (h₃ : ∀ t, ch ≠ .now t) : ∃ before p after, s.parallel = before ++ p :: after ∧
      mayQueue p.source p.since s.tasks = true ∧ ch ∈ goingOn s before.reverse p := by
  simp only [offers, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact (not_mem_runnable h₁ h).elim
  · exact (not_mem_delivered h₁ h).elim
  · obtain ⟨before, p, after, he, hq, hm⟩ := mem_arriving h
    exact ⟨before, p, after, he, hq, by simpa using hm⟩
  · split at h
    · cases h
    · exact (not_mem_happening h₂ h).elim
  · unfold ticking at h
    split at h
    · cases h
    · simp only [List.mem_singleton] at h; exact (h₃ _ h).elim

theorem waitsFor_eq_false {ordering : Utf16} {milliseconds : Nat} : ∀ {older : List (Parallel M)},
    waitsFor ordering milliseconds older = false →
      ∀ o ∈ older, ∀ start m, o.waiting = .timer ordering start m → milliseconds < m
  | [], _, _, h => by cases h
  | p :: ps, h, o, ho => by
    intro start m hw
    unfold waitsFor at h
    split at h
    · next ordering' _ m' hp =>
      split at h
      · cases h
      · next hd =>
        cases ho with
        | head =>
          rw [hw] at hp
          cases hp
          simp only [decide_true, Bool.true_and] at hd
          exact Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq_true_of_le hle] at hd; cases hd
        | tail _ ho => exact waitsFor_eq_false h o ho start m hw
    · next hp =>
      cases ho with
      | head => exact (hp _ _ _ hw).elim
      | tail _ ho => exact waitsFor_eq_false h o ho start m hw

/-- spec 020 FR6: a timer fires only when it is one that waits, its time has come, and every timer that was set before it with the
same *orderingIdentifier* and is still waiting is longer. -/
theorem timer_is_due {s : State M} {id : Nat} (h : .timerFires id ∈ s.offers) :
    ∃ before p after ordering start milliseconds, s.parallel = before ++ p :: after ∧ p.id = id ∧
      p.waiting = .timer ordering start milliseconds ∧ due start milliseconds ≤ s.clock ∧
      ∀ o ∈ before, ∀ start' m, o.waiting = .timer ordering start' m → milliseconds < m := by
  obtain ⟨before, p, after, he, _, hm⟩ := of_offers h (by simp) (by simp) (by simp)
  unfold goingOn at hm
  split at hm
  · next ordering start milliseconds hw =>
    split at hm
    · next hd =>
      simp only [List.mem_singleton, Choice.timerFires.injEq] at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
      exact ⟨before, p, after, ordering, start, milliseconds, he, hm.symm, hw, Nat.le_of_ble_eq_true hd.1,
        fun o ho => waitsFor_eq_false hd.2 o (List.mem_reverse.mpr ho)⟩
    · cases hm
  · obtain ⟨_, _, hm⟩ := List.mem_map.mp hm; cases hm
  · simp at hm
  · simp at hm
  · simp at hm
  · split at hm <;> simp at hm

/-- spec 020 FR9: an answer arrives only for a request that waits for one, and is one that the scenario's server gives to it. -/
theorem response_is_awaited {s : State M} {id : Nat} {r : ResponseSpec} (h : .response id r ∈ s.offers) :
    ∃ p ∈ s.parallel, p.id = id ∧ ∃ method url, p.waiting = .request method url ∧ r ∈ answers method url s.server := by
  obtain ⟨before, p, after, he, _, hm⟩ := of_offers h (by simp) (by simp) (by simp)
  unfold goingOn at hm
  split at hm
  · split at hm <;> simp at hm
  · next method url hw =>
    obtain ⟨r', hr, hm⟩ := List.mem_map.mp hm
    simp only [Choice.response.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨p, by simp [he], rfl, method, url, hw, hr⟩
  · simp at hm
  · simp at hm
  · simp at hm
  · split at hm <;> simp at hm

theorem nextDue_later {clock n : Nat} : ∀ {ps : List (Parallel M)}, nextDue clock ps = some n → clock < n
  | [], h => by cases h
  | p :: ps, h => by
    unfold nextDue at h
    split at h
    · next start m _ =>
      split at h
      · exact nextDue_later h
      · next hd _ => cases h; exact Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq_true_of_le hle] at hd; cases hd
      · next hd hr =>
        have : clock < due start m := Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq_true_of_le hle] at hd; cases hd
        cases h
        split
        · exact this
        · exact nextDue_later hr
    · exact nextDue_later h

/-- spec 020 FR6: the clock only goes forward. -/
theorem clock_goes_on {s : State M} {t : Nat} (h : .now t ∈ s.offers) : s.clock < t := by
  simp only [offers, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact (not_mem_runnable (by simp) h).elim
  · exact (not_mem_delivered (by simp) h).elim
  · obtain ⟨before, p, after, _, _, hm⟩ := mem_arriving h
    unfold goingOn at hm
    split at hm
    · split at hm <;> simp at hm
    · simp at hm
    · simp at hm
    · simp at hm
    · simp at hm
    · split at hm <;> simp at hm
  · split at h
    · cases h
    · exact (not_mem_happening (by simp) h).elim
  · unfold ticking at h
    split at h
    · cases h
    · next n hn => simp only [List.mem_singleton, Choice.now.injEq] at h; exact h ▸ nextDue_later hn

end State

/-! ## What an offered choice does -/

/-- The first piece of work with a number is the only one. -/
theorem takeParallel_of_nodup {id : Nat} : ∀ {ps : List (Parallel M)}, (ps.map (·.id)).Nodup → ∀ {p}, p ∈ ps → p.id = id →
    ∃ rest, takeParallel id ps = some (p, rest)
  | q :: ps, hn, p, hp, hi => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    unfold takeParallel
    split
    · next hb =>
      cases hp with
      | head => exact ⟨ps, rfl⟩
      | tail _ hp => exact (hn.1 p hp (hi.trans (Nat.eq_of_beq_eq_true hb).symm)).elim
    · next hb =>
      cases hp with
      | head => rw [hi, Nat.beq_refl] at hb; cases hb
      | tail _ hp =>
        obtain ⟨rest, h⟩ := takeParallel_of_nodup hn.2 hp hi
        exact ⟨q :: rest, by rw [h]⟩

/-- spec 020 FR6: when a timer fires, what runs is the steps of a timer with that number whose time has come, and they queue their
task on the timer task source's queue or wherever they were started for. -/
theorem fired_timer_runs {σ : M.Store} {s : State M} (hv : s.Valid) {id : Nat} (h : .timerFires id ∈ s.offers) :
    ∃ p ∈ s.parallel, p.id = id ∧ (∃ ordering start m, p.waiting = .timer ordering start m ∧ State.due start m ≤ s.clock) ∧
      (happen σ s (.timerFires id)).1 = p.item ∧ (happen σ s (.timerFires id)).2.2.turn = .steps p.source := by
  obtain ⟨before, p, after, ordering, start, m, he, hi, hw, hd, _⟩ := State.timer_is_due h
  have hp : p ∈ s.parallel := by simp [he]
  obtain ⟨rest, ht⟩ := takeParallel_of_nodup hv.distinct hp hi
  exact ⟨p, hp, hi, ⟨ordering, start, m, hw, hd⟩, by simp only [happen, ht], by simp only [happen, ht]⟩

/-- spec 020 FR9: when an answer arrives, what runs is the steps of the request that waits for it. -/
theorem answered_request_runs {σ : M.Store} {s : State M} (hv : s.Valid) {id : Nat} {r : ResponseSpec}
    (h : .response id r ∈ s.offers) :
    ∃ p ∈ s.parallel, p.id = id ∧ (∃ method url, p.waiting = .request method url ∧ r ∈ State.answers method url s.server) ∧
      (happen σ s (.response id r)).1 = give (answer r σ).1 p.item := by
  obtain ⟨p, hp, hi, method, url, hw, hr⟩ := State.response_is_awaited h
  obtain ⟨rest, ht⟩ := takeParallel_of_nodup hv.distinct hp hi
  exact ⟨p, hp, hi, ⟨method, url, hw, hr⟩, by simp only [happen, ht]⟩

end Web
