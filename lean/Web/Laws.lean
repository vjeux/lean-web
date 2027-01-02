import Web.Ops

/-!
# The laws of a page

`Web.hostLaws` proves of `Web.environment` what spec 014 FR2 asks of every environment: ECMA-262's requirements on hosts, and
that the ledger only grows. Each operation is shown to be `Good` once; the laws follow for every call the machine makes.

HTML gives steps for HostEnqueuePromiseJob, HostMakeJobCallback and HostCallJobCallback, so those are algorithms of a page's
program. What ECMA-262 asks of them is about HTML's text then, and not about an operation here.
-/

namespace Web

open Ecma Host

variable {M : Model}

/-- No two pieces of work in parallel have the same number, and each number was made. -/
def Numbered (s : State M) : Prop := (s.parallel.map (·.id)).Nodup ∧ ∀ p ∈ s.parallel, p.id < s.made

theorem Numbered.of_valid {s : State M} (hv : s.Valid) : Numbered s := ⟨hv.distinct, hv.made⟩

/-- Numbers may be made, and the work in parallel is the same. -/
theorem Numbered.same {s s' : State M} (hv : s.Valid) (hp : s'.parallel = s.parallel) (hm : s.made ≤ s'.made) : Numbered s' :=
  ⟨hp ▸ hv.distinct, fun p h => Nat.lt_of_lt_of_le (hv.made p (hp ▸ h)) hm⟩

/-- What an operation may do to the state. -/
structure Keeps (s s' : State M) : Prop where
  grows : s.ledger.Grows s'.ledger
  valid : s.Valid → s'.Valid
  fifo  : s'.jobs = s.jobs ∨ (∃ job, s'.jobs = s.jobs ++ [job]) ∨ ∃ job, s.jobs = job :: s'.jobs

theorem Keeps.refl (s : State M) : Keeps s s := ⟨.refl _, id, .inl rfl⟩

/-- One change after another that leaves the queue of microtasks as it is. -/
theorem Keeps.trans_same {s t u : State M} (h₁ : Keeps s t) (h₂ : Keeps t u) (hj : t.microtasks = s.microtasks)
    (hj' : u.microtasks = t.microtasks := by rfl) : Keeps s u :=
  ⟨h₁.grows.trans h₂.grows, fun hv => h₂.valid (h₁.valid hv), .inl (by simp only [State.jobs, hj', hj])⟩

/-- The state changes and the queue of microtasks does not. A cause that is remembered then was remembered before, or is the one
that runs. Work in parallel is the same as before, some of it, or all of it and one more with a new number. -/
theorem Keeps.of {s s' : State M} (hg : s.ledger.Grows s'.ledger) (hl : s.Valid → s'.ledger.WF)
    (hw : ∀ c ∈ s'.waiting, c ∈ s.waiting ∨ c = s.ledger.current) (hj : s'.microtasks = s.microtasks)
    (hn : s.Valid → Numbered s' := by exact fun hv => .same hv rfl (Nat.le_refl _)) : Keeps s s' where
  grows := hg
  valid hv := ⟨hl hv, fun c hc => by
    rcases hw c hc with h | rfl
    · exact Nat.lt_of_lt_of_le (hv.waiting c h) hg.next
    · exact Nat.lt_of_lt_of_le hv.ledger.current hg.next, (hn hv).1, (hn hv).2⟩
  fifo := .inl (by simp only [State.jobs, hj])

/-- What every operation of a page does and does not do. Where it asks for a choice, `need` says for which. -/
structure Good (f : Op M (State M)) (need : M.Store → Need := fun _ => .work) : Prop where
  keeps  : ∀ {step σ s s'}, Leads s' (f step σ s) → Keeps s s'
  event  : ∀ {step σ s answer}, f step σ s = .choose answer → ∀ {ev v σ' s'},
    answer (.userEvent ev) = some (v, σ', s') → s'.ledger = s.ledger.begin (.userEvent ev) []
  /-- a choice is allowed exactly when it is what the run needs -/
  exact_ : ∀ {step σ s answer}, f step σ s = .choose answer → ∀ ch, (answer ch).isSome = (need σ).allows s ch

/-- An operation that answers with a value, or stops. -/
theorem Good.value {f : Op M (State M)} {need : M.Store → Need}
    (h : ∀ step σ s, (∃ why, f step σ s = .stop why) ∨ ∃ v σ' s', f step σ s = .value v σ' s' ∧ Keeps s s') : Good f need where
  keeps {step σ s s'} hl := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, hk⟩ <;> rw [h] at hl
    · exact hl.elim
    · cases hl; exact hk
  event {step σ s answer} hf := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _⟩ <;> rw [h] at hf <;> cases hf
  exact_ {step σ s answer} hf := by
    rcases h step σ s with ⟨why, h⟩ | ⟨v, σ', t, h, _⟩ <;> rw [h] at hf <;> cases hf

/-- An operation that never changes the state. -/
theorem Good.same {f : Op M (State M)} {need : M.Store → Need}
    (h : ∀ step σ s, (∃ why, f step σ s = .stop why) ∨ ∃ v σ', f step σ s = .value v σ' s) : Good f need :=
  .value fun step σ s => (h step σ s).imp id fun ⟨v, σ', h⟩ => ⟨v, σ', s, h, .refl s⟩

theorem Good.pure {need : M.Store → Need} (v : Value M) : Good (Op.pure v) need := .same fun _ σ _ => .inr ⟨v, σ, rfl⟩

theorem Good.unsupported {need : M.Store → Need} (what : Name) : Good (M := M) (Op.unsupported what) need :=
  .same fun _ _ _ => .inl ⟨_, rfl⟩

theorem Good.list {need : M.Store → Need} (vs : List (Value M)) : Good (Op.list vs) need := .same fun _ _ _ => .inr ⟨_, _, rfl⟩

theorem Good.wrong {need : M.Store → Need} (op why : Name) : Good (M := M) (wrong op why) need :=
  .same fun _ _ _ => .inl ⟨_, rfl⟩

/-! ## What waits -/

theorem takeTask_cause {source : Name} {ts rest : List (Task M)} {t : Task M} (h : takeTask source ts = some (t, rest)) :
    t ∈ ts ∧ ∀ u ∈ rest, u ∈ ts := by
  induction ts generalizing rest with
  | nil => simp [takeTask] at h
  | cons a ts ih =>
    simp only [takeTask] at h
    split at h
    · cases h; exact ⟨.head _, fun _ h => .tail _ h⟩
    · split at h
      · next hr =>
        cases h
        obtain ⟨h₁, h₂⟩ := ih hr
        refine ⟨.tail _ h₁, fun u hu => ?_⟩
        cases hu with
        | head => exact .head _
        | tail _ hu => exact .tail _ (h₂ u hu)
      · cases h

theorem takeLetter_cause {n : Nat} {ls rest : List (Letter M)} {l : Letter M} (h : takeLetter n ls = some (l, rest)) :
    l ∈ ls ∧ ∀ k ∈ rest, k ∈ ls := by
  induction ls generalizing n rest with
  | nil => cases n <;> simp [takeLetter] at h
  | cons a ls ih =>
    cases n with
    | zero => simp only [takeLetter] at h; cases h; exact ⟨.head _, fun _ h => .tail _ h⟩
    | succ n =>
      simp only [takeLetter] at h
      split at h
      · next hr =>
        cases h
        obtain ⟨h₁, h₂⟩ := ih hr
        refine ⟨.tail _ h₁, fun k hk => ?_⟩
        cases hk with
        | head => exact .head _
        | tail _ hk => exact .tail _ (h₂ k hk)
      · cases h

theorem takeParallel_cause {id : Nat} {ps rest : List (Parallel M)} {p : Parallel M}
    (h : takeParallel id ps = some (p, rest)) : p ∈ ps ∧ ∀ q ∈ rest, q ∈ ps := by
  induction ps generalizing rest with
  | nil => simp [takeParallel] at h
  | cons a ps ih =>
    simp only [takeParallel] at h
    split at h
    · cases h; exact ⟨.head _, fun _ h => .tail _ h⟩
    · split at h
      · next hr =>
        cases h
        obtain ⟨h₁, h₂⟩ := ih hr
        refine ⟨.tail _ h₁, fun u hu => ?_⟩
        cases hu with
        | head => exact .head _
        | tail _ hu => exact .tail _ (h₂ u hu)
      · cases h

namespace State

theorem mem_waiting {s : State M} {c : CauseId} : c ∈ s.waiting ↔ ((∃ t ∈ s.tasks, t.cause = c) ∨ ∃ l ∈ s.mail, l.cause = c) ∨
    (∃ t ∈ s.microtasks, t.cause = c) ∨ (∃ p ∈ s.parallel, p.cause = c) ∨ c ∈ s.returning ∨ s.resume = some c := by
  simp [waiting, or_assoc]

/-- Steps in parallel go on: what they remember is remembered before, and the others stay. -/
theorem waiting_of_take {s : State M} {id : Nat} {p : Parallel M} {rest : List (Parallel M)}
    (h : takeParallel id s.parallel = some (p, rest)) {turn : Turn} {ledger : Ledger} :
    p.cause ∈ s.waiting ∧ ∀ c ∈ ({ s with parallel := rest, turn, ledger } : State M).waiting, c ∈ s.waiting := by
  obtain ⟨hp, hsub⟩ := takeParallel_cause h
  refine ⟨mem_waiting.mpr (.inr (.inr (.inl ⟨p, hp, rfl⟩))), fun c hc => ?_⟩
  rw [mem_waiting] at hc ⊢
  rcases hc with h | h | ⟨q, hq, h⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨q, hsub q hq, h⟩))
  · exact .inr (.inr (.inr h))

end State

/-- The steps with a number are taken, and the others keep theirs. -/
theorem take_sublist {id : Nat} : ∀ {ps rest : List (Parallel M)} {p : Parallel M},
    takeParallel id ps = some (p, rest) → rest.Sublist ps
  | [], _, _, h => by simp [takeParallel] at h
  | a :: ps, rest, p, h => by
    simp only [takeParallel] at h
    split at h
    · cases h; exact List.sublist_cons_self a ps
    · split at h
      · next hr => cases h; exact (take_sublist hr).cons_cons a
      · cases h

theorem numbered_of_take {s : State M} (hv : s.Valid) {id : Nat} {p : Parallel M} {rest : List (Parallel M)}
    (h : takeParallel id s.parallel = some (p, rest)) {turn : Turn} {ledger : Ledger} :
    Numbered ({ s with parallel := rest, turn, ledger } : State M) :=
  ⟨((take_sublist h).map _).nodup hv.distinct, fun q hq => hv.made q ((take_sublist h).subset hq)⟩

/-- A new cause that follows from one that is remembered. -/
theorem wf_begin {s : State M} (hv : s.Valid) (origin : Origin) {c : CauseId} (hc : c ∈ s.waiting) :
    (s.ledger.begin origin [c]).WF :=
  hv.ledger.begin origin (by simpa using hv.waiting c hc)

/-! ## The queues -/


theorem keeps_queue (s : State M) (source : Name) (item : Value M) : Keeps s (s.queue source item) := by
  refine .of (.refl _) (·.ledger) (fun c hc => ?_) rfl (fun hv => .same hv rfl (Nat.le_succ _))
  simp only [State.mem_waiting, State.queue, List.mem_append, List.mem_singleton] at hc ⊢
  rcases hc with (⟨t, ht | rfl, h⟩ | h) | h
  · exact .inl (.inl (.inl ⟨t, ht, h⟩))
  · exact .inr h.symm
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)

theorem keeps_first (s : State M) (source : Name) (item : Value M) (turn : Turn) : Keeps s (s.first source item turn) := by
  refine .of (.refl _) (·.ledger) (fun c hc => ?_) rfl (fun hv => .same hv rfl (Nat.le_succ _))
  simp only [State.mem_waiting, State.first, List.mem_cons] at hc ⊢
  rcases hc with (⟨t, rfl | ht, h⟩ | h) | h
  · exact .inr h.symm
  · exact .inl (.inl (.inl ⟨t, ht, h⟩))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)

/-- One more task in a port message queue. -/
theorem keeps_letter (s : State M) (box : Mailbox) (task : Value M) :
    Keeps s { s with mail := s.mail ++ [{ item := task, cause := s.ledger.current, box, made := s.made }], made := s.made + 1 } := by
  refine .of (.refl _) (·.ledger) (fun c hc => ?_) rfl (fun hv => .same hv rfl (Nat.le_succ _))
  simp only [State.mem_waiting, List.mem_append, List.mem_singleton] at hc ⊢
  rcases hc with (h | ⟨l, hl | rfl, h⟩) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr ⟨l, hl, h⟩))
  · exact .inr h.symm
  · exact .inl (.inr h)

/-- A task of a port is taken from its queue, and its cause goes on. -/
theorem keeps_taken {s : State M} {n : Nat} {l : Letter M} {mail : List (Letter M)} (h : takeLetter n s.mail = some (l, mail)) :
    Keeps s { s with mail, ledger := s.ledger.enter l.cause } := by
  obtain ⟨hl, hsub⟩ := takeLetter_cause h
  refine .of (s.ledger.grows_enter _) (fun hv => hv.ledger.enter (hv.waiting _ (State.mem_waiting.mpr (.inl (.inr ⟨l, hl, rfl⟩))))) (fun c hc => .inl ?_) rfl
  simp only [State.mem_waiting] at hc ⊢
  exact hc.imp (fun h => h.imp id fun ⟨k, hk, h⟩ => ⟨k, hsub k hk, h⟩) id

/-- One more piece of work in parallel, with a number that no other has. -/
theorem keeps_more {s : State M} {p : Parallel M} {turn : Turn} (hc : p.cause = s.ledger.current)
    (hid : s.Valid → p.id ∉ s.parallel.map (·.id) ∧ p.id ≤ s.made) :
    Keeps s { s with parallel := s.parallel ++ [p], made := s.made + 1, turn } := by
  refine .of (.refl _) (·.ledger) (fun c hc => ?_) rfl (fun hv => ⟨?_, ?_⟩)
  rotate_left
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨hv.distinct, by simp, fun a ha b hb => ?_⟩
    obtain rfl := List.mem_singleton.mp hb
    exact fun h => (hid hv).1 (h ▸ ha)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Nat.lt_succ_of_lt (hv.made p hp)
    · obtain rfl := List.mem_singleton.mp hp
      exact Nat.lt_succ_of_le (hid hv).2
  simp only [State.mem_waiting, List.mem_append, List.mem_singleton] at hc ⊢
  rcases hc with h | h | ⟨p, hp | rfl, h⟩ | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl ⟨p, hp, h⟩)))
  · exact .inr (h ▸ hc)
  · exact .inl (.inr (.inr (.inr h)))

/-- The number of the next piece of work is a new one. -/
theorem made_is_new (s : State M) (hv : s.Valid) : s.made ∉ s.parallel.map (·.id) ∧ s.made ≤ s.made :=
  ⟨fun h => by obtain ⟨p, hp, h⟩ := List.mem_map.mp h; exact Nat.lt_irrefl _ (h ▸ hv.made p hp), Nat.le_refl _⟩

theorem keeps_start (s : State M) (source : Name) (waiting : Waiting) (steps : Value M) : Keeps s (s.start source waiting steps) :=
  keeps_more rfl (made_is_new s)

theorem keeps_later (s : State M) (source : Name) (since : Nat) (last : Option Nat) (item : Value M) :
    Keeps s (s.later source since last item) :=
  keeps_more rfl (made_is_new s)

/-! ## What happens next -/

theorem happen_keeps {σ : M.Store} {s s' : State M} {ch : Choice} {v : Value M} {σ' : M.Store}
    (h : happen σ s ch = (v, σ', s')) : Keeps s s' := by
  cases ch with
  | nextTask i =>
    simp only [happen] at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .of (.refl _) (·.ledger) (fun _ h => .inl h) rfl
    · split at h
      · next l mail hl =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        exact (keeps_taken hl).trans_same (keeps_first _ _ _ _) rfl
      · simp only [Prod.mk.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        exact .refl s
  | timerFires id =>
    simp only [happen] at h
    split at h
    · next p parallel hp =>
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .of (s.ledger.grows_begin _ _)
        (fun hv => wf_begin hv _ (State.waiting_of_take hp (turn := s.turn) (ledger := s.ledger)).1)
        (fun c hc => .inl ((State.waiting_of_take hp).2 c hc)) rfl (fun hv => numbered_of_take hv hp)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .refl s
  | response id r =>
    simp only [happen] at h
    split at h
    · next p parallel hp =>
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .of (s.ledger.grows_begin _ _)
        (fun hv => wf_begin hv _ (State.waiting_of_take hp (turn := s.turn) (ledger := s.ledger)).1)
        (fun c hc => .inl ((State.waiting_of_take hp).2 c hc)) rfl (fun hv => numbered_of_take hv hp)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .refl s
  | goesOn id =>
    simp only [happen] at h
    split at h
    · next p parallel hp =>
      have hw := (State.waiting_of_take hp (turn := s.turn) (ledger := s.ledger)).1
      have went : ∀ turn, Keeps s { s with parallel, turn, ledger := s.ledger.enter p.cause } := fun _ =>
        .of (s.ledger.grows_enter _) (fun hv => hv.ledger.enter (hv.waiting _ hw))
          (fun c hc => .inl ((State.waiting_of_take hp).2 c hc)) rfl (fun hv => numbered_of_take hv hp)
      split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h)
      · exact (went s.turn).trans_same (keeps_first _ _ _ _) rfl
      · exact went _
    · simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .refl s
  | userEvent ev =>
    simp only [happen, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact .of (s.ledger.grows_begin _ _) (fun hv => hv.ledger.begin _ (by simp)) (fun _ h => .inl h) rfl
  | now t =>
    simp only [happen, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact .of (.refl _) (·.ledger) (fun _ h => .inl h) rfl
  | _ =>
    simp only [happen, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact .refl s

theorem good_nextWork : Good (M := M) nextWork where
  keeps {step σ s s'} hl := by
    unfold nextWork at hl
    split at hl
    · obtain ⟨ch, v, σ', h⟩ := hl
      exact happen_keeps (choose_valid.mp h).2
    · exact hl.elim
  event {step σ s answer} hf ev v σ' s' h := by
    unfold nextWork at hf
    split at hf
    · simp only [HostAnswer.choose.injEq] at hf
      subst hf
      have := (choose_valid.mp h).2
      simp only [happen, Prod.mk.injEq] at this
      obtain ⟨_, _, rfl⟩ := this
      rfl
    · cases hf
  exact_ {step σ s answer} hf ch := by
    unfold nextWork at hf
    split at hf
    · simp only [HostAnswer.choose.injEq] at hf
      subst hf
      show _ = decide (ch ∈ s.offers)
      unfold Host.choose
      cases h : decide (ch ∈ s.offers) <;> simp only [h] <;> rfl
    · cases hf

/-! ## The task queues -/

theorem good_theChosenTaskQueue : Good (M := M) theChosenTaskQueue := .same fun _ _ s => by
  unfold theChosenTaskQueue
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem good_takeTheFirstRunnableTask (source : Name) : Good (M := M) (takeTheFirstRunnableTask source) :=
  .value fun _ _ s => by
    unfold takeTheFirstRunnableTask
    split
    · next t tasks _ ht =>
      obtain ⟨hmem, hsub⟩ := takeTask_cause ht
      refine .inr ⟨_, _, _, rfl, .of (s.ledger.grows_begin _ _)
        (fun hv => wf_begin hv _ (State.mem_waiting.mpr (.inl (.inl ⟨t, hmem, rfl⟩)))) (fun c hc => .inl ?_) rfl⟩
      simp only [State.mem_waiting] at hc ⊢
      exact hc.imp (fun h => h.imp (fun ⟨u, hu, h⟩ => ⟨u, hsub u hu, h⟩) id) id
    · exact .inl ⟨_, rfl⟩

theorem good_appendToTaskQueue (source : Name) (task : Value M) : Good (appendToTaskQueue source task) :=
  .value fun _ _ s => by
    unfold appendToTaskQueue
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, _, rfl, keeps_queue _ _ _⟩
    · split
      · exact .inr ⟨_, _, _, rfl, keeps_first _ _ _ _⟩
      · exact .inl ⟨_, rfl⟩
    · split
      · exact .inr ⟨_, _, _, rfl, keeps_later _ _ _ _ _⟩
      · exact .inl ⟨_, rfl⟩
    · split
      · exact .inr ⟨_, _, _, rfl, keeps_first _ _ _ _⟩
      · exact .inr ⟨_, _, _, rfl, keeps_later _ _ _ _ _⟩
    · exact .inl ⟨_, rfl⟩

theorem keeps_microtask (s : State M) (task : Value M) :
    Keeps s { s with microtasks := s.microtasks ++ [⟨task, s.ledger.current⟩] } :=
  ⟨.refl _, fun hv => ⟨hv.ledger, fun c hc => by
    simp only [State.mem_waiting, List.mem_append, List.mem_singleton] at hc
    rcases hc with h | ⟨t, ht | rfl, h⟩ | h
    · exact hv.waiting c (State.mem_waiting.mpr (.inl h))
    · exact hv.waiting c (State.mem_waiting.mpr (.inr (.inl ⟨t, ht, h⟩)))
    · exact h ▸ hv.ledger.current
    · exact hv.waiting c (State.mem_waiting.mpr (.inr (.inr h))), hv.distinct, hv.made⟩, .inr (.inl ⟨task, by simp [State.jobs]⟩)⟩

theorem good_enqueueAMicrotask (task : Value M) : Good (enqueueAMicrotask task) := .value fun _ _ s => by
  unfold enqueueAMicrotask
  split
  · exact .inr ⟨_, _, _, rfl, keeps_microtask _ _⟩
  · exact .inl ⟨_, rfl⟩

theorem good_hasAMicrotask : Good (M := M) hasAMicrotask := .value fun _ _ s => by
  unfold hasAMicrotask
  split
  · exact .inr ⟨_, _, _, rfl, .refl s⟩
  · exact .inr ⟨_, _, _, rfl, .refl s⟩
  · next c _ hr =>
    refine .inr ⟨_, _, _, rfl, .of (s.ledger.grows_enter _)
      (fun hv => hv.ledger.enter (hv.waiting c (by simp [State.mem_waiting, hr]))) (fun d hd => .inl ?_) rfl⟩
    simp only [State.mem_waiting] at hd ⊢
    rcases hd with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · cases h

theorem good_dequeueAMicrotask : Good (M := M) dequeueAMicrotask := .value fun _ _ s => by
  unfold dequeueAMicrotask
  split
  · exact .inl ⟨_, rfl⟩
  · next t microtasks hm =>
    have hw : t.cause ∈ s.waiting := State.mem_waiting.mpr (.inr (.inl ⟨t, by rw [hm]; exact .head _, rfl⟩))
    refine .inr ⟨_, _, _, rfl, s.ledger.grows_begin _ _, fun hv => ⟨wf_begin hv _ hw, fun c hc => ?_, hv.distinct, hv.made⟩,
      .inr (.inr ⟨t.item, by simp [State.jobs, hm]⟩)⟩
    refine Nat.lt_succ_of_lt ?_
    simp only [State.mem_waiting] at hc
    rcases hc with h | ⟨u, hu, h⟩ | h | h | h
    · exact hv.waiting c (State.mem_waiting.mpr (.inl h))
    · exact hv.waiting c (State.mem_waiting.mpr (.inr (.inl ⟨u, by rw [hm]; exact .tail _ hu, h⟩)))
    · exact hv.waiting c (State.mem_waiting.mpr (.inr (.inr (.inl h))))
    · exact hv.waiting c (State.mem_waiting.mpr (.inr (.inr (.inr (.inl h)))))
    · cases hr : s.resume with
      | none => rw [hr] at h; cases h; exact hv.ledger.current
      | some d => rw [hr] at h; cases h; exact hv.waiting c (State.mem_waiting.mpr (.inr (.inr (.inr (.inr hr)))))

/-! ## Steps in parallel and requests -/

theorem good_startSteps (source : Name) (waiting : State M → Waiting) (steps : Value M) : Good (startSteps source waiting steps) :=
  .value fun _ _ s => by
  unfold startSteps
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, _, rfl, keeps_start _ _ _ _⟩
  · exact .inl ⟨_, rfl⟩

theorem good_runInParallel (steps : Value M) : Good (runInParallel steps) :=
  .value fun _ _ s => by
  unfold runInParallel
  split
  · exact .inr ⟨_, _, _, rfl, keeps_start _ _ _ _⟩
  · exact .inl ⟨_, rfl⟩

theorem good_waited (op : Name) : Good (M := M) (waited op) := .same fun _ _ _ => by
  unfold waited
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem good_startATimer (ordering : M.Str) (milliseconds : Nat) (steps : Value M) : Good (startATimer ordering milliseconds steps) :=
  .value fun step σ s => by
  unfold startATimer
  split
  · unfold startSteps
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, _, rfl, keeps_start _ _ _ _⟩
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem good_waitForAnAnswer (method : Value M) (url : M.Str) (steps : Value M) : Good (waitForAnAnswer method url steps) where
  keeps {step σ s s'} hl := by
    unfold waitForAnAnswer at hl
    split at hl
    · exact hl.elim
    · exact (good_startSteps _ _ _).keeps hl
  event {step σ s answer} hf := by
    unfold waitForAnAnswer at hf
    split at hf
    · cases hf
    · exact (good_startSteps _ _ _).event hf
  exact_ {step σ s answer} hf := by
    unfold waitForAnAnswer at hf
    split at hf
    · cases hf
    · exact (good_startSteps _ _ _).exact_ hf

/-- What only changes the ledger, and adds no cause to it. -/
theorem keeps_ledger {s : State M} {l : Ledger} (hg : s.ledger.Grows l) (hl : s.ledger.WF → l.WF) :
    Keeps s { s with ledger := l } :=
  .of hg (fun hv => hl hv.ledger) (fun _ h => .inl h) rfl

theorem good_logARequest (destination initiator : M.Str) (method : Value M) (url : M.Str) :
    Good (logARequest destination initiator method url) :=
  .value fun _ _ s => by
    unfold logARequest
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, _, rfl, keeps_ledger (s.ledger.grows_log _ _) (·.log _ _)⟩

/-- What only changes parts of the state that no law is about. -/
theorem Good.aside {f : Op M (State M)} (h : ∀ step σ s, ∃ v σ' s', f step σ s = .value v σ' s' ∧
    s'.ledger = s.ledger ∧ s'.waiting = s.waiting ∧ s'.microtasks = s.microtasks ∧ s'.parallel = s.parallel ∧
      s.made ≤ s'.made) : Good f :=
  .value fun step σ s => by
    obtain ⟨v, σ', s', h, hl, hw, hm, hp, hn⟩ := h step σ s
    exact .inr ⟨v, σ', s', h, .of (hl ▸ .refl _) (fun hv => hl ▸ hv.ledger) (fun c hc => .inl (hw ▸ hc)) hm
      (fun hv => .same hv hp hn)⟩

/-! ## The port message queues -/

theorem good_theJustQueuedTask : Good (M := M) theJustQueuedTask := .same fun _ _ s => by
  unfold theJustQueuedTask
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-- A task that is taken from its queue leaves the others as they are, and its cause waits no longer. -/
theorem good_removeFromItsTaskQueue (r : Ref) : Good (M := M) (removeFromItsTaskQueue r) := .value fun _ _ s =>
  .inr ⟨_, _, _, rfl, .of (.refl _) (·.ledger) (fun c hc => .inl (by
    simp only [State.mem_waiting, List.mem_filter] at hc ⊢
    exact hc.imp (fun h => h.imp (fun ⟨t, ht, h⟩ => ⟨t, ht.1, h⟩) id) id)) rfl (fun hv => .same hv rfl (Nat.le_refl _))⟩

theorem good_addToThePortMessageQueue (box : Mailbox) (task : Value M) : Good (addToThePortMessageQueue box task) := .value fun _ _ s => by
  unfold addToThePortMessageQueue
  split
  · exact .inr ⟨_, _, _, rfl, keeps_letter _ _ _⟩
  · exact .inl ⟨_, rfl⟩

/-- What happens to the queue of a port changes no cause that waits. -/
theorem waiting_rebox (s : State M) (port : Ref) (change : Mailbox → Mailbox) : ({ s with mail := rebox port change s.mail } : State M).waiting = s.waiting := by
  simp [State.waiting, rebox, Function.comp_def]

theorem good_rebox (port : Ref) (change : Mailbox → Mailbox) : Good (M := M) (act Host.unused fun s => { s with mail := rebox port change s.mail }) :=
  .aside fun _ _ s => ⟨_, _, _, rfl, rfl, waiting_rebox s port change, rfl, rfl, Nat.le_refl _⟩

theorem good_moveTheTasksOfAPort (source target : Ref) : Good (M := M) (moveTheTasksOfAPort source target) :=
  .aside fun _ _ s => ⟨_, _, _, rfl, rfl, waiting_rebox s source _, rfl, rfl, Nat.le_refl _⟩

/-! ## Causes -/

theorem good_keepTheCause (x : Value M) : Good (keepTheCause x) := .same fun _ _ _ => by
  unfold keepTheCause
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-- The running cause is there to go back to, and code runs because of others that the ledger has. -/
theorem keeps_enter {s : State M} {l : Ledger} (hg : s.ledger.Grows l) (hl : s.ledger.WF → l.WF) :
    Keeps s { s with returning := s.ledger.current :: s.returning, ledger := l } := by
  refine .of hg (fun hv => hl hv.ledger) (fun c hc => ?_) rfl
  simp only [State.mem_waiting, List.mem_cons] at hc ⊢
  rcases hc with h | h | h | (rfl | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inr rfl
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr h))))

theorem good_enterTheCause (x : Value M) : Good (enterTheCause x) := .value fun _ _ s => by
  unfold enterTheCause
  split
  · exact .inl ⟨_, rfl⟩
  · next registered hr _ =>
    refine .inr ⟨_, _, _, rfl, ?_⟩
    cases s.ledger.causes.isCausedBy s.ledger.current registered with
    | true => exact keeps_enter (.refl _) id
    | false =>
      refine keeps_enter (s.ledger.grows_begin _ _) fun h => h.begin _ ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h.current
      · exact hr

theorem good_leaveTheCause : Good (M := M) leaveTheCause := .value fun _ _ s => by
  unfold leaveTheCause
  split
  · exact .inl ⟨_, rfl⟩
  · next c returning hr =>
    refine .inr ⟨_, _, _, rfl, .of (s.ledger.grows_enter _)
      (fun hv => hv.ledger.enter (hv.waiting c (by simp [State.mem_waiting, hr]))) (fun d hd => .inl ?_) rfl⟩
    simp only [State.mem_waiting] at hd ⊢
    rcases hd with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (by rw [hr]; exact .tail _ h))))
    · exact .inr (.inr (.inr (.inr h)))

theorem good_enterTheCauses (list : Ref) : Good (M := M) (enterTheCauses list) := .value fun _ _ s => by
  unfold enterTheCauses
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, _, rfl, keeps_enter (.refl _) id⟩
  · next causes _ _ =>
    refine .inr ⟨_, _, _, rfl, keeps_enter (s.ledger.grows_begin _ _) fun h => h.begin _ ?_⟩
    intro p hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact c.property

/-! ## Choices beside the next work -/

/-- An operation whose value is a choice, and that changes nothing: the time or a random number. -/
theorem good_drawn {allowed : Choice → Bool} {value : Choice → Value M} {need : M.Store → Need}
    (hn : ∀ σ (s : State M) ch, allowed ch = (need σ).allows s ch) (he : ∀ ev, allowed (.userEvent ev) = false) :
    Good (drawn allowed value) need where
  keeps {step σ s s'} hl := by
    obtain ⟨ch, v, σ', h⟩ := hl
    rw [(drawn_leads (step := step) (value := value) rfl h).1]
    exact .refl s
  event {step σ s answer} hf ev v σ' s' h := by
    have := (drawn_leads hf h).2
    rw [he] at this; cases this
  exact_ {step σ s answer} hf ch := by
    simp only [drawn, HostAnswer.choose.injEq] at hf
    subst hf
    rw [← hn σ s ch]
    unfold Host.choose
    cases allowed ch <;> rfl

theorem isTimeFrom_iff {t : Nat} {ch : Choice} : isTimeFrom t ch = true ↔ ∃ ns, ch = .now ns ∧ t ≤ ns := by
  cases ch <;> simp [isTimeFrom, Nat.ble_eq]

/-- spec 014 FR14 (High Resolution Time §2.1): a reading of the monotonic clock. Any time is allowed that isn't before the one that the clock shows. -/
theorem good_unsafeSharedCurrentTime : Good (M := M) unsafeSharedCurrentTime (fun _ => .clock) where
  keeps {step σ s s'} hl := by
    obtain ⟨ch, v, σ', h⟩ := hl
    have := (choose_valid.mp h).2
    simp only [Prod.mk.injEq] at this
    rw [← this.2.2]
    exact .of (.refl _) (·.ledger) (fun _ h => .inl h) rfl
  event {step σ s answer} hf ev v σ' s' h := by
    simp only [unsafeSharedCurrentTime, HostAnswer.choose.injEq] at hf
    subst hf
    cases (choose_valid.mp h).1
  exact_ {step σ s answer} hf ch := by
    simp only [unsafeSharedCurrentTime, HostAnswer.choose.injEq] at hf
    subst hf
    show _ = isTimeFrom s.clock ch
    unfold Host.choose
    cases isTimeFrom s.clock ch <;> rfl

theorem good_garbageToTake (garbage : Value M) :
    Good (garbageToTake garbage) (fun σ => .garbage (addressesIn σ garbage)) where
  keeps {step σ s s'} hl := by
    unfold garbageToTake at hl
    split at hl
    · obtain ⟨ch, v, σ', h⟩ := hl
      have := (choose_valid.mp h).2
      simp only [Prod.mk.injEq] at this
      rw [← this.2.2]
      exact .refl s
    · exact hl.elim
  event {step σ s answer} hf ev v σ' s' h := by
    unfold garbageToTake at hf
    split at hf
    · simp only [HostAnswer.choose.injEq] at hf
      subst hf
      cases (choose_valid.mp h).1
    · cases hf
  exact_ {step σ s answer} hf ch := by
    unfold garbageToTake at hf
    split at hf
    · simp only [HostAnswer.choose.injEq] at hf
      subst hf
      show _ = isCollection _ ch
      unfold Host.choose
      cases isCollection (addressesIn σ _) ch <;> rfl
    · cases hf

theorem keeps_reported (s : State M) (σ : M.Store) (step : Nat) (kind : ErrorKind) (string : M.Str) (thrown : Value M) :
    Keeps s { s with ledger := reported σ s.ledger step kind string thrown } := by
  unfold reported
  split <;> exact keeps_ledger (s.ledger.grows_report _ _ _ _) (·.report _ _ _ _)

theorem good_logAnError (kind : Name) (thrown : Value M) (string : M.Str) : Good (logAnError kind thrown string) :=
  .value fun _ _ s => by
    unfold logAnError
    split
    · exact .inr ⟨_, _, _, rfl, keeps_reported s _ _ _ _ _⟩
    · exact .inr ⟨_, _, _, rfl, keeps_reported s _ _ _ _ _⟩
    · exact .inl ⟨_, rfl⟩

theorem good_listOfBytes {need : M.Store → Need} (sequence : Value M) : Good (listOfBytes sequence) need :=
  .same fun _ _ _ => by
    unfold listOfBytes
    split
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, rfl⟩

theorem good_byteSequenceOf {need : M.Store → Need} (parts : Value M) : Good (byteSequenceOf parts) need :=
  .same fun _ _ _ => by
    unfold byteSequenceOf
    split
    · split
      · exact .inr ⟨_, _, rfl⟩
      · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩

theorem good_hostReferences {need : M.Store → Need} (isRequested : Value M) : Good (hostReferences isRequested) need :=
  .same fun _ _ _ => by
    unfold hostReferences
    split
    · split <;> exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, rfl⟩

theorem good_unicodeToASCII (domain : M.Str) (flags : Unicode.Idna.Flags) : Good (unicodeToASCII domain flags) := .same fun _ _ _ => .inr ⟨_, _, rfl⟩

theorem good_matchesByExtendedFiltering (tag range : M.Str) : Good (matchesByExtendedFiltering tag range) := .same fun _ _ _ => .inr ⟨_, _, rfl⟩

theorem good_unicodeToUnicode (domain : M.Str) (flags : Unicode.Idna.Flags) : Good (unicodeToUnicode domain flags) := .same fun _ _ _ => .inr ⟨_, _, rfl⟩

theorem good_ofACharacter (name : Name) (what : Nat → Value M) (a : Value M) : Good (ofACharacter name what a) := .same fun _ _ _ => by
  unfold ofACharacter
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem good_isAProfileValid (profile : Value M) : Good (isAProfileValid profile) := .same fun _ _ _ => by
  unfold isAProfileValid
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem good_collectGarbageBetweenTasks {need : M.Store → Need} : Good (M := M) collectGarbageBetweenTasks need where
  keeps hl := by cases hl; exact .refl _
  event hf := nomatch hf
  exact_ hf := nomatch hf

/-! ## All operations -/

theorem good_named {alg : AlgId} {args : List (Value M)} : ∀ {fs : List (Name × Op M (State M))} {f : Op M (State M)},
    (∀ p ∈ fs, Good p.2 (need p.1 args)) → named alg fs = some f → Good f (need alg args)
  | [], _, _, h => by simp [named] at h
  | (n, g) :: fs, f, hg, h => by
    simp only [named] at h
    split at h
    · next hn => cases h; rw [Nat.eq_of_beq_eq_true hn]; exact hg _ (.head _)
    · exact good_named (fun p hp => hg p (.tail _ hp)) h

theorem good_own {alg : AlgId} {args : List (Value M)} {f : Op M (State M)} (h : own alg args = some f) :
    Good f (need alg args) := by
  unfold own at h
  split at h
  · refine good_named ?_ h
    simp only [noArgs, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact good_nextWork
    · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
    · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
    · exact good_theChosenTaskQueue
    · exact good_hasAMicrotask
    · exact good_dequeueAMicrotask
    · exact good_leaveTheCause
    · exact good_unsafeSharedCurrentTime
    · exact good_theJustQueuedTask
    · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
    · exact .aside fun _ _ _ => ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · exact good_drawn (fun _ _ _ => rfl) (fun _ => rfl)
    · exact good_drawn (fun _ _ _ => rfl) (fun _ => rfl)
    · exact good_drawn (fun _ _ _ => rfl) (fun _ => rfl)
    · exact good_collectGarbageBetweenTasks
    · exact good_waited _
  · refine good_named ?_ h
    simp only [oneArg, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact good_hostReferences _
    · exact good_garbageToTake _
    · exact good_enqueueAMicrotask _
    · exact good_keepTheCause _
    · exact good_enterTheCause _
    · dsimp only; split
      · exact good_enterTheCauses _
      · exact .wrong _ _
    · exact good_runInParallel _
    · exact good_startSteps _ _ _
    · exact good_listOfBytes _
    · exact good_byteSequenceOf _
    · dsimp only; split
      · exact .aside fun _ _ _ => ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      · exact .wrong _ _
    · dsimp only; split
      · exact good_rebox _ _
      · exact .wrong _ _
    · dsimp only; split
      · exact good_rebox _ _
      · exact .wrong _ _
    · dsimp only; split
      · exact good_removeFromItsTaskQueue _
      · exact .wrong _ _
    · dsimp only; split
      · exact good_takeTheFirstRunnableTask _
      · exact .wrong _ _
    · dsimp only; split
      · exact .unsupported _
      · exact .wrong _ _
    · exact .unsupported _
    · exact good_isAProfileValid _
    · dsimp only; split
      · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
      · exact .wrong _ _
    · dsimp only; split
      · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
      · exact .wrong _ _
    · dsimp only; split
      · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
      · exact .wrong _ _
    · exact good_ofACharacter _ _ _
    · exact good_ofACharacter _ _ _
    · exact good_ofACharacter _ _ _
    · exact good_ofACharacter _ _ _
    · exact good_ofACharacter _ _ _
    · dsimp only; split
      · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
      · exact .wrong _ _
    · dsimp only; split
      · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
      · exact .wrong _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_matchesByExtendedFiltering _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
    · exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact good_appendToTaskQueue _ _
    · exact good_startSteps _ _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_logARequest _ _ _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact .same fun _ _ _ => .inr ⟨_, _, rfl⟩
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_waited _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_moveTheTasksOfAPort _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_addToThePortMessageQueue _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_waited _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_logAnError _ _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_waitForAnAnswer _ _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_startATimer _ _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_unicodeToASCII _ _
  · refine good_named ?_ h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact good_unicodeToUnicode _ _
  · cases h

/-- An operation on the store changes nothing of the page, and takes no choice. -/
theorem good_onStore {need : M.Store → Need} (f : StoreOp M) : Good (onStore f) need where
  keeps {step σ s s'} hl := by
    unfold onStore at hl
    split at hl
    · cases hl; exact .refl s
    · cases hl; exact .refl s
    · exact hl.elim
    · exact hl.elim
  event {step σ s answer} hf := by unfold onStore at hf; split at hf <;> cases hf
  exact_ {step σ s answer} hf := by unfold onStore at hf; split at hf <;> cases hf

/-- An operation on what the agent has of WebAssembly changes nothing else of the page, and takes no choice. -/
theorem good_onAssembly {need : M.Store → Need} (f : AssemblyOp M) : Good (onAssembly f) need := .value fun step σ s => by
  unfold onAssembly
  split
  · exact .inr ⟨_, _, _, rfl, .of (.refl _) (fun hv => hv.ledger) (fun _ hc => .inl hc) rfl (fun hv => .same hv rfl (Nat.le_refl _))⟩
  · exact .inl ⟨_, rfl⟩

/-- What the implementation of a text answers is nothing of the page's either. -/
theorem good_ofImplementation {need : M.Store → Need} (alg : AlgId) (args : List (Value M)) : Good (Op.ofImplementation alg args) need where
  keeps {step σ s s'} hl := by
    unfold Op.ofImplementation at hl
    split at hl
    · cases hl; exact .refl s
    · cases hl; exact .refl s
    · exact hl.elim
    · exact hl.elim
  event {step σ s answer} hf := by unfold Op.ofImplementation at hf; split at hf <;> cases hf
  exact_ {step σ s answer} hf := by unfold Op.ofImplementation at hf; split at hf <;> cases hf

theorem good_op (more : StoreOps M) (assembly : AssemblyOps M) (alg : AlgId) (args : List (Value M)) :
    Good ((environment M more assembly).op alg args) (need alg args) := by
  unfold Environment.op
  split
  · next f hf =>
    exact Hooks.run_induction (motive := (Good · (need alg args))) hooks (fun _ => .unsupported _) (fun _ => .unsupported _)
      (fun _ _ _ => .unsupported _) (fun _ _ => .unsupported _) (fun _ _ => .unsupported _) (fun _ _ _ => .unsupported _)
      (fun _ => .unsupported _) (fun _ => .unsupported _) (fun _ _ => .pure _) (fun _ _ _ _ => .unsupported _)
      (.unsupported _) (fun _ _ _ _ => .unsupported _) (fun _ _ _ _ _ _ _ => .unsupported _) (fun _ => .unsupported _) (fun _ => .pure _) (fun _ _ => .pure _) (fun _ _ => .pure _)
      (fun _ _ => .unsupported _) hf
  · split
    · next f hf =>
      dsimp only [environment] at hf
      split at hf
      · next ho => cases hf; exact good_own ho
      · split at hf
        · cases hf; exact good_onAssembly _
        · obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp hf
          exact good_onStore g
    · exact good_ofImplementation alg args

/-- spec 014 FR2: the page keeps ECMA-262's requirements on hosts, and its ledger only grows. -/
theorem hostLaws (more : StoreOps M) (assembly : AssemblyOps M) : Laws (environment M more assembly) State.Valid where
  valid_keeps alg args _ _ _ _ hv hl := ((good_op more assembly alg args).keeps hl).valid hv
  enqueue_schedules _ _ _ _ _ _ hl := hl.elim
  jobs_are_fifo alg args _ _ _ _ hl := ((good_op more assembly alg args).keeps hl).fifo
  makeJobCallback_returns _ _ _ _ _ _ _ h := nomatch h
  callJobCallback_calls _ _ _ _ _ _ _ hl := hl.elim
  supportedAttributes_fixed := ⟨[], by simp, fun _ _ _ _ _ _ h => nomatch h⟩
  hasSourceText_fixed func step σ s v σ' s' step₂ σ₂ s₂ v₂ σ₂' s₂' h h₂ := by
    change Op.pure _ step σ s = _ at h
    change Op.pure _ step₂ σ₂ s₂ = _ at h₂
    simp only [Op.pure, HostAnswer.value.injEq] at h h₂
    exact h.1.symm.trans h₂.1
  ledger_wf _ hv := hv.ledger
  ledger_grows alg args _ _ _ _ hl := ((good_op more assembly alg args).keeps hl).grows
  event_is_a_cause alg args _ _ _ _ hf _ _ _ _ h := (good_op more assembly alg args).event hf h

/-- The page as a host. -/
def host (M : Model) (more : StoreOps M := fun _ _ => none) (assembly : AssemblyOps M := fun _ _ => none) : Host M where
  toEnvironment := environment M more assembly
  valid := State.Valid
  laws := hostLaws more assembly

/-- A page starts with one cause, the load, and nothing waiting. -/
theorem valid_start (page : PageSource) (events : List (UserEvent × Nat)) (server : List Route) :
    State.Valid ({ page, events, server } : State M) :=
  ⟨Ledger.WF.start, by simp [State.waiting], by simp, by simp⟩

end Web
