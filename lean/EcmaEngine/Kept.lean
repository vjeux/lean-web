import EcmaEngine.Leaves

/-!
# What no run changes (§6.1.7.3)

Every algorithm of a program sees to what is known of it (`Setting.verified`), so whatever a program does, whatever its callbacks, traps and jobs are, and wherever it stops: of every object that was there
before,
- the internal methods are the same,
- [[Extensible]] that was *false* is *false*, and then [[Prototype]] is the same,
- and when its [[GetOwnProperty]] and [[IsExtensible]] are those of ordinary objects, a property that is not configurable is still there and is what it was, but for the value of one that can be written and
  for being made one that can't; and it has no new property when it can't be extended (`Stays`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {b : M.Store}

/-! ## Where a run starts -/

theorem createSymbols_calm {agent : Ref} : ∀ {ns : List Name} {σ : M.Store}, Calm σ (createSymbols agent ns σ)
  | [], σ => .refl σ
  | n :: ns, σ => by
    unfold createSymbols
    split
    next r σ₁ h => exact (Calm.of_grows (alloc_keeps h)).trans ((setField_calm _ _ _ _).trans createSymbols_calm)

theorem allocLists_calm {kind : Name} : ∀ {lists : List Name} {more : List (Name × Value M)} {σ : M.Store} {y : Ref × M.Store}, allocLists kind more lists σ = y → Calm σ y.2
  | [], more, σ, y, h => by unfold allocLists at h; exact .of_grows (alloc_keeps h)
  | f :: fs, more, σ, y, h => by
    unfold allocLists at h
    split at h
    next r σ₁ h₁ => exact (Calm.of_grows (alloc_keeps h₁)).trans (allocLists_calm h)

/-- The Agent Record and what belongs to it: nothing waits. -/
theorem createAgent_calm {signifier : Name} {σ : M.Store} : Calm σ (createAgent P M signifier none σ).2 := by
  have pushed (σ : M.Store) (v w : Value M) : Calm σ (match v with | .list r => M.push σ r w | _ => σ) := by
    cases v <;> first | exact push_calm _ _ _ | exact .refl _
  -- the Agent Events Record, which the candidate execution gets, and then the Agent Record and the symbols
  have rest (σ : M.Store) (execution : Ref) (more : List (Name × Value M)) (fields : Ref → List (Name × Value M)) : Calm σ
      (createSymbols (allocLists n%"Agent Record" (fields (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1) [n%"KeptAlive", n%"GlobalSymbolRegistry"]
        (match M.field (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 execution n%"EventsRecords" with
          | .list r => M.push (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 r (.record (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1)
          | _ => (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2)).1 P.symbols
        (allocLists n%"Agent Record" (fields (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1) [n%"KeptAlive", n%"GlobalSymbolRegistry"]
          (match M.field (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 execution n%"EventsRecords" with
            | .list r => M.push (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 r (.record (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1)
            | _ => (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2)).2) :=
    (allocLists_calm rfl).trans ((pushed _ _ _).trans ((allocLists_calm rfl).trans createSymbols_calm))
  refine (allocLists_calm (kind := n%"candidate execution Record") (more := []) (lists := [n%"EventsRecords", n%"ChosenValues"]) rfl).trans ?_
  exact rest _ _ _ fun events => [(n%"LittleEndian", .bool true), (n%"CanBlock", .bool true), (n%"Signifier", .enum signifier), (n%"IsLockFree1", .bool true), (n%"IsLockFree2", .bool true),
    (n%"IsLockFree8", .bool true), (n%"CandidateExecution", .record _), (n%"EventsRecord", .record events), (n%"IsInEvent", .bool false), (n%"ModuleAsyncEvaluationCount", Prim.int 0)]

/-- spec 010 FR12: a run starts with one activation, and no execution context waits. -/
theorem start_frames {main : AlgId} {args : List (Value M)} {h : H.State} {c : Config M H} (hs : start P H main args h = .ok c) :
    (∃ q ws, P.def? main = some (.proc q) ∧ ws.length = q.params.length ∧ c.frames = [.alg main 0 (initialLocals ws q.size) 0]) ∧ ∀ r, M.suspended c.store r = [] := by
  unfold start at hs
  split at hs
  next agent σ ha =>
  split at hs
  · next frame σ₁ hf =>
    cases hs
    unfold activate at hf
    split at hf
    · next p hp =>
      split at hf
      · next vs σ₂ hb =>
        cases hf
        refine ⟨⟨p, vs, hp, bindArgs_length hb, rfl⟩, fun r => ?_⟩
        have ha : Calm M.empty σ := by have := createAgent_calm (P := P) (signifier := 0) (σ := M.empty); rw [ha] at this; exact this
        have hc := ha.trans (.of_grows (grows_ok (bindArgs_adds _ _ _) hb))
        exact (hc.waits r).trans (congrArg Contents.suspended (M.laws.contents_empty r))
      · cases hf
    · cases hf
  · cases hs

section
variable (s : Setting M P H)
include s

omit s in
/-- An algorithm of which nothing else is known. -/
theorem Setting.returns_any {g : AlgId} (hs : says (M := M) g = fun _ _ _ _ => True) (h₁ : g ≠ n%"MakeBasicObject") (h₂ : g ≠ n%"ToPropertyDescriptor") : ReturnsWell P H (specs (M := M) P) g :=
  have post {L₀ : Locals M} {σ₀ : M.Store} {v : Value M} {σ' : M.Store} : (specs P).post g L₀ σ₀ v σ' := post_leaves hs ⟨fun e => absurd e h₁, fun e => absurd e h₂⟩
  ⟨fun _ _ _ _ => post, fun _ _ _ _ _ => .inr post⟩

/-- Every algorithm passes control on only in a store that has kept what the invariants speak of, and gives its callees what they ask for. -/
theorem Setting.passes (a : AlgId) : PassesOn P H (specs (M := M) P) a := by
  cases hd : P.def? a with
  | none => exact none_ (by rw [hd]; exact nofun)
  | some d =>
    cases d with
    | host => exact none_ (by rw [hd]; exact nofun)
    | proc q =>
      cases hb : byHand.any (Nat.beq a) with
      | false => exact flows_passes s.answers s.host s.plain s.checked s.fit hd (s.checked.flows a q hd hb) fun _ _ h => h.1
      | true =>
        obtain ⟨g, hg, e⟩ := List.any_eq_true.1 hb
        obtain rfl := Nat.eq_of_beq_eq_true e
        simp only [byHand, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact (setPrototypeOf_sees s).1
        · exact (defineOwnProperty_sees s).1
        · exact (delete_sees s).1
        · exact validate_passes s
        · exact (createIntrinsics_sees s).1
where
  /-- No activation of it begins. -/
  none_ (h : ∀ q, P.def? a ≠ some (.proc q)) : PassesOn P H (specs (M := M) P) a := by
    have no {L₀ : Locals M} {σ₀ b : M.Store} {pc : Nat} {L : Locals M} {σ : M.Store} (hf : From P H (specs P) a L₀ σ₀ b pc L σ) : False := by
      induction hf with
      | start hpre => obtain ⟨q, _, hq, _⟩ := hpre.1; exact h q hq
      | next _ _ ih => exact ih
    refine ⟨fun hf => (no hf).elim, fun hf => (no hf).elim, fun hq => ?_⟩
    obtain rfl : a = n%"MakeBasicObject" := hq
    obtain ⟨q, _, hq', _⟩ := s.checked.named n%"MakeBasicObject" (by decide)
    exact absurd hq' (h q)

/-- Every algorithm returns what is known of it. -/
theorem Setting.returnsWell (a : AlgId) : ReturnsWell P H (specs (M := M) P) a := by
  by_cases h₁ : a = n%"MakeBasicObject"
  · subst h₁; exact makeBasicObject_returns s (s.passes _)
  by_cases h₂ : a = n%"ToPropertyDescriptor"
  · subst h₂; exact toPropertyDescriptor_returns s
  by_cases h : a ∈ posts.map (fun p : AlgId × Says M => p.1)
  · simp only [posts, List.map, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isAccessorDescriptor_returns s (s.passes _)
    · exact isDataDescriptor_returns s (s.passes _)
    · exact isGenericDescriptor_returns s (s.passes _)
    · exact ordinaryIsExtensible_returns s (s.passes _)
    · exact isExtensible_method_returns s (s.passes _)
    · exact isExtensible_returns s (s.passes _)
    · exact ordinaryGetOwnProperty_returns s (s.passes _)
    · exact getOwnProperty_method_returns s (s.passes _)
    · exact (defineOwnProperty_sees s).2
    · exact defineMethod_returns s (s.passes _)
    · exact (delete_sees s).2
    · exact deleteMethod_returns s (s.passes _)
    · exact (setPrototypeOf_sees s).2
    · exact setPrototypeMethod_returns s (s.passes _)
    · exact validate_returns s
  · exact Setting.returns_any (says_none h) h₁ h₂
where
  /-- Nothing is known of an algorithm that is not in the list. -/
  says_none {g : AlgId} (h : g ∉ posts.map (fun p : AlgId × Says M => p.1)) : says (M := M) g = fun _ _ _ _ => True := by
    unfold says
    have : ∀ ps : List (AlgId × Says M), g ∉ ps.map (·.1) → find? g ps = none := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p ps ih =>
        intro hn
        unfold find?
        have hne : Nat.beq g p.1 = false := by
          rw [← Bool.not_eq_true]; intro e; exact hn (by rw [Nat.eq_of_beq_eq_true e]; exact .head _)
        rw [hne]
        exact ih fun hm => hn (.tail _ hm)
    rw [this posts h]; rfl

/-- Every algorithm sees to what is known of it. -/
theorem Setting.verified (a : AlgId) : IsVerified P H (specs (M := M) P) a := .of s.answers s.plain (s.passes a) (s.returnsWell a)

/-- A run that goes on from a configuration in which control came to the innermost activation in the store `b`: it comes to one of the same kind, and that store is a later one. -/
theorem Setting.runs {c c' : Config M H} {cs : List H.Choice} (h : Sound P H (specs P) nobody b c) (hr : Reaches P H c cs c') : ∃ b', Sound P H (specs P) nobody b' c' ∧ Stays b b' := by
  induction hr generalizing b with
  | refl => exact ⟨b, h, .refl b⟩
  | step hs _ ih =>
    rcases h.step s.answers s.plain s.host.calm s.verified hs with ⟨b', h', hl, _⟩ | ⟨_, ⟨_, _, _, hb, _⟩, _⟩ | ⟨_, _, _, hb, _⟩
    · obtain ⟨b'', h'', hl'⟩ := ih h'
      exact ⟨b'', h'', Stays.trans hl hl'⟩
    · exact hb.elim
    · exact hb.elim

/-- Where the innermost activation is, the store is a later one than that in which it got control. -/
theorem Setting.now {c : Config M H} (h : Sound P H (specs P) nobody b c) : Stays b c.store := by
  have hr := h.runs
  generalize c.frames = fs at hr
  cases hr with
  | alg _ hf _ => exact ((s.passes _).later hf).2
  | part _ hf _ _ _ => exact ((s.passes _).later hf).2

/-- spec 010 FR12 (§6.1.7.3): an algorithm that begins in a store, and whatever it runs, for as long as it runs: each object keeps what the invariants of the essential internal methods rest on. `waits` says
that the execution contexts that wait when it begins have got where they are by their own steps; at the beginning of a program there are none. -/
theorem Setting.kept {c c' : Config M H} {cs : List H.Choice} {L₀ : Locals M} {dst : Nat} (hf : c.frames = [.alg a 0 L₀ dst]) (hpre : (specs P).pre a L₀ c.store) (hq : a ≠ n%"MakeBasicObject")
    (waits : ∀ r, Waits P H (specs P) c.store (M.suspended c.store r)) (hr : Reaches P H c cs c') : Stays c.store c'.store := by
  have hs : Sound P H (specs P) nobody c.store c := ⟨by rw [hf]; exact .alg hq (.start hpre) .nil, waits⟩
  obtain ⟨b', h', hl⟩ := s.runs hs hr
  exact hl.trans (s.now h')

/-- A step with which control passes on: an algorithm is called, or one returns or gives control to another execution context. That MakeBasicObject returns is no such step, for the object that it has made
is not complete yet. -/
def Hands (c c' : Config M H) : Prop := c'.frames.length ≠ c.frames.length ∧ ∀ pc L dst fs, c.frames ≠ .alg n%"MakeBasicObject" pc L dst :: fs

theorem Setting.hands {c c' : Config M H} {x : Option H.Choice} (h : Sound P H (specs P) nobody b c) (hs : Step P H c x c') (hh : Hands c c') : Sound P H (specs P) nobody c'.store c' ∧ Stays b c'.store := by
  rcases h.step s.answers s.plain s.host.calm s.verified hs with ⟨b', h', hl, hw⟩ | ⟨_, ⟨_, _, _, hb, _⟩, _⟩ | ⟨_, _, _, hb, _⟩
  · have : b' = c'.store := by
      rcases hw with ⟨e, _⟩ | e | ⟨_, _, a, pc, L, dst, fs, hq, hf⟩
      · exact absurd e hh.1
      · exact e
      · obtain rfl : a = n%"MakeBasicObject" := hq
        exact absurd hf (hh.2 pc L dst fs)
    subst this; exact ⟨h', hl⟩
  · exact hb.elim
  · exact hb.elim

omit s in
/-- A run starts as it has to be. -/
theorem Setting.start_sound {main : AlgId} {args : List (Value M)} {h : H.State} {c : Config M H} (hs : start P H main args h = .ok c) (hn : isOnlyNamed main = false) : Sound P H (specs P) nobody c.store c := by
  obtain ⟨⟨q, ws, hq, hl, hf⟩, hw⟩ := start_frames hs
  refine ⟨?_, fun r => by rw [hw]; exact .none⟩
  rw [hf]
  refine .alg (by rintro (rfl : main = _); cases hn) (.start ⟨⟨q, ws, hq, hl, rfl⟩, ?_, ?_⟩) .nil
  · rintro rfl; cases hn
  · rintro rfl; cases hn

/-- spec 010 FR12 (§6.1.7.3): **no run changes what the invariants of the essential internal methods rest on.** The run starts with a main algorithm, `c'` is where control has passed on for some time, and `d'`
is where it has done so later. Then every object that is there in `c'` is as `Stays` says in `d'`, whatever the program does in between. -/
theorem Setting.keeps_objects {main : AlgId} {args : List (Value M)} {h : H.State} {c₀ c c' d d' : Config M H} {cs ds : List H.Choice} {x y : Option H.Choice} (hs : start P H main args h = .ok c₀)
    (hn : isOnlyNamed main = false) (hc : Reaches P H c₀ cs c) (hx : Step P H c x c') (hh : Hands c c') (hd : Reaches P H c' ds d) (hy : Step P H d y d') (hh' : Hands d d') : Stays c'.store d'.store := by
  obtain ⟨b₁, h₁, _⟩ := s.runs (Setting.start_sound hs hn) hc
  obtain ⟨b₂, h₂, hl⟩ := s.runs (s.hands h₁ hx hh).1 hd
  exact hl.trans (s.hands h₂ hy hh').2

end

end EcmaEngine.Invariants
