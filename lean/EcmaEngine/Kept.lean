import EcmaEngine.Arrays
import EcmaEngine.TypedKeys

/-!
# What no run changes (§6.1.7.3)

Every algorithm of a program sees to what is known of it (`Setting.verified`), so whatever a program does, whatever its callbacks, traps and jobs are, and wherever it stops: of every object that was
there before,
- the internal methods are the same,
- [[Extensible]] that was *false* is *false*, and then [[Prototype]] is the same,
- when its [[GetOwnProperty]] is that of ordinary objects, of String objects or of TypedArrays, and its [[IsExtensible]] that of ordinary objects, a property that is not configurable is still there
and is what it was, but for the value of one that can be written and for being made one that can't; it has no new property when it can't be extended, none where its String has a code unit, and none
for a Number when it is a TypedArray,
- a TypedArray that has got its buffer keeps it, with its place and its length in it, and when it can't be extended, its length is fixed,
- and a buffer that can't be resized keeps its bytes until it is detached (`Stays`).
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

/-- There is nothing in the store that a run starts from, so whatever is written is written elsewhere. -/
theorem createSymbols_stays {agent : Ref} : ∀ {ns : List Name} {σ : M.Store}, Stays P M.empty σ → Stays P M.empty (createSymbols agent ns σ)
  | [], _, h => h
  | n :: ns, σ, h => by
    unfold createSymbols
    split
    next r σ₁ ha =>
    refine createSymbols_stays (setField_elsewhere (h.trans (.of_grows (alloc_keeps ha))) ?_)
    rw [show M.kind M.empty agent = none from congrArg Contents.kind (M.laws.contents_empty agent)]; exact nofun

theorem allocLists_stays {kind : Name} : ∀ {lists : List Name} {more : List (Name × Value M)} {σ : M.Store} {y : Ref × M.Store}, allocLists kind more lists σ = y → Stays P σ y.2
  | [], more, σ, y, h => by unfold allocLists at h; exact .of_grows (alloc_keeps h)
  | f :: fs, more, σ, y, h => by
    unfold allocLists at h
    split at h
    next r σ₁ h₁ => exact (Stays.of_grows (alloc_keeps h₁)).trans (allocLists_stays h)

theorem createAgent_stays {signifier : Name} : Stays P M.empty (createAgent P M signifier none M.empty).2 := by
  have pushed (σ : M.Store) (v w : Value M) : Stays P σ (match v with | .list r => M.push σ r w | _ => σ) := by
    cases v <;> first | exact push_stays _ _ _ | exact .refl _
  have rest (σ : M.Store) (hσ : Stays P M.empty σ) (execution : Ref) (more : List (Name × Value M)) (fields : Ref → List (Name × Value M)) : Stays P M.empty
      (createSymbols (allocLists n%"Agent Record" (fields (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1) [n%"KeptAlive", n%"GlobalSymbolRegistry"]
        (match M.field (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 execution n%"EventsRecords" with
          | .list r => M.push (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 r (.record (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1)
          | _ => (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2)).1 P.symbols
        (allocLists n%"Agent Record" (fields (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1) [n%"KeptAlive", n%"GlobalSymbolRegistry"]
          (match M.field (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 execution n%"EventsRecords" with
            | .list r => M.push (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2 r (.record (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).1)
            | _ => (allocLists n%"Agent Events Record" more [n%"EventList", n%"AgentSynchronizesWith"] σ).2)).2) :=
    createSymbols_stays ((hσ.trans (allocLists_stays rfl)).trans ((pushed _ _ _).trans (allocLists_stays rfl)))
  exact rest _ (allocLists_stays (kind := n%"candidate execution Record") (more := []) (lists := [n%"EventsRecords", n%"ChosenValues"]) rfl) _ _ fun events =>
    [(n%"LittleEndian", .bool true), (n%"CanBlock", .bool true), (n%"Signifier", .enum signifier), (n%"IsLockFree1", .bool true), (n%"IsLockFree2", .bool true),
    (n%"IsLockFree8", .bool true), (n%"CandidateExecution", .record _), (n%"EventsRecord", .record events), (n%"IsInEvent", .bool false), (n%"ModuleAsyncEvaluationCount", Prim.int 0)]

/-- spec 010 FR12: where a run starts, no object has a key twice, for there is none. -/
theorem start_keys {main : AlgId} {args : List (Value M)} {h : H.State} {c : Config M H} (hs : start P H main args h = .ok c) (r : Ref) : (M.propKeys c.store r).Nodup := by
  have hst : Stays P M.empty c.store := by
    unfold start at hs
    split at hs
    next agent σ ha =>
    split at hs
    · next frame σ₁ hf =>
      cases hs
      unfold activate at hf
      split at hf
      · split at hf
        · next vs σ₂ hb =>
          cases hf
          have ha : Stays P M.empty σ := by have := createAgent_stays (P := P) (M := M) (signifier := 0); rw [ha] at this; exact this
          exact ha.trans (.of_grows (grows_ok (bindArgs_adds _ _ _) hb))
        · cases hf
      · cases hf
    · cases hs
  refine hst.keys r ?_
  rw [show M.propKeys M.empty r = [] from congrArg Contents.propKeys (M.laws.contents_empty r)]; exact .nil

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
theorem Setting.returns_any {g : AlgId} (hs : says P (M := M) g = fun _ _ _ _ => True) (h₁ : g ≠ n%"MakeBasicObject") (h₂ : g ≠ n%"ToPropertyDescriptor") : ReturnsWell P H (specs (M := M) P) g :=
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
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (setPrototypeOf_sees s).1
        · exact (defineOwnProperty_sees s).1
        · exact (delete_sees s).1
        · exact validate_passes s
        · exact (createIntrinsics_sees s).1
        · exact (ordinaryPreventExtensions_sees s).1
        · exact (defineMethod_sees s).1
        · exact (preventExtensionsMethod_sees s).1
        · exact (typedDefineOwnProperty_sees s).1
        · exact (typedPreventExtensions_sees s).1
        · exact allocateArrayBuffer_passes s
        · exact allocateSharedArrayBuffer_passes s
        · exact detachArrayBuffer_passes s
        · exact resize_passes s
where
  /-- No activation of it begins. -/
  none_ (h : ∀ q, P.def? a ≠ some (.proc q)) : PassesOn P H (specs (M := M) P) a := by
    have no {L₀ : Locals M} {σ₀ b : M.Store} {pc : Nat} {L : Locals M} {σ : M.Store} (hf : From P H (specs P) a L₀ σ₀ b pc L σ) : False := by
      induction hf with
      | start hpre => obtain ⟨q, _, hq, _⟩ := hpre.1; exact h q hq
      | next _ _ _ ih => exact ih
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
  by_cases h : a ∈ (posts P).map (fun p : AlgId × Says M => p.1)
  · simp only [posts, List.map, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isAccessorDescriptor_returns s (s.passes _)
    · exact isDataDescriptor_returns s (s.passes _)
    · exact isGenericDescriptor_returns s (s.passes _)
    · exact ordinaryIsExtensible_returns s (s.passes _)
    · exact isExtensible_method_returns s (s.passes _)
    · exact isExtensible_returns s (s.passes _)
    · exact ordinaryGetOwnProperty_returns s (s.passes _)
    · exact getOwnProperty_method_returns s (s.passes _)
    · exact stringGetOwnPropertyMethod_returns s (s.passes _)
    · exact typedGetOwnProperty_returns s (s.passes _)
    · exact (defineOwnProperty_sees s).2
    · exact (defineMethod_sees s).2
    · exact (delete_sees s).2
    · exact deleteMethod_returns s (s.passes _)
    · exact (setPrototypeOf_sees s).2
    · exact setPrototypeMethod_returns s (s.passes _)
    · exact ordinaryGetPrototypeOf_returns s (s.passes _)
    · exact getPrototypeOfMethod_returns s (s.passes _)
    · exact setImmutablePrototype_returns s (s.passes _)
    · exact immutablePrototypeMethod_returns s (s.passes _)
    · exact (ordinaryPreventExtensions_sees s).2
    · exact (preventExtensionsMethod_sees s).2
    · exact hasProperty_returns s (s.passes _)
    · exact hasPropertyMethod_returns s (s.passes _)
    · exact get_returns s (s.passes _)
    · exact getMethod_returns s (s.passes _)
    · exact setWithOwnDescriptor_returns s (s.passes _)
    · exact set_returns s (s.passes _)
    · exact setMethod_returns s (s.passes _)
    · exact ownPropertyKeys_returns s (s.passes _)
    · exact ownPropertyKeysMethod_returns s (s.passes _)
    · exact stringGetOwnProperty_returns s (s.passes _)
    · exact isCompatible_returns s (s.passes _)
    · exact stringDefineOwnProperty_returns s (s.passes _)
    · exact stringOwnPropertyKeys_returns s (s.passes _)
    · exact toIntegerOrInfinity_returns s (s.passes _)
    · exact validate_returns s
    · exact parseText_returns s (s.passes _)
    · exact stringToNumber_returns s (s.passes _)
    · exact toNumber_returns s (s.passes _)
    · exact toUint32_returns s (s.passes _)
    · exact arraySetLength_returns s (s.passes _)
    · exact arrayDefineOwnProperty_returns s (s.passes _)
    · exact toString_returns s (s.passes _)
    · exact canonicalNumericIndexString_returns s (s.passes _)
    · exact ordinaryObjectCreate_returns s (s.passes _)
    · exact ordinaryCreateFromConstructor_returns s (s.passes _)
    · exact agentSignifier_returns s (s.passes _)
    · exact createByteDataBlock_returns s (s.passes _)
    · exact createSharedByteDataBlock_returns s (s.passes _)
    · exact requireInternalSlot_returns s (s.passes _)
    · exact isDetachedBuffer_returns s (s.passes _)
    · exact isFixedLengthArrayBuffer_returns s (s.passes _)
    · exact isSharedArrayBuffer_returns s (s.passes _)
    · exact isGrowableSharedArrayBuffer_returns s (s.passes _)
    · exact isTypedArrayFixedLength_returns s (s.passes _)
    · exact arrayBufferByteLength_returns s (s.passes _)
    · exact makeWitness_returns s (s.passes _)
    · exact typedArrayElementSize_returns s (s.passes _)
    · exact isTypedArrayOutOfBounds_returns s (s.passes _)
    · exact typedArrayLength_returns s (s.passes _)
    · exact isValidIntegerIndex_returns s (s.passes _)
    · exact rawBytesToNumeric_returns s (s.passes _)
    · exact getValueFromBuffer_returns s (s.passes _)
    · exact typedArrayGetElement_returns s (s.passes _)
    · exact (typedDefineOwnProperty_sees s).2
    · exact (typedPreventExtensions_sees s).2
    · exact typedHasProperty_returns s (s.passes _)
    · exact typedGet_returns s (s.passes _)
    · exact typedSet_returns s (s.passes _)
    · exact typedDelete_returns s (s.passes _)
    · exact typedOwnPropertyKeys_returns s (s.passes _)
  · exact Setting.returns_any (says_none h) h₁ h₂
where
  /-- Nothing is known of an algorithm that is not in the list. -/
  says_none {g : AlgId} (h : g ∉ (posts P).map (fun p : AlgId × Says M => p.1)) : says P (M := M) g = fun _ _ _ _ => True := by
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
    rw [this (posts P) h]; rfl

/-- Every algorithm sees to what is known of it. -/
theorem Setting.verified (a : AlgId) : IsVerified P H (specs (M := M) P) a := .of s.answers s.plain (s.passes a) (s.returnsWell a)

/-- A run that goes on from a configuration in which control came to the innermost activation in the store `b`: it comes to one of the same kind, and that store is a later one. -/
theorem Setting.runs {c c' : Config M H} {cs : List H.Choice} (h : Sound P H (specs P) nobody b c) (hr : Reaches P H c cs c') : ∃ b', Sound P H (specs P) nobody b' c' ∧ Stays P b b' := by
  induction hr generalizing b with
  | refl => exact ⟨b, h, .refl b⟩
  | step hs _ ih =>
    rcases h.step s.answers s.plain s.host.spares s.checked.minds s.verified hs with ⟨b', h', hl, _⟩ | ⟨_, ⟨_, _, _, hb, _, hd⟩, _⟩ | ⟨_, _, _, hb, hlt⟩
    · obtain ⟨b'', h'', hl'⟩ := ih h'
      exact ⟨b'', h'', Stays.trans hl hl'⟩
    · obtain rfl := hb; cases hd
    · obtain rfl := hb; cases hlt

/-- Where the innermost activation is, the store is a later one than that in which it got control. -/
theorem Setting.now {c : Config M H} (h : Sound P H (specs P) nobody b c) : Stays P b c.store := by
  have hr := h.runs
  generalize c.frames = fs at hr
  cases hr with
  | alg _ hf _ => exact ((s.passes _).later hf).2
  | part _ hf _ _ _ => exact ((s.passes _).later hf).2

/-- spec 010 FR12 (§6.1.7.3): an algorithm that begins in a store, and whatever it runs, for as long as it runs: each object keeps what the invariants of the essential internal methods rest on.
`waits` says that the execution contexts that wait when it begins have got where they are by their own steps; at the beginning of a program there are none. -/
theorem Setting.kept {c c' : Config M H} {cs : List H.Choice} {L₀ : Locals M} {dst : Nat} (hf : c.frames = [.alg a 0 L₀ dst]) (hpre : (specs P).pre a L₀ c.store) (hq : a ≠ n%"MakeBasicObject")
    (waits : ∀ r, Waits P H (specs P) c.store (M.suspended c.store r)) (alone : Alone P c.store [.alg a 0 L₀ dst]) (hr : Reaches P H c cs c') : Stays P c.store c'.store := by
  have hs : Sound P H (specs P) nobody c.store c := ⟨by rw [hf]; exact .alg hq (.start hpre alone.sits.1) (.known rfl), waits, by rw [hf]; exact alone, by rw [hf]; exact .refl _, fun _ => .refl _⟩
  obtain ⟨b', h', hl⟩ := s.runs hs hr
  exact hl.trans (s.now h')

/-- A step with which control passes on: an algorithm is called, or one returns or gives control to another execution context. That MakeBasicObject returns is no such step, for the object that it has
made is not complete yet. -/
def Hands (c c' : Config M H) : Prop := c'.frames.length ≠ c.frames.length ∧ ∀ pc L dst fs, c.frames ≠ .alg n%"MakeBasicObject" pc L dst :: fs

theorem Setting.hands {c c' : Config M H} {x : Option H.Choice} (h : Sound P H (specs P) nobody b c) (hs : Step P H c x c') (hh : Hands c c') : Sound P H (specs P) nobody c'.store c' ∧ Stays P b c'.store := by
  rcases h.step s.answers s.plain s.host.spares s.checked.minds s.verified hs with ⟨b', h', hl, hw⟩ | ⟨_, ⟨_, _, _, hb, _, hd⟩, _⟩ | ⟨_, _, _, hb, hlt⟩
  · have : b' = c'.store := by
      rcases hw with ⟨e, _⟩ | e | ⟨_, _, a, pc, L, dst, fs, hq, hf⟩
      · exact absurd e hh.1
      · exact e
      · obtain rfl : a = n%"MakeBasicObject" := hq
        exact absurd hf (hh.2 pc L dst fs)
    subst this; exact ⟨h', hl⟩
  · obtain rfl := hb; cases hd
  · obtain rfl := hb; cases hlt

/-- A run starts as it has to be. -/
theorem Setting.start_sound {main : AlgId} {args : List (Value M)} {h : H.State} {c : Config M H} (hs : start P H main args h = .ok c) (hn : (isOnlyNamed main || isOfItsObject main) = false) : Sound P H (specs P) nobody c.store c := by
  obtain ⟨⟨q, ws, hq, hl, hf⟩, hw⟩ := start_frames hs
  obtain ⟨hn, hi⟩ := Bool.or_eq_false_iff.1 hn
  have hg : wantsForeign main = false := by
    rw [← Bool.not_eq_true]; intro h; rcases wants_named h with h | h
    · rw [hi] at h; cases h
    · rw [hn] at h; cases h
  refine ⟨?_, fun r => by rw [hw]; exact .none, by rw [hf]; exact .start s.checked.minds hn hw, by rw [hf]; exact .refl _, fun _ => .refl _⟩
  rw [hf]
  refine .alg (by rintro (rfl : main = _); cases hn) (.start ⟨⟨q, ws, hq, hl, rfl⟩, ?_, ?_, fun h => ?_, fun h => ?_, ?_, ?_⟩ (begins_sits hn)) (.known rfl)
  · rintro rfl; cases hn
  · rintro rfl; cases hn
  · unfold getsForeign at h; unfold wantsForeign at hg; simp only [Bool.and_eq_true, Bool.or_eq_false_iff] at h hg; rw [hg.1.1] at h; cases h.1.1
  · rw [hi] at h; cases h
  · rintro rfl; cases hn
  · rintro rfl; cases hn

/-- spec 010 FR12 (§6.1.7.3): **no run changes what the invariants of the essential internal methods rest on.** The run starts with a main algorithm, `c'` is where control has passed on for some time,
and `d'` is where it has done so later. Then every object that is there in `c'` is as `Stays` says in `d'`, whatever the program does in between. -/
theorem Setting.keeps_objects {main : AlgId} {args : List (Value M)} {h : H.State} {c₀ c c' d d' : Config M H} {cs ds : List H.Choice} {x y : Option H.Choice} (hs : start P H main args h = .ok c₀)
    (hn : (isOnlyNamed main || isOfItsObject main) = false) (hc : Reaches P H c₀ cs c) (hx : Step P H c x c') (hh : Hands c c') (hd : Reaches P H c' ds d) (hy : Step P H d y d') (hh' : Hands d d') : Stays P c'.store d'.store := by
  obtain ⟨b₁, h₁, _⟩ := s.runs (s.start_sound hs hn) hc
  obtain ⟨b₂, h₂, hl⟩ := s.runs (s.hands h₁ hx hh).1 hd
  exact hl.trans (s.hands h₂ hy hh').2

end

/-! ## A program with algorithms of its own -/

/-- A program with one algorithm more, such as one of a host. -/
def adding (q : Proc) (P : Machine.Program) : Machine.Program :=
  let defs : Notation.NameMap (List (AlgId × Def)) := .node q.id [(q.id, .proc q)] P.defs .leaf
  { P with defs, index := noIndex defs }

/-- What an id stands for there is the new algorithm, or what it stood for. -/
theorem def?_adding {q : Proc} {a : AlgId} {d : Def} (h : (adding q P).def? a = some d) : a = q.id ∧ d = .proc q ∨ P.def? a = some d := by
  unfold Program.def? defIn at h ⊢
  change (match Notation.NameMap.find? (.node q.id [(q.id, .proc q)] P.defs .leaf) (ownerOf 8 a) with | some ds => find? a ds | none => none) = some d at h
  unfold Notation.NameMap.find? at h
  split at h
  · next ds hds =>
    split at hds
    · cases hds
      unfold find? at h
      split at h
      · next e => cases h; exact .inl ⟨Nat.eq_of_beq_eq_true e, rfl⟩
      · cases h
    · split at hds
      · rw [hds]; exact .inr h
      · cases hds
  · cases h

/-- An algorithm with a smaller name is still there. -/
theorem def?_below {q : Proc} {a : AlgId} (h : ownerOf 8 a < q.id) : (adding q P).def? a = P.def? a := by
  unfold Program.def? defIn
  change (match Notation.NameMap.find? (.node q.id [(q.id, .proc q)] P.defs .leaf) (ownerOf 8 a) with | some ds => find? a ds | none => none) = _
  have h₁ : Nat.beq (ownerOf 8 a) q.id = false := by rw [← Bool.not_eq_true]; intro e; exact Nat.ne_of_lt h (Nat.eq_of_beq_eq_true e)
  have h₂ : Nat.ble (ownerOf 8 a) q.id = true := Nat.ble_eq_true_of_le (Nat.le_of_lt h)
  conv => lhs; unfold Notation.NameMap.find?
  rw [h₁, h₂]; rfl

/-- spec 010 FR12: what is proved of a program holds of it with one more algorithm, when the check accepts that one: whatever it does, it writes to no object in a way that the invariants forbid. So it
is for the steps of a host. -/
theorem Setting.adding (s : Setting M P H) {q : Proc} (host : HostKeeps (adding q P) H) (ok : flows q (entriesOf q.id) = true) (plain : q.shortcut = none) (minding : minds q = true)
    (foreign : wantsForeign q.id = false) (above : ((writing ++ keeping).all fun a => Nat.blt (ownerOf 8 a) q.id) = true) :
    Setting M (adding q P) H := by
  have below {a : AlgId} (ha : a ∈ writing ++ keeping) : (Invariants.adding q P).def? a = P.def? a :=
    def?_below (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (List.all_eq_true.1 above a ha)))
  have has : HasKeeping (Invariants.adding q P) := ⟨fun a ha => by rw [below ha]; exact s.has.steps a ha, s.has.objects, s.has.blocks⟩
  have ids : ∀ g q', (Invariants.adding q P).def? g = some (.proc q') → q'.id = g := by
    intro g q' h
    rcases def?_adding h with ⟨rfl, e⟩ | h
    · cases e; rfl
    · exact s.checked.ids g q' h
  refine ⟨s.answers, host, ⟨ids, ?_, s.checked.rules, ?_, fun g q' h => ?_, s.checked.tables, fun g hg => ?_, fun g q' hw h => ?_, s.checked.methods, ?_⟩, ?_, has⟩
  · intro g q' h hb
    rcases def?_adding h with ⟨rfl, e⟩ | h
    · cases e; exact ok
    · exact s.checked.flows g q' h hb
  · intro g hg
    have hg' : g ∈ writing ++ keeping := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> decide
    rw [below hg']; exact s.checked.named g hg
  · rcases def?_adding h with ⟨rfl, e⟩ | h
    · cases e; exact minding
    · exact s.checked.spares g q' h
  · rw [below ((show ∀ g ∈ givers, g ∈ writing ++ keeping by decide) g hg)]; exact s.checked.gives g hg
  · rcases def?_adding h with ⟨rfl, _⟩ | h
    · rw [foreign] at hw; cases hw
    · exact s.checked.exact_ g q' hw h
  · have hb := below (a := n%"MakeBasicObject") (by decide)
    refine ⟨fun ⟨q', h, ht⟩ => s.checked.quick.1 ⟨q', by rw [← hb]; exact h, ht⟩, fun pc p i h => s.checked.quick.2 pc p i ?_⟩
    unfold Machine.fetch at h ⊢
    rw [hb] at h; exact h
  · intro a q' h
    rcases def?_adding h with ⟨rfl, e⟩ | h
    · cases e; exact plain
    · exact s.plain a q' h

end EcmaEngine.Invariants
