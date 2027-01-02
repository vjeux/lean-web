import Ecma.Machine.Addresses.Inside

/-!
# Where a run starts, no collection is at its last steps

`start_atRest` (spec 013 FR5): a run begins with an Agent Record in a store that has nothing else, and with one activation. `done_atRest` says the same of the store that a run leaves, and `next_atRest` of
whatever a host starts next in it, such as a job.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine

namespace Reach

variable {M : Model} {G : Reach M} {σ τ : M.Store}

theorem createSymbols_goes {agent : Ref} : ∀ {ns : List Name} {σ : M.Store}, G.Good σ → G.Has σ agent → G.Goes σ (createSymbols agent ns σ)
  | [], σ, hσ, _ => ⟨hσ, .refl σ⟩
  | n :: ns, σ, hσ, ha => by
    have h₁ := alloc_goes (G := G) (k := n%"Symbol") (fs := [(n%"Description", .str (M.strOfUnits (Name.bytes n)))]) hσ (by rw [in_cons, in_field, in_str, in_nil]; exact ⟨trivial, trivial⟩)
    have h₂ := setField_goes (G := G) (f := n) h₁.1.1 (h₁.1.2.has ha) (v := .sym (M.alloc σ n%"Symbol" [(n%"Description", .str (M.strOfUnits (Name.bytes n)))]).1) (by rw [in_sym]; exact h₁.2)
      (by intro _ _ h; cases h)
    have h₃ := createSymbols_goes (agent := agent) (ns := ns) h₂.1 (h₂.2.has (h₁.1.2.has ha))
    exact ⟨h₃.1, h₁.1.2.trans (h₂.2.trans h₃.2)⟩

theorem allocLists_goes {kind : Name} : ∀ {fs : List Name} {more : List (Name × Value M)} {σ : M.Store}, G.Good σ → G.In σ more → G.Fits σ more → n%"Intrinsics" ∉ fs →
    G.Goes σ (allocLists kind more fs σ).2 ∧ G.Has (allocLists kind more fs σ).2 (allocLists kind more fs σ).1
  | [], more, σ, hσ, hm, hf, _ => alloc_fits hσ hm hf
  | f :: fs, more, σ, hσ, hm, hf, hn => by
    have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hσ (by rw [in_nil]; trivial)
    have h₂ := allocLists_goes (kind := kind) (fs := fs) (more := more ++ [(f, .list (M.alloc σ n%"List" []).1)]) h₁.1.1
      (by rw [in_append, in_cons, in_field, in_listRef, in_nil]; exact ⟨h₁.1.2.in hm, h₁.2, trivial⟩)
      (by rw [fits_append, fits_cons, fits_nil]; exact ⟨h₁.1.2.fits hm hf, (fun _ _ h => by cases h), trivial⟩) fun h => hn (.tail _ h)
    exact ⟨⟨h₂.1.1, h₁.1.2.trans h₂.1.2⟩, h₂.2⟩

theorem executionOf_goes {first : Option Ref} (hσ : G.Good σ) (hf : ∀ a, first = some a → G.Has σ a) : G.Goes σ (executionOf first σ).2 ∧ G.Has (executionOf first σ).2 (executionOf first σ).1 := by
  unfold executionOf
  split
  · next execution h =>
    obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.1 h
    have := field_in (f := n%"CandidateExecution") hσ (hf a ha) (by decide)
    rw [h, in_record] at this
    exact ⟨⟨hσ, .refl σ⟩, this⟩
  · exact allocLists_goes hσ (by rw [in_nil]; trivial) (by rw [fits_nil]; trivial) (by decide)

/-- An agent gets to nothing else when it is made. -/
theorem createAgent_goes {P : Program} {signifier : Name} {first : Option Ref} (hσ : G.Good σ) (hf : ∀ a, first = some a → G.Has σ a) :
    G.Goes σ (createAgent P M signifier first σ).2 ∧ G.Has (createAgent P M signifier first σ).2 (createAgent P M signifier first σ).1 := by
  unfold createAgent
  simp only
  have h₁ := executionOf_goes (G := G) (first := first) hσ hf
  generalize executionOf first σ = e at h₁ ⊢
  obtain ⟨execution, σ₁⟩ := e
  simp only at h₁ ⊢
  have plain {τ : M.Store} {i : Nat} : G.In τ ([(n%"AgentSignifier", .enum signifier), (n%"Index", Machine.Prim.nat i), (n%"Seen", .rest [])] : List (Name × Value M)) := by
    unfold Machine.Prim.nat
    simp only [in_cons, in_field, in_enum, in_math, in_rest, in_nil]; exact ⟨trivial, trivial, trivial, trivial⟩
  have h₂ := allocLists_goes (G := G) (kind := n%"Agent Events Record") (fs := [n%"EventList", n%"AgentSynchronizesWith"])
    (more := [(n%"AgentSignifier", .enum signifier), (n%"Index", Machine.Prim.nat (match M.field σ₁ execution n%"EventsRecords" with | .list r => M.length σ₁ r | _ => 0)), (n%"Seen", .rest [])])
    h₁.1.1 plain (by unfold Machine.Prim.nat; fits) (by decide)
  generalize allocLists n%"Agent Events Record" _ [n%"EventList", n%"AgentSynchronizesWith"] σ₁ = e at h₂ ⊢
  obtain ⟨events, σ₂⟩ := e
  simp only at h₂ ⊢
  -- the rest, whatever the store is then
  suffices rest : ∀ σ₃, G.Goes σ₂ σ₃ → ∀ r : Ref × M.Store, r = (match allocLists n%"Agent Record" [
      (n%"LittleEndian", .bool true), (n%"CanBlock", .bool true), (n%"Signifier", .enum signifier),
      (n%"IsLockFree1", .bool true), (n%"IsLockFree2", .bool true), (n%"IsLockFree8", .bool true),
      (n%"CandidateExecution", .record execution), (n%"EventsRecord", .record events), (n%"IsInEvent", .bool false),
      (n%"ModuleAsyncEvaluationCount", Machine.Prim.int 0)] [n%"KeptAlive", n%"GlobalSymbolRegistry"] σ₃ with
    | (agent, σ) => (agent, createSymbols agent P.symbols σ)) → G.Goes σ r.2 ∧ G.Has r.2 r.1 by
    refine rest _ ?_ _ rfl
    split
    · next r hr =>
      have := field_in (f := n%"EventsRecords") h₂.1.1 (h₂.1.2.has h₁.2) (by decide)
      rw [hr, in_listRef] at this
      exact push_goes h₂.1.1 this (by rw [in_record]; exact h₂.2)
    · exact ⟨h₂.1.1, .refl σ₂⟩
  rintro σ₃ h₃ _ rfl
  have he := h₃.2.has (h₂.1.2.has h₁.2)
  have hv := h₃.2.has h₂.2
  have h₄ := allocLists_goes (G := G) (σ := σ₃) (kind := n%"Agent Record") (fs := [n%"KeptAlive", n%"GlobalSymbolRegistry"]) (more := [
      (n%"LittleEndian", .bool true), (n%"CanBlock", .bool true), (n%"Signifier", .enum signifier),
      (n%"IsLockFree1", .bool true), (n%"IsLockFree2", .bool true), (n%"IsLockFree8", .bool true),
      (n%"CandidateExecution", .record execution), (n%"EventsRecord", .record events), (n%"IsInEvent", .bool false),
      (n%"ModuleAsyncEvaluationCount", Machine.Prim.int 0)]) h₃.1
    (by unfold Machine.Prim.int; simp only [in_cons, in_field, in_enum, in_bool, in_math, in_record, in_nil]; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, he, hv, trivial, trivial, trivial⟩)
    (by
      unfold Machine.Prim.int
      simp only [fits_cons, fits_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h => absurd h (by decide)) (by decide)
  generalize allocLists n%"Agent Record" _ [n%"KeptAlive", n%"GlobalSymbolRegistry"] σ₃ = e at h₄ ⊢
  obtain ⟨agent, σ₄⟩ := e
  simp only at h₄ ⊢
  have h₅ := createSymbols_goes (G := G) (agent := agent) (ns := P.symbols) h₄.1.1 h₄.2
  exact ⟨⟨h₅.1, h₁.1.2.trans (h₂.1.2.trans (h₃.2.trans (h₄.1.2.trans h₅.2)))⟩, h₅.2.has h₄.2⟩

/-- An activation that starts is at its first instruction. -/
theorem activate_goes {P : Program} {alg : AlgId} {args : List (Value M)} {frame : Frame M.toSorts} (hσ : G.Good σ) (ha : G.In σ args) (h : activate P alg args σ = .ok (frame, τ)) :
    G.Goes σ τ ∧ isAsking frame = false := by
  unfold activate at h
  split at h
  · next q _ =>
    have hb := bindArgs_gives (G := G) (lenient := false) (ps := q.params) hσ ha
    split at h
    · next hv => cases h; rw [hv] at hb; exact ⟨⟨hb.1, hb.2.1⟩, afterwards.rests⟩
    · cases h
  · cases h

end Reach

variable {M : Model} {P : Program} {H : HostOps M} {σ τ : M.Store}

/-- Everything can be got to. -/
abbrev everything (hM : CellLaws M) (hA : AnswersAdd M) (σ : M.Store) : Reach M := .from hM hA (fun _ => True) σ

/-- What holds of a store in which everything can be got to, and nothing is missing. -/
theorem good_everything (hM : CellLaws M) (hA : AnswersAdd M) (hi : ∀ r is, (n%"Intrinsics", .record is) ∈ M.fields σ r → Has σ is) (hw : ∀ r, NoneAsks (M.suspended σ r)) : (everything hM hA σ).Good σ :=
  ⟨.refl fun _ _ _ _ => trivial, fun r is _ hm => ⟨hi r is hm, fun _ _ => .inl trivial⟩, fun r _ => hw r, fun _ _ _ _ _ => .inr trivial⟩

/-- spec 013 FR5: whatever a host starts next in the store that is there is at rest, when that store is. -/
theorem next_atRest (hM : CellLaws M) (hA : AnswersAdd M) {c : Config M H} (hc : AtRest c) {alg : AlgId} {args : List (Value M)} {frame : Frame M.toSorts} (h : activate P alg args c.store = .ok (frame, τ))
    (cx : List Ref) (s : H.State) (k : Nat) : AtRest (⟨[frame], cx, c.agent, τ, s, k⟩ : Config M H) := by
  have all {υ : M.Store} {r : Ref} : AndNew (fun _ => True) c.store υ r := .inl trivial
  have g := Reach.activate_goes (G := everything hM hA c.store) (good_everything hM hA hc.intrinsics hc.waits) (fun _ _ => all) h
  have agent : (everything hM hA c.store).Whole c.store c.agent := ⟨hc.agent, fun _ _ => all⟩
  exact ⟨fun f hf => by rw [List.mem_singleton.1 hf]; exact g.2, fun r => g.1.1.2.2.1 r all, (g.1.2.whole all agent).1, fun r is hm => (g.1.1.2.1 r is all hm).1⟩

/-- When the main algorithm returns, there is no activation any more. -/
theorem done_frames {c d : Config M H} {v : Value M} (h : step P H c = .done v d) : d.frames = [] := by
  have value {fs : List (Frame M.toSorts)} {cx ag} {s : H.State} {k e} {w : Value M} {σ : M.Store} (h : returnValue e fs cx ag s k w σ = .done v d) : d.frames = [] := by
    unfold returnValue at h
    split at h <;> cases h; rfl
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  unfold step at h
  split at h
  case h_2 => cases h
  next a pc L dst fs cx ag σ s k hc =>
  cases hc
  cases hl : fetch P a pc with
  | none => simp only [hl, runLine] at h; cases h
  | some l =>
    obtain ⟨p, i⟩ := l
    simp only [hl, runLine] at h
    unfold seenByProgram at h
    split at h
    · split at h
      · exact value h
      · cases h
    · cases i with
      | call =>
        simp only [exec, callWith, refused, enter, asked, answered, started] at h
        repeat' (first | (cases h; done) | split at h)
      | _ =>
        simp only [exec, putIn, putInField, putInList, actOn, acted, returned, unwrapped, normalOnly, branchOn, nextOf, nextFound, firstFound, searched, assertThat, resumeWith, runContext, suspendWith] at h
        repeat' (first | exact value h | (cases h; done) | split at h)

/-- spec 013 FR5: a run that started at rest leaves a store at rest when it is done. So each job of an agent starts at rest (`next_atRest`). -/
theorem done_atRest [Holds H.State] (hM : CellLaws M) (hA : AnswersAdd M) (hP : Keeps P) (hH : Reach.HostKeeps H) (hJ : CollectsAtomically P H) {c₀ c d : Config M H} {cs : List H.Choice} {v : Value M}
    (rest : AtRest c₀) (run : Reaches P H c₀ cs c) (h : step P H c = .done v d) : AtRest d := by
  have all {υ : M.Store} {r : Ref} : AndNew (fun _ => True) c₀.store υ r := .inl trivial
  have fine := (reaches_fine rfl hP hH run (rest.fine hM hA) fun _ _ => hJ rest).1
  have last := Reach.step_ends rfl hP hH fine (hJ rest run)
  rw [h] at last
  exact ⟨by rw [done_frames h]; exact nofun, fun r => last.1.good.2.2.1 r all, last.1.whole.1, fun r is hm => (last.1.good.2.1 r is all hm).1⟩

/-- spec 013 FR5: where a run starts, no collection is at its last steps. -/
theorem start_atRest (hM : CellLaws M) (hA : AnswersAdd M) {main : AlgId} {args : List (Value M)} {s : H.State} {c : Config M H} (h : start P H main args s = .ok c) : AtRest c := by
  have none_ (r : Ref) : M.fields M.empty r = [] ∧ M.suspended M.empty r = [] := by
    have := M.laws.contents_empty r
    exact ⟨congrArg Contents.fields this, congrArg Contents.suspended this⟩
  have all {υ : M.Store} {r : Ref} : AndNew (fun _ => True) M.empty υ r := .inl trivial
  have g := Reach.createAgent_goes (G := everything hM hA M.empty) (P := P) (signifier := 0) (first := none)
    (good_everything hM hA (fun r is hm => by rw [(none_ r).1] at hm; cases hm) (fun r => by rw [(none_ r).2]; exact nofun)) nofun
  -- who has nothing at first gets only to what is new, so the Agent Record is there
  have new := (Reach.createAgent_goes (G := .from hM hA (fun _ => False) M.empty) (P := P) (signifier := 0) (first := none)
    ⟨.refl nofun, fun _ _ hr => (hr.elim id fun h => h.1 h.2).elim, fun _ hr => (hr.elim id fun h => h.1 h.2).elim, fun _ _ _ _ _ => .inr trivial⟩ nofun).2
  unfold start at h
  generalize createAgent P M 0 none M.empty = e at g h new
  obtain ⟨agent, σ⟩ := e
  simp only at g h new
  split at h
  · next frame τ ha =>
    cases h
    have rest : AtRest (⟨[], [], agent, σ, s, 0⟩ : Config M H) :=
      ⟨nofun, fun r => g.1.1.2.2.1 r all, (new.elim False.elim And.right : Has σ agent), fun r is hm => (g.1.1.2.1 r is all hm).1⟩
    exact next_atRest hM hA rest ha [] s 0
  · cases h

end Ecma.Machine.Addresses
