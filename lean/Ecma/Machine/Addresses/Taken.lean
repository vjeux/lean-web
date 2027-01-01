import Ecma.Machine.Addresses.Inside
import Ecma.Machine.CutOff

/-!
# Nobody gets to what a collection took

`never_again` (spec 013 FR5): after a collection no run comes to an object again that was out of reach, whatever it does and whatever the host chooses.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Machine.Garbage

variable {M : Model} {σ τ υ : M.Store}

/-! ## What a collection changes in a cell -/

theorem parts_of_cell {r : Ref} {x : Cell M} (h : cellAt σ r = some x) :
    x.fields = M.fields σ r ∧ x.elems = M.elems σ r ∧ x.props = M.props σ r ∧ x.bindings = M.bindings σ r ∧ x.suspended = M.suspended σ r := by
  unfold cellAt at h
  obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The same cells, but for their fields and elements. -/
structure SameElse (σ τ : M.Store) : Prop where
  cell : ∀ {r x}, cellAt τ r = some x → ∃ c, cellAt σ r = some c ∧ x.props = c.props ∧ x.bindings = c.bindings ∧ x.suspended = c.suspended

theorem SameElse.refl (σ : M.Store) : SameElse σ σ := ⟨fun h => ⟨_, h, rfl, rfl, rfl⟩⟩
theorem SameElse.trans (h : SameElse σ τ) (h' : SameElse τ υ) : SameElse σ υ := ⟨fun hx => by
  obtain ⟨c, hc, h₁, h₂, h₃⟩ := h'.cell hx
  obtain ⟨d, hd, k₁, k₂, k₃⟩ := h.cell hc
  exact ⟨d, hd, h₁.trans k₁, h₂.trans k₂, h₃.trans k₃⟩⟩

theorem SameElse.of_changes {r : Ref} {f : Cell M → Cell M} (h : Changes σ τ r f) (hf : ∀ c, (f c).props = c.props ∧ (f c).bindings = c.bindings ∧ (f c).suspended = c.suspended) :
    SameElse σ τ := .mk fun {r' x} hx => by
  rw [h.cells r'] at hx
  split at hx
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨c, hc, hf c⟩
  · exact ⟨x, hx, rfl, rfl, rfl⟩

section
variable {isTaken : Value M → Bool} (hM : CellLaws M)
include hM

theorem sameElse_emptyField (r : Ref) (f : Name) (σ : M.Store) : SameElse σ (emptyField r f σ) := by
  unfold emptyField
  split
  · exact .of_changes (hM.setField σ r f _) fun _ => ⟨rfl, rfl, rfl⟩
  · exact .refl σ

theorem sameElse_emptyTarget (r : Ref) (σ : M.Store) : SameElse σ (emptyTarget isTaken r σ) := by
  unfold emptyTarget
  split
  · exact sameElse_emptyField hM _ _ _
  · exact .refl σ

theorem sameElse_emptySet (r : Ref) (σ : M.Store) : SameElse σ (emptySet isTaken r σ) := by
  unfold emptySet
  split
  · split
    · exact .of_changes (hM.setElems σ _ _) fun _ => ⟨rfl, rfl, rfl⟩
    · exact .refl σ
  · exact .refl σ

theorem sameElse_emptyEntries : ∀ (ps : List Ref) (σ : M.Store), SameElse σ (emptyEntries isTaken ps σ)
  | [], σ => .refl σ
  | p :: ps, σ => by
    rw [emptyEntries]
    refine .trans ?_ (sameElse_emptyEntries ps _)
    split
    · exact (sameElse_emptyField hM _ _ _).trans (sameElse_emptyField hM _ _ _)
    · exact .refl σ

theorem sameElse_take : ∀ (rs : List Ref) (σ : M.Store), SameElse σ (take isTaken rs σ)
  | [], σ => .refl σ
  | r :: rs, σ => (((sameElse_emptyTarget hM r σ).trans (sameElse_emptySet hM r _)).trans (sameElse_emptyEntries hM _ _)).trans (sameElse_take rs _)

end

/-! ## A field that is there once -/

/-- No field is there twice. -/
def Once (σ : M.Store) (r : Ref) : Prop := ((M.fields σ r).map (·.1)).Nodup

theorem names_withField {f : Name} {v : Value M} : ∀ fs : List (Name × Value M),
    (withField f v fs).map (·.1) = fs.map (·.1) ∨ f ∉ fs.map (·.1) ∧ (withField f v fs).map (·.1) = fs.map (·.1) ++ [f]
  | [] => .inr ⟨nofun, rfl⟩
  | (g, w) :: fs => by
    rw [withField]
    split
    · exact .inl rfl
    · next hg =>
      have hne : f ≠ g := fun h => by rw [h, Nat.beq_refl] at hg; cases hg
      rcases names_withField fs with h | ⟨hn, h⟩
      · exact .inl (by rw [List.map_cons, h]; rfl)
      · exact .inr ⟨fun hm => (List.mem_cons.1 hm).elim hne hn, by rw [List.map_cons, h]; rfl⟩

theorem nodup_withField {f : Name} {v : Value M} {fs : List (Name × Value M)} (h : (fs.map (·.1)).Nodup) : ((withField f v fs).map (·.1)).Nodup := by
  rcases names_withField (f := f) (v := v) fs with e | ⟨hn, e⟩
  · rw [e]; exact h
  · rw [e, List.nodup_append]
    exact ⟨h, by simp, fun a ha b hb hab => hn (by rw [List.mem_singleton.1 hb] at hab; exact hab ▸ ha)⟩

theorem once_emptyField {r s : Ref} {f : Name} (h : Once σ s) : Once (emptyField r f σ) s := by
  unfold emptyField
  split
  · next k hk =>
    have hf : M.fields (M.setField σ r f empty) s = _ := congrArg Contents.fields (M.laws.setField_eq σ r f empty (by rw [hk]; simp) s)
    unfold Once; rw [hf]
    split
    · next hs => subst hs; exact nodup_withField h
    · exact h
  · exact h

section
variable {isTaken : Value M → Bool}

theorem once_emptySet {r s : Ref} (h : Once σ s) : Once (emptySet isTaken r σ) s := by
  unfold emptySet
  split
  · next l _ =>
    split
    · next k _ hk =>
      have hf : M.fields (M.setElems σ l (emptyMembers isTaken (M.elems σ l))) s = _ := congrArg Contents.fields (M.laws.setElems_eq σ l _ (by rw [hk]; simp) s)
      unfold Once; rw [hf]
      split
      · next hs => subst hs; exact h
      · exact h
    · exact h
  · exact h

theorem once_emptyEntries {s : Ref} : ∀ (ps : List Ref) (σ : M.Store), Once σ s → Once (emptyEntries isTaken ps σ) s
  | [], _, h => h
  | p :: ps, σ, h => by
    rw [emptyEntries]
    refine once_emptyEntries ps _ ?_
    split
    · exact once_emptyField (once_emptyField h)
    · exact h

theorem once_take {s : Ref} : ∀ (rs : List Ref) (σ : M.Store), Once σ s → Once (take isTaken rs σ) s
  | [], _, h => h
  | r :: rs, σ, h => by
    rw [take]
    refine once_take rs _ (once_emptyEntries _ _ (once_emptySet ?_))
    unfold emptyTarget
    split
    · exact once_emptyField h
    · exact h

end

theorem field_of_mem {r : Ref} {f : Name} {v : Value M} (ho : Once σ r) (h : (f, v) ∈ M.fields σ r) : M.field σ r f = v := by
  rw [M.laws.fields_eq]
  unfold Once at ho
  generalize M.fields σ r = fs at ho h
  induction fs with
  | nil => cases h
  | cons p fs ih =>
    obtain ⟨g, w⟩ := p
    rw [List.map_cons, List.nodup_cons] at ho
    rw [find?]
    split
    · next hg =>
      rw [Nat.beq_eq] at hg; subst hg
      rcases List.mem_cons.1 h with h | h
      · cases h; rfl
      · exact absurd (List.mem_map.2 ⟨_, h, rfl⟩) ho.1
    · next hg =>
      rcases List.mem_cons.1 h with h | h
      · cases h; rw [Nat.beq_refl] at hg; cases hg
      · exact ih ho.2 h

/-! ## The collection -/

section
variable {home : Name} {σ' : M.Store} {roots : List Ref} {chosen : List (Value M)} {registries : List Ref}

/-- What has to hold of the store that is collected, for the theorems here. The algorithms of the standard see to it, but that is not proved yet. -/
structure Collectable (home : Name) (σ : M.Store) (roots : List Ref) (chosen : List (Value M)) (agent : Ref) : Prop where
  /-- The places that hold something weakly have what the algorithms of WeakRefs, FinalizationRegistries, WeakMaps and WeakSets put there. -/
  well : ∀ r, Staying home σ roots (NotChosen chosen) r → WellHeld σ r
  /-- No Record of another agent is there, whose objects nobody looks at here. -/
  near : ∀ r, Staying home σ roots (NotChosen chosen) r → isForeign home σ r = false
  /-- Nothing has the same field twice. -/
  once : ∀ r, Around home σ roots (NotChosen chosen) r → Once σ r
  /-- The Agent Record and the Records in [[Intrinsics]] are there, and have no [[UnregisterToken]]. -/
  tokens : ∀ r, r = agent ∨ (∃ m, Around home σ roots (NotChosen chosen) m ∧ M.field σ m n%"Intrinsics" = .record r) → Has σ r ∧ (M.field σ r n%"UnregisterToken").refs = []

theorem field_of_none {r : Ref} {f : Name} (h : M.fields σ r = []) : M.field σ r f = .absent := by rw [M.laws.fields_eq, h]; rfl

theorem fields_emptyField_ne {r s : Ref} {f : Name} (hne : s ≠ r) : M.fields (emptyField r f σ) s = M.fields σ s := by
  unfold emptyField
  split
  · next k hk =>
    have hf : M.fields (M.setField σ r f empty) s = _ := congrArg Contents.fields (M.laws.setField_eq σ r f empty (by rw [hk]; simp) s)
    rw [hf]
    split
    · next h => exact absurd h hne
    · rfl
  · rfl

theorem none_emptySet {isTaken : Value M → Bool} {r s : Ref} (h : M.fields σ s = []) : M.fields (emptySet isTaken r σ) s = [] := by
  unfold emptySet
  split
  · next l _ =>
    split
    · next k _ hk =>
      have hf : M.fields (M.setElems σ l (emptyMembers isTaken (M.elems σ l))) s = _ := congrArg Contents.fields (M.laws.setElems_eq σ l _ (by rw [hk]; simp) s)
      rw [hf]
      split
      · next hs => subst hs; exact h
      · exact h
    · exact h
  · exact h

section
variable {isTaken : Value M → Bool} (ha : isTaken .absent = false)
include ha

theorem none_emptyTarget {r s : Ref} (h : M.fields σ s = []) : M.fields (emptyTarget isTaken r σ) s = [] := by
  unfold emptyTarget
  split
  · next ht =>
    by_cases e : s = r
    · subst e; rw [field_of_none h, ha] at ht; cases ht
    · rw [fields_emptyField_ne e]; exact h
  · exact h

theorem none_emptyEntries {s : Ref} : ∀ (ps : List Ref) (σ : M.Store), M.fields σ s = [] → M.fields (emptyEntries isTaken ps σ) s = []
  | [], _, h => h
  | p :: ps, σ, h => by
    rw [emptyEntries]
    refine none_emptyEntries ps _ ?_
    split
    · next ht =>
      by_cases e : s = p
      · subst e; rw [field_of_none h, ha] at ht; cases ht
      · rw [fields_emptyField_ne e, fields_emptyField_ne e]; exact h
    · exact h

/-- A cell without a field gets none: a collection empties only fields that are there. -/
theorem none_take {s : Ref} : ∀ (rs : List Ref) (σ : M.Store), M.fields σ s = [] → M.fields (take isTaken rs σ) s = []
  | [], _, h => h
  | r :: rs, σ, h => by rw [take]; exact none_take rs _ (none_emptyEntries ha _ _ (none_emptySet (none_emptyTarget ha h)))

end

/-- No cell comes or goes. -/
theorem next_take (hM : CellLaws M) {isTaken : Value M → Bool} : ∀ (rs : List Ref) (σ : M.Store), next (take isTaken rs σ) = next σ := by
  have field (r : Ref) (f : Name) (σ : M.Store) : next (emptyField r f σ) = next σ := by
    unfold emptyField; split
    · exact (hM.setField σ r f _).next
    · rfl
  have entries : ∀ (ps : List Ref) (σ : M.Store), next (emptyEntries isTaken ps σ) = next σ := fun ps => by
    induction ps with
    | nil => exact fun _ => rfl
    | cons p ps ih =>
      intro σ
      rw [emptyEntries, ih]
      split
      · rw [field, field]
      · rfl
  intro rs
  induction rs with
  | nil => exact fun _ => rfl
  | cons r rs ih =>
    intro σ
    rw [take, ih, entries]
    have set : ∀ σ : M.Store, next (emptySet isTaken r σ) = next σ := fun σ => by
      unfold emptySet; split
      · split
        · exact (hM.setElems σ _ _).next
        · rfl
      · rfl
    rw [set]
    unfold emptyTarget
    split
    · exact field _ _ _
    · rfl

theorem absent_not_taken {t : Taking M} (ht : together home σ roots chosen = some t) : t.isTaken .absent = false := by
  cases hn : t.isTaken .absent with
  | false => rfl
  | true => obtain ⟨⟨o, ho, _⟩, _⟩ := (together_spec ht).1 _ hn; cases ho

theorem take_of_collect (h : collect home σ roots chosen = some (registries, σ')) : ∃ t, together home σ roots chosen = some t ∧ σ' = take t.isTaken t.holders σ ∧ ∀ r ∈ registries, r ∈ t.holders := by
  obtain ⟨t, ht, _, hr⟩ := collect_spec h
  refine ⟨t, ht, ?_, fun r h => (List.mem_filter.1 (hr ▸ h)).1⟩
  unfold collect at h; rw [ht] at h; cases h; rfl

/-- spec 013 FR5: after a collection nothing leads out of what is there for the agent, but by an [[UnregisterToken]]. -/
theorem shut_after {agent : Ref} (hM : CellLaws M) (h : collect home σ roots chosen = some (registries, σ')) (hc : Collectable home σ roots chosen agent) :
    Shut hidden (Around home σ roots (NotChosen chosen)) σ' := fun {r x} hr hx t ht => by
  obtain ⟨t', _, hσ', _⟩ := take_of_collect h
  obtain ⟨hf, he, hp, hb, hs⟩ := collect_cuts_off h hc.well hc.near hr
  obtain ⟨xf, xe, _, _, _⟩ := parts_of_cell hx
  obtain ⟨c, hcell, e₁, e₂, e₃⟩ := (show SameElse σ σ' from hσ' ▸ sameElse_take hM _ _).cell hx
  obtain ⟨_, _, cp, cb, cs⟩ := parts_of_cell hcell
  have once : Once σ' r := hσ' ▸ once_take _ _ (hc.once r hr)
  simp only [Cell.leads, Holds.refs, List.mem_append, List.mem_flatMap] at ht
  rcases ht with ⟨⟨f, v⟩, hq, ht⟩ | ⟨v, hv, ht⟩ | ⟨q, hq, ht⟩ | ⟨q, hq, ht⟩ | ht
  · rw [xf] at hq
    obtain ⟨hq, hn⟩ := List.mem_filter.1 hq
    have hv := field_of_mem once hq
    refine hf f (fun e => ?_) t (by rw [hv]; exact ht)
    rw [show hidden f = true from by rw [e]; rfl] at hn; cases hn
  · rw [xe] at hv; exact he v hv t ht
  · rw [e₁, cp] at hq; exact hp q hq t ht
  · rw [e₂, cb] at hq; exact hb q hq t ht
  · obtain ⟨g, hg, ht⟩ := List.mem_flatMap.1 ht
    rw [e₃, cs] at hg; exact hs g hg t ht

/-- What waits in a cell stays as it is. -/
theorem suspended_take (hM : CellLaws M) {isTaken : Value M → Bool} (rs : List Ref) (σ : M.Store) (r : Ref) (hn : NoneAsks (M.suspended σ r)) : NoneAsks (M.suspended (take isTaken rs σ) r) := by
  rw [suspended_at] at hn ⊢
  cases hx : cellAt (take isTaken rs σ) r with
  | none => exact nofun
  | some x =>
    obtain ⟨c, hc, _, _, e⟩ := (sameElse_take hM rs σ).cell hx
    rw [hc] at hn
    show NoneAsks x.suspended
    rw [e]; exact hn

/-! ## The instruction that takes the garbage -/

end

section
variable {H : HostOps M} {P : Program} {c₀ c c' : Config M H} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {p : Notation.StepPath} {home : Name} {held chosen list : Ref}

/-- What that instruction does, when it does not reach the limit of a search. `none_` says that no error is thrown at that limit, so the run ends there. -/
theorem taking {x : Option H.Choice} (none_ : M.limits.error? n%"garbage" collector = none) (hl : fetch P collector 6 = some ⟨p, takes⟩) (hf : c.frames = .alg collector 6 L dst :: fs)
    (h₁ : local? L 1 = .list held) (h₃ : local? L 3 = .list chosen) (h₄ : local? L 4 = .list list) (hh : M.field c.store c.agent n%"Signifier" = .enum home) (h : Step P H c x c') :
    ∃ registries σ', collect home c.store (roots fs c.context c.agent ++ Val.refsOfList (M.elems c.store held)) (M.elems c.store chosen) = some (registries, σ') ∧
      c' = { tick c with frames := .alg collector 7 L dst :: fs, store := M.setElems σ' list (M.elems σ' list ++ registries.map .obj) } := by
  obtain ⟨frames, cx, ag, σ, s, k⟩ := c
  cases hf
  have hx : ∀ E : Env M, evalArgs E L [.var 3, .var 1, .var 4] σ = .ok [.list chosen, .list held, .list list] σ := fun E => by simp only [evalArgs, prependTo, h₁, h₃, h₄]
  have hs : step P H ⟨.alg collector 6 L dst :: fs, cx, ag, σ, s, k⟩ = .next c' ∨ ∃ n y, step P H ⟨.alg collector 6 L dst :: fs, cx, ag, σ, s, k⟩ = .needs n y := by
    rcases step_spec.1 h with ⟨e, _⟩ | ⟨y, _, e, _⟩
    · exact .inl e
    · exact .inr ⟨_, _, e⟩
  have red : step P H ⟨.alg collector 6 L dst :: fs, cx, ag, σ, s, k⟩ = seenByProgram P (k + 1)
      (acted collector 6 L dst fs cx ag s (k + 1) p (Act.takeGarbage ⟨P, fs, cx, ag⟩ [.list chosen, .list held, .list list] σ cx)) := by
    show runLine P H collector 6 L dst fs cx ag σ s k (fetch P collector 6) = _
    rw [hl]
    show seenByProgram P (k + 1) (actOn collector 6 L dst fs cx ag s (k + 1) p .takeGarbage ⟨P, fs, cx, ag⟩ (evalArgs ⟨P, fs, cx, ag⟩ L [.var 3, .var 1, .var 4] σ)) = _
    rw [hx]; rfl
  rw [red] at hs
  unfold Act.takeGarbage at hs
  simp only [hh] at hs
  cases hc : collect home σ (roots fs cx ag ++ Val.refsOfList (M.elems σ held)) (M.elems σ chosen) with
  | none =>
    have stops : seenByProgram P (k + 1) (acted collector 6 L dst fs cx ag s (k + 1) p (.fail (.limit n%"garbage") σ : Acted M)) =
        (.stop (.limit n%"garbage") ⟨.alg collector 6 L dst :: fs, cx, ag, σ, s, k + 1⟩ : StepResult M H) := by
      show (match limitError P n%"garbage" (⟨.alg collector 6 L dst :: fs, cx, ag, σ, s, k + 1⟩ : Config M H) with | some (e, σ, fs, d) => _ | none => _) = _
      unfold limitError
      simp only [none_]
    simp only [hc] at hs
    rw [stops] at hs
    rcases hs with hs | ⟨_, _, hs⟩ <;> cases hs
  | some r =>
    obtain ⟨registries, σ'⟩ := r
    refine ⟨registries, σ', rfl, ?_⟩
    simp only [hc] at hs
    rcases hs with hs | ⟨_, _, hs⟩
    · cases hs; rfl
    · cases hs

/-- The algorithm that collects is about to take the garbage, as its steps before that leave it. -/
structure AboutToTake (c : Config M H) [Holds H.State] (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (home : Name) (held chosen list : Ref) : Prop where
  frames : c.frames = .alg collector 6 L dst :: fs
  one : local? L 1 = .list held
  three : local? L 3 = .list chosen
  four : local? L 4 = .list list
  /-- The locals behind these have nothing yet. -/
  others : ∀ i, 5 ≤ i → (local? L i).refs = []
  /-- The List for the registries is new and empty. -/
  empty : OnlyElems c.store list ∧ M.elems c.store list = []
  home : M.field c.store c.agent n%"Signifier" = .enum home
  /-- What the host keeps is in the List that it gave. -/
  host : ∀ r ∈ Holds.refs c.host, ∃ v ∈ M.elems c.store held, r ∈ v.refs

/-- What is there for the agent at that moment: what it can get to by its activations, its contexts, its Agent Record and what the host keeps, also by what is held weakly and was not chosen. -/
def There (c : Config M H) (fs : List (Frame M.toSorts)) (home : Name) (held chosen : Ref) : Ref → Prop :=
  Around home c.store (roots fs c.context c.agent ++ Val.refsOfList (M.elems c.store held)) (NotChosen (M.elems c.store chosen))

variable [Holds H.State]

/-- The store after the instruction: the List for the registries is the one that is new there. -/
theorem shut_there (hM : CellLaws M) {registries : List Ref} {σ' : M.Store} (h : collect home c.store (roots fs c.context c.agent ++ Val.refsOfList (M.elems c.store held)) (M.elems c.store chosen) = some (registries, σ'))
    (hc : Collectable home c.store (roots fs c.context c.agent ++ Val.refsOfList (M.elems c.store held)) (M.elems c.store chosen) c.agent)
    (at_ : AboutToTake c L dst fs home held chosen list) :
    Shut hidden (fun r => There c fs home held chosen r ∨ r = list) (M.setElems σ' list (M.elems σ' list ++ registries.map .obj)) := by
  obtain ⟨t, ht, hσ', hr⟩ := take_of_collect h
  have less : HoldsLess c.store σ' := hσ' ▸ holdsLess_take _ _
  have else_ : SameElse c.store σ' := hσ' ▸ sameElse_take hM _ _
  have inList : ∀ v ∈ M.elems σ' list ++ registries.map (.obj · : Ref → Value M), ∀ s ∈ v.refs, There c fs home held chosen s := fun v hv s hs => by
    rcases List.mem_append.1 hv with hv | hv
    · rcases less.elems list v hv with hv | rfl
      · rw [at_.empty.2] at hv; cases hv
      · cases hs
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hv
      rw [List.mem_singleton.1 hs]
      exact .staying (holders_staying ht r (hr r hr'))
  intro r x hr' hx s hs
  rw [(hM.setElems σ' list _).cells r] at hx
  split at hx
  · next e =>
    subst e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨hf, _, hp, hb, hsu⟩ := parts_of_cell hy
    obtain ⟨z, hz, e₁, e₂, e₃⟩ := else_.cell hy
    obtain ⟨_, _, zp, zb, zs⟩ := parts_of_cell hz
    obtain ⟨⟨nf, np, nb, ns⟩, _⟩ := at_.empty
    have nf' : M.fields σ' r = [] := by
      rw [hσ']; exact none_take (absent_not_taken ht) _ _ nf
    simp only [Cell.leads, hf, nf', e₁, zp, np, e₂, zb, nb, e₃, zs, ns, followed, List.filter_nil] at hs
    rw [show Holds.refs ([] : List (Name × Value M)) = [] from rfl, List.nil_append] at hs
    simp only [Holds.refs, allRefs, List.flatMap_nil, List.append_nil] at hs
    obtain ⟨v, hv, hs⟩ := List.mem_flatMap.1 hs
    exact .inl (inList v hv s hs)
  · next hne => exact .inl (shut_after hM h hc (hr'.resolve_right hne) hx s hs)

theorem local_of_mem {n : Nat} {v : Value M} (h : v ∈ L.toList.drop n) : ∃ i, n ≤ i ∧ local? L i = v := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_drop] at hj
  refine ⟨n + j, Nat.le_add_right _ _, ?_⟩
  unfold local?
  rw [nth_eq, List.getD_eq_getElem?_getD, hj]; rfl

/-- A configuration `d` that a run comes to after the collection that ended in `c'` has nothing of `o`. -/
structure IsGone (o : Ref) (c' d : Config M H) : Prop where
  /-- No activation has it in a local that is still read. The algorithm that collects has the garbage in its first four locals until it returns, and reads none of them any more (`readsFrom`). -/
  frames : ∀ f ∈ d.frames, o ∉ still f
  context : o ∉ d.context
  agent : o ≠ d.agent
  host : o ∉ Holds.refs d.host
  /-- Nobody changed it. -/
  cell : cellAt d.store o = cellAt c'.store o

/-- So no other activation has it in any local. -/
theorem IsGone.not_in {o : Ref} {d : Config M H} (h : IsGone o c' d) {f : Frame M.toSorts} (hf : f ∈ d.frames) (hn : isAsking f = false) : o ∉ f.refs :=
  refs_still hn ▸ h.frames f hf

/-- spec 013 FR5 (§9.9.2, §9.9.3): **after a collection no run gets to what was out of reach.** `c` is a configuration in which `#collectGarbage` is about to take what was chosen, and `c'` the one after
that step. However the run goes on from there, nothing in it has a cell `o` that was not there for the agent (`IsGone`).

What it asks: the program keeps to `Keeps`, which is computed; the host gives away only what it was given (`HostKeeps`); both collect atomically, as §9.9.3 wants it (`CollectsAtomically`); the run began
where no collection was at its last steps (`AtRest`), as the first one of an agent does and each job after it; and the store is as the algorithms of the standard leave it (`Collectable`).

The run is one of a single agent. Where several share a store, what the others do in between is not in it. -/
theorem never_again (hM : CellLaws M) (hA : AnswersAdd M) (hP : Keeps P) (hH : Reach.HostKeeps H) (hJ : CollectsAtomically P H) (none_ : M.limits.error? n%"garbage" collector = none)
    (hl : fetch P collector 6 = some ⟨p, takes⟩) (rest : AtRest c₀) {cs₀ : List H.Choice} (before : Reaches P H c₀ cs₀ c) (at_ : AboutToTake c L dst fs home held chosen list)
    (hc : Collectable home c.store (roots fs c.context c.agent ++ Val.refsOfList (M.elems c.store held)) (M.elems c.store chosen) c.agent)
    {x : Option H.Choice} (h : Step P H c x c') {cs : List H.Choice} {d : Config M H} (run : Reaches P H c' cs d)
    {o : Ref} (ho : Has c.store o) (out : ¬There c fs home held chosen o) (hne : o ≠ list) : IsGone o c' d := by
  have quiet (r : Ref) : NoneAsks (M.suspended c.store r) := (reaches_fine hP hH before (rest.fine hM hA) fun _ _ => hJ rest).1.good.2.2 r (.inl trivial)
  have calm : ∀ cs e, Reaches P H c' cs e → Reach.IsCalm P e := fun _ _ after => hJ rest (reaches_append before (.step h after))
  obtain ⟨registries, σ', hcol, rfl⟩ := taking none_ hl at_.frames at_.one at_.three at_.four at_.home h
  have shut : Shut hidden (fun r => There c fs home held chosen r ∨ r = list) (M.setElems σ' list (M.elems σ' list ++ registries.map .obj)) := shut_there hM hcol hc at_
  obtain ⟨t, ht, hσ', _⟩ := take_of_collect hcol
  have less : HoldsLess c.store σ' := hσ' ▸ holdsLess_take _ _
  generalize hσ₁ : M.setElems σ' list (M.elems σ' list ++ registries.map (.obj · : Ref → Value M)) = σ₁ at shut run calm
  have change := hM.setElems σ' list (M.elems σ' list ++ registries.map (.obj · : Ref → Value M))
  rw [hσ₁] at change
  have hnext : next σ₁ = next c.store := by rw [change.next, hσ', next_take hM]
  have has {r : Ref} (hr : Has c.store r) : Has σ₁ r := by unfold Has; rw [hnext]; exact hr
  have fields (r : Ref) : M.fields σ₁ r = M.fields σ' r := by
    have at_ : ∀ υ : M.Store, M.fields υ r = ((cellAt υ r).map (·.fields)).getD [] := fun υ => by
      unfold cellAt
      cases hk : M.kind υ r with
      | none => exact congrArg Contents.fields (M.laws.contents_none υ r hk)
      | some k => rfl
    rw [at_, at_, change.cells r]
    split
    · cases cellAt σ' r <;> rfl
    · rfl
  have field (r : Ref) (f : Name) : M.field σ₁ r f = M.field σ' r f := by rw [M.laws.fields_eq, M.laws.fields_eq, fields]
  have waits (r : Ref) : NoneAsks (M.suspended σ₁ r) := by
    have hw : NoneAsks (M.suspended σ' r) := hσ' ▸ suspended_take hM _ _ r (quiet r)
    rw [suspended_at] at hw
    rw [suspended_at, change.cells r]
    split
    · revert hw; cases cellAt σ' r <;> exact id
    · exact hw
  have noField : M.fields σ₁ list = [] := by rw [fields, hσ']; exact none_take (absent_not_taken ht) _ _ at_.empty.1.1
  have once {r : Ref} (hr : There c fs home held chosen r ∨ r = list) : Once σ₁ r := by
    unfold Once
    rcases hr with hr | rfl
    · rw [fields, hσ']; exact once_take _ _ (hc.once r hr)
    · rw [noField]; exact List.nodup_nil
  have kept {r : Ref} {f : Name} (hf : f = n%"Intrinsics" ∨ f = n%"UnregisterToken") : M.field σ₁ r f = M.field c.store r f := by
    rw [field]
    rcases less.field r f with h | ⟨_, h⟩
    · exact h
    · rcases hf with rfl | rfl <;> rcases h with h | h | h <;> exact absurd h (by decide)
  -- All that is in the fields of a cell without a token is there.
  have whole {r : Ref} (hr : There c fs home held chosen r ∨ r = list) (hk : Has c.store r ∧ (M.field c.store r n%"UnregisterToken").refs = []) :
      WholeIn (AndNew (fun r => There c fs home held chosen r ∨ r = list) σ₁) σ₁ r := by
    refine ⟨has hk.1, fun s hs => .inl ?_⟩
    obtain ⟨⟨f, v⟩, hq, hs'⟩ := List.mem_flatMap.1 hs
    obtain ⟨y, hy, he⟩ := cell_of_fields hq
    refine shut hr hy s (List.mem_append_left _ (List.mem_flatMap.2 ⟨(f, v), List.mem_filter.2 ⟨he ▸ hq, ?_⟩, hs'⟩))
    cases hh : hidden f with
    | false => rfl
    | true =>
      have hf : f = n%"UnregisterToken" := Nat.eq_of_beq_eq_true hh
      subst hf
      have := field_of_mem (once hr) hq
      rw [kept (.inr rfl)] at this
      have hs'' : s ∈ v.refs := hs'
      rw [← this, hk.2] at hs''; cases hs''
  have root {r : Ref} (hr : r ∈ roots fs c.context c.agent ++ Val.refsOfList (M.elems c.store held)) : There c fs home held chosen r := .staying (.root hr)
  have agent : There c fs home held chosen c.agent := root (List.mem_append_left _ (List.mem_append_left _ (.head _)))
  have fine : (Reach.from hM hA (fun r => There c fs home held chosen r ∨ r = list) σ₁).Fine
      ({ tick c with frames := .alg collector 7 L dst :: fs, store := σ₁ } : Config M H) := by
    refine ⟨⟨.refl shut, fun r is hr hm => ?_, fun r _ => waits r⟩, ?_, fun r hr => .inl (.inl (root (List.mem_append_left _ (List.mem_append_left _ (.tail _ hr))))), .inl (.inl agent),
      whole (.inl agent) (hc.tokens _ (.inl rfl)), fun r hr => ?_⟩
    · rw [andNew_self] at hr
      have hm' := field_of_mem (once hr) hm
      have hm'' := (kept (.inl rfl)).symm.trans hm'
      rcases hr with hr | rfl
      · obtain ⟨y, hy, he⟩ := cell_of_fields hm
        refine whole (shut (.inl hr) hy is (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨he ▸ hm, rfl⟩, .head _⟩))) (hc.tokens is (.inr ⟨r, hr, hm''⟩))
      · rw [noField] at hm; cases hm
    · rw [Reach.in_cons, Reach.in_activation, readsFrom_asking rfl (Nat.le_refl _)]
      refine ⟨Reach.in_list.2 fun v hv r hr => .inl ?_, Reach.in_list.2 fun f hf r hr => .inl (.inl (root (List.mem_append_left _ (List.mem_append_right _ (mem_addFrames.2 (.inl ⟨f, hf, still_sub hr⟩))))))⟩
      obtain ⟨i, hi, rfl⟩ := local_of_mem hv
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · have hr' : r ∈ (local? L 4).refs := hr
        rw [at_.four] at hr'; exact .inr (List.mem_singleton.1 hr')
      · have hr' : r ∈ (local? L i).refs := hr
        rw [at_.others i hi] at hr'; cases hr'
    · obtain ⟨v, hv, hr⟩ := at_.host r hr
      exact .inl (.inl (root (List.mem_append_right _ (Val.mem_refsOfList.2 ⟨v, hv, hr⟩))))
  have done := reaches_fine hP hH run fine calm
  have no (hn : AndNew (fun r => There c fs home held chosen r ∨ r = list) σ₁ d.store o) : False := hn.elim (fun hn => hn.elim out hne) fun hn => hn.1 (has ho)
  exact ⟨fun f hf h => no (Reach.in_list.1 done.1.frames f hf o h), fun h => no (done.1.context o h), fun h => no (h ▸ done.1.agent), fun h => no (done.1.host o h),
    done.1.good.1.others o (has ho) fun hn => hn.elim out hne⟩

end

end Ecma.Machine.Addresses
