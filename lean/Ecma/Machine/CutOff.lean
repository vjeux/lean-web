import Ecma.Machine.Garbage

/-!
# After a collection nothing leads to what it took

`collect_cuts_off` (spec 013 FR5): what a program can get to refers only to what it can get to, once a collection has emptied what it took, also where it holds something weakly. Before the collection
that is not so: a WeakRef leads to its target. One field is left out, [[UnregisterToken]]: §9.9.3 leaves it as it is, and it is read only to compare it (§26.2.3.3).
-/

namespace Ecma.Machine.Garbage

variable {M : Model} {σ σ' : M.Store} {home : Name}

/-- What is there for an agent: what `Staying` says, and the Lists and entries of its WeakMaps and WeakSets. -/
inductive Around (home : Name) (σ : M.Store) (roots : List Ref) (stays : Value M → Prop) : Ref → Prop where
  | staying {r} (h : Staying home σ roots stays r) : Around home σ roots stays r
  | list {m f l} (h : Staying home σ roots stays m) (hf : f = n%"WeakMapData" ∨ f = n%"WeakSetData") (hl : M.field σ m f = .list l) : Around home σ roots stays l
  | entry {m p} (h : Staying home σ roots stays m) (hp : p ∈ entriesOf σ m) : Around home σ roots stays p

/-- Nothing but elements is in a List, and nothing but two fields in an entry of a WeakMap. -/
def OnlyElems (σ : M.Store) (l : Ref) : Prop := M.fields σ l = [] ∧ M.props σ l = [] ∧ M.bindings σ l = [] ∧ M.suspended σ l = []
def OnlyEntry (σ : M.Store) (p : Ref) : Prop :=
  (∀ q ∈ M.fields σ p, q.1 = n%"Key" ∨ q.1 = n%"Value" ∨ q.2.refs = []) ∧ M.elems σ p = [] ∧ M.props σ p = [] ∧ M.bindings σ p = [] ∧ M.suspended σ p = []

/-- What the algorithms put into the weak places of what is at an address. -/
structure WellHeld (σ : M.Store) (r : Ref) : Prop where
  target : (M.field σ r n%"WeakRefTarget").refs = [] ∨ isTarget (M.field σ r n%"WeakRefTarget") = true
  map : (M.field σ r n%"WeakMapData").refs = [] ∨ ∃ l, M.field σ r n%"WeakMapData" = .list l ∧ OnlyElems σ l ∧ ∀ v ∈ M.elems σ l, v.refs = [] ∨ ∃ p, v = .record p
  set : (M.field σ r n%"WeakSetData").refs = [] ∨ ∃ l, M.field σ r n%"WeakSetData" = .list l ∧ OnlyElems σ l ∧ ∀ v ∈ M.elems σ l, v.refs = [] ∨ isTarget v = true
  entries : ∀ p ∈ entriesOf σ r, OnlyEntry σ p ∧
    (isTarget (M.field σ p n%"Key") = true ∨ (M.field σ p n%"Key").refs = [] ∧ (M.field σ p n%"Value").refs = [])

/-! ## A key goes with its value -/

/-- Where a key was emptied, the value beside it was, too. -/
def WithValue (σ σ' : M.Store) : Prop := ∀ p, M.field σ' p n%"Key" = M.field σ p n%"Key" ∨ (M.field σ' p n%"Value").refs = []

theorem withValue_trans {σ₁ σ₂ σ₃ : M.Store} (h : WithValue σ₁ σ₂) (h' : WithValue σ₂ σ₃) (less : HoldsLess σ₂ σ₃) : WithValue σ₁ σ₃ := fun p => by
  rcases h' p with h₂ | h₂
  · rcases h p with h₁ | h₁
    · exact .inl (h₂.trans h₁)
    · rcases less.field p n%"Value" with hv | ⟨hv, _⟩
      · exact .inr (by rw [hv]; exact h₁)
      · exact .inr (by rw [hv]; rfl)
  · exact .inr h₂

theorem withValue_of_keys {σ₁ σ₂ : M.Store} (h : ∀ p, M.field σ₂ p n%"Key" = M.field σ₁ p n%"Key") : WithValue σ₁ σ₂ := fun p => .inl (h p)

theorem withValue_emptyTarget {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : WithValue σ (emptyTarget isTaken r σ) := withValue_of_keys fun p => by
  unfold emptyTarget
  split
  · exact (field_emptyField (g := n%"Key")).elim id fun h => absurd h.2.1 (by decide)
  · rfl

theorem withValue_emptySet {isTaken : Value M → Bool} (r : Ref) (σ : M.Store) : WithValue σ (emptySet isTaken r σ) := withValue_of_keys fun p => by
  unfold emptySet
  split
  · next l _ =>
    split
    · next k _ hk =>
      have := congrArg Contents.fields (M.laws.setElems_eq σ l (emptyMembers isTaken (M.elems σ l)) (by rw [hk]; simp) p)
      rw [M.laws.fields_eq, M.laws.fields_eq]
      refine congrArg (fun fs => (find? n%"Key" fs).getD .absent) (this.trans ?_)
      split
      · next h => rw [h]; rfl
      · rfl
    · rfl
  · rfl

theorem withValue_emptyEntries {isTaken : Value M → Bool} : ∀ (ps : List Ref) (σ : M.Store), WithValue σ (emptyEntries isTaken ps σ)
  | [], _ => fun _ => .inl rfl
  | p :: ps, σ => by
    rw [emptyEntries]
    refine withValue_trans (fun q => ?_) (withValue_emptyEntries ps _) (holdsLess_emptyEntries ps _)
    split
    · rcases field_emptyField (σ := emptyField p n%"Key" σ) (r := p) (s := q) (f := n%"Value") (g := n%"Key") with h | h
      · rw [h]
        rcases field_emptyField (σ := σ) (r := p) (s := q) (f := n%"Key") (g := n%"Key") with h | ⟨rfl, _, _⟩
        · exact .inl h
        · refine .inr ?_
          rcases emptyField_same (σ := emptyField q n%"Key" σ) (p := q) (f := n%"Value") with h | h <;> (rw [h]; rfl)
      · exact absurd h.2.1 (by decide)
    · exact .inl rfl

theorem withValue_take {isTaken : Value M → Bool} : ∀ (rs : List Ref) (σ : M.Store), WithValue σ (take isTaken rs σ)
  | [], _ => fun _ => .inl rfl
  | r :: rs, σ =>
    withValue_trans (withValue_trans (withValue_trans (withValue_emptyTarget r σ) (withValue_emptySet r _) (holdsLess_emptySet r _)) (withValue_emptyEntries _ _) (holdsLess_emptyEntries _ _))
      (withValue_take rs _) (holdsLess_take rs _)

/-! ## An entry stays in its List -/

/-- An entry of a WeakMap is a Record in its List. -/
def HasEntry (σ : M.Store) (r p : Ref) : Prop := ∃ l, M.field σ r n%"WeakMapData" = .list l ∧ .record p ∈ M.elems σ l

theorem HasEntry.mem {r p : Ref} (h : HasEntry σ r p) : p ∈ entriesOf σ r := by
  obtain ⟨l, hl, hp⟩ := h
  unfold entriesOf; rw [hl]; exact Val.mem_refsOfList.2 ⟨_, hp, .head _⟩

theorem WellHeld.hasEntry {r p : Ref} (hw : WellHeld σ r) (hp : p ∈ entriesOf σ r) : HasEntry σ r p := by
  rcases hw.map with h | ⟨l, hl, _, he⟩
  · unfold entriesOf at hp
    split at hp
    · next hl => rw [hl] at h; cases h
    · cases hp
  · unfold entriesOf at hp; rw [hl] at hp
    obtain ⟨v, hv, hpv⟩ := Val.mem_refsOfList.1 hp
    rcases he v hv with h | ⟨q, rfl⟩
    · rw [h] at hpv; cases hpv
    · cases List.mem_singleton.1 hpv; exact ⟨l, hl, hv⟩

section
variable {isTaken : Value M → Bool}

theorem mem_emptyMembers_of {v : Value M} (hn : isTaken v = false) : ∀ {vs : List (Value M)}, v ∈ vs → v ∈ emptyMembers isTaken vs
  | w :: vs, h => by
    rw [emptyMembers]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hn]; exact .head _
    · exact .tail _ (mem_emptyMembers_of hn h)

theorem elems_emptyTarget {r l : Ref} : M.elems (emptyTarget isTaken r σ) l = M.elems σ l := by
  unfold emptyTarget
  split
  · exact elems_emptyField
  · rfl

theorem elems_emptyEntries {l : Ref} : ∀ (ps : List Ref) (σ : M.Store), M.elems (emptyEntries isTaken ps σ) l = M.elems σ l
  | [], _ => rfl
  | p :: ps, σ => by
    rw [emptyEntries, elems_emptyEntries ps]
    split
    · rw [elems_emptyField, elems_emptyField]
    · rfl

theorem mem_emptySet {s l : Ref} {v : Value M} (hv : v ∈ M.elems σ l) (hs : M.field σ s n%"WeakSetData" = .list l → isTaken v = false) : v ∈ M.elems (emptySet isTaken s σ) l := by
  unfold emptySet
  split
  · next l' hl' =>
    split
    · next k _ hk =>
      have := congrArg Contents.elems (M.laws.setElems_eq σ l' (emptyMembers isTaken (M.elems σ l')) (by rw [hk]; simp) l)
      rw [show M.elems (M.setElems σ l' (emptyMembers isTaken (M.elems σ l'))) l = _ from this]
      split
      · next h => subst h; exact mem_emptyMembers_of (hs hl') hv
      · exact hv
    · exact hv
  · exact hv

/-- A collection leaves the entries of a WeakMap in its List: only the members of a WeakSet are replaced there, and these are no Records. -/
theorem hasEntry_take {σ₀ : M.Store} {r p : Ref} : ∀ (rs : List Ref) (σ : M.Store), HoldsLess σ₀ σ →
    (∀ s ∈ rs, ∀ l, M.field σ₀ s n%"WeakSetData" = .list l → ∀ v ∈ M.elems σ₀ l, v.refs = [] ∨ isTarget v = true) → HasEntry σ r p → HasEntry (take isTaken rs σ) r p
  | [], _, _, _, h => h
  | s :: rs, σ, less, hset, ⟨l, hl, hp⟩ => by
    rw [take]
    have less' := (holdsLess_emptyTarget (isTaken := isTaken) s σ).trans <| (holdsLess_emptySet (isTaken := isTaken) s _).trans <|
      holdsLess_emptyEntries (isTaken := isTaken) (entriesOf σ s) (emptySet isTaken s (emptyTarget isTaken s σ))
    refine hasEntry_take rs _ (less.trans less') (fun s hs => hset s (.tail _ hs)) ⟨l, ?_, ?_⟩
    · rcases less'.field r n%"WeakMapData" with h | ⟨_, h | h | h⟩
      · rw [h]; exact hl
      all_goals exact absurd h (by decide)
    · rw [elems_emptyEntries]
      refine mem_emptySet (by rw [elems_emptyTarget]; exact hp) fun hs => absurd ?_ (fun h : False => h)
      have hs₀ : M.field σ₀ s n%"WeakSetData" = .list l := by
        rcases (less.trans (holdsLess_emptyTarget (isTaken := isTaken) s σ)).field s n%"WeakSetData" with h | ⟨_, h | h | h⟩
        · rw [← h]; exact hs
        all_goals exact absurd h (by decide)
      rcases less.elems l _ hp with h | h
      · rcases hset s (.head _) l hs₀ _ h with h | h <;> cases h
      · cases h

end

theorem holders_staying {roots : List Ref} {chosen : List (Value M)} {t : Taking M} (h : together home σ roots chosen = some t) :
    ∀ r ∈ t.holders, Staying home σ roots (NotChosen chosen) r := by
  unfold together at h
  cases hF : staying home σ roots fun v => !(Marks.addAll (Val.refsOfList chosen) (.new σ)).hasAny v with
  | none => simp only [hF] at h; cases h
  | some F =>
    simp only [hF] at h
    cases h
    exact fun r hr => ((staying_from hF).1.aliveHolders r (List.mem_reverse.1 hr)).mono fun _ _ _ hy => notAsked_iff.1 hy

/-! ## What is left -/

theorem mem_fields_of {r : Ref} {f : Name} {s : Ref} (h : s ∈ (M.field σ r f).refs) : ∃ v, (f, v) ∈ M.fields σ r ∧ s ∈ v.refs := by
  rw [M.laws.fields_eq] at h
  generalize M.fields σ r = fs at h
  induction fs with
  | nil => cases h
  | cons p fs ih =>
    obtain ⟨g, w⟩ := p
    rw [find?] at h
    split at h
    · next heq => rw [Nat.beq_eq] at heq; subst heq; exact ⟨w, .head _, h⟩
    · obtain ⟨v, hv, hs⟩ := ih h; exact ⟨v, .tail _ hv, hs⟩

/-- spec 013 FR5 (§9.9.2, §9.9.3): after a collection all that is there for the agent refers only to what is there for it, also by what it holds weakly. So nothing that was taken can be got to again.
`near` says that no Record of another agent is there, whose objects nobody looks at here. -/
theorem collect_cuts_off {roots : List Ref} {chosen : List (Value M)} {registries : List Ref} (h : collect home σ roots chosen = some (registries, σ'))
    (well : ∀ r, Staying home σ roots (NotChosen chosen) r → WellHeld σ r) (near : ∀ r, Staying home σ roots (NotChosen chosen) r → isForeign home σ r = false) {r : Ref}
    (hr : Around home σ roots (NotChosen chosen) r) :
    (∀ f, f ≠ n%"UnregisterToken" → ∀ s ∈ (M.field σ' r f).refs, Around home σ roots (NotChosen chosen) s) ∧
    (∀ v ∈ M.elems σ' r, ∀ s ∈ v.refs, Around home σ roots (NotChosen chosen) s) ∧
    (∀ p ∈ M.props σ r, ∀ s, s ∈ p.1.val.refs ∨ s ∈ p.2.refs → Around home σ roots (NotChosen chosen) s) ∧
    (∀ b ∈ M.bindings σ r, ∀ s ∈ b.2.refs, Around home σ roots (NotChosen chosen) s) ∧
    (∀ g ∈ M.suspended σ r, ∀ s ∈ g.refs, Around home σ roots (NotChosen chosen) s) := by
  obtain ⟨t, ht, emptied, _⟩ := collect_spec h
  have ht₀ := ht
  have hσ' : σ' = take t.isTaken t.holders σ := by
    unfold collect at h; rw [ht] at h; cases h; rfl
  have less : HoldsLess σ σ' := hσ' ▸ holdsLess_take _ _
  have withValue : WithValue σ σ' := hσ' ▸ withValue_take _ _
  obtain ⟨hT, hW, hH⟩ := together_spec ht
  have notTaken {v : Value M} (hv : v.refs = []) : t.isTaken v = false := by
    cases hn : t.isTaken v with
    | false => rfl
    | true => obtain ⟨⟨o, ho, _⟩, _⟩ := hT v hn; rw [hv] at ho; cases ho
  have keeps {r s : Ref} (hr : Staying home σ roots (NotChosen chosen) r) (hs : Refers σ r s) : Staying home σ roots (NotChosen chosen) s := .keeps hr ⟨near r hr, hs⟩
  -- What is still held weakly leads to nothing that was taken.
  have left {m : Ref} {v : Value M} (hm : Staying home σ roots (NotChosen chosen) m) (hv : v ∈ held σ' m) {s : Ref} (hs : s ∈ v.refs) : Staying home σ roots (NotChosen chosen) s := by
    have hv₀ := less.held hv
    rcases hW m v hm hv₀ with ht | ha
    · have := take_all (notTaken rfl) (notTaken rfl) t.holders σ m (hH m hm (isHolder_of_held hv₀)) v (hσ' ▸ hv)
      rw [ht] at this; cases this
    · exact ha s hs
  have sub {r : Ref} {f : Name} {s : Ref} (hs : s ∈ (M.field σ' r f).refs) : M.field σ' r f = M.field σ r f := by
    rcases less.field r f with h | ⟨h, _⟩
    · exact h
    · rw [h] at hs; cases hs
  cases hr with
  | staying hr =>
    have hw := well r hr
    refine ⟨fun f hf s hs => ?_, fun v hv s hs => ?_, fun p hp s hs => .staying (keeps hr (.prop hp hs)), fun b hb s hs => .staying (keeps hr (.binding hb hs)),
      fun g hg s hs => .staying (keeps hr (.frame hg hs))⟩
    · have hsame := sub hs
      cases hk : isWeak f with
      | false =>
        rw [hsame] at hs
        obtain ⟨v, hv, hs⟩ := mem_fields_of hs
        exact .staying (keeps hr (.field hv hk hs))
      | true =>
        unfold isWeak at hk
        simp only [Bool.or_eq_true, Nat.beq_eq] at hk
        rcases hk with ((rfl | rfl) | rfl) | rfl
        · refine .staying (left hr (v := M.field σ' r n%"WeakRefTarget") (List.mem_filter.2 ⟨.head _, ?_⟩) hs)
          rw [hsame] at hs ⊢
          exact hw.target.resolve_left fun h => by rw [h] at hs; cases hs
        · exact absurd rfl hf
        · rw [hsame] at hs
          rcases hw.map with h | ⟨l, hl, _⟩
          · rw [h] at hs; cases hs
          · have := hl ▸ hs; rw [show (Val.list l : Value M).refs = [l] from rfl, List.mem_singleton] at this
            exact this ▸ .list hr (.inl rfl) hl
        · rw [hsame] at hs
          rcases hw.set with h | ⟨l, hl, _⟩
          · rw [h] at hs; cases hs
          · have := hl ▸ hs; rw [show (Val.list l : Value M).refs = [l] from rfl, List.mem_singleton] at this
            exact this ▸ .list hr (.inr rfl) hl
    · rcases less.elems r v hv with hv | rfl
      · exact .staying (keeps hr (.elem hv hs))
      · cases hs
  | @list m f _ hm hf hl =>
    have hw := well m hm
    have only : OnlyElems σ r := by
      rcases hf with rfl | rfl
      · rcases hw.map with h | ⟨l', hl', h, _⟩
        · rw [hl] at h; cases h
        · rw [hl] at hl'; cases hl'; exact h
      · rcases hw.set with h | ⟨l', hl', h, _⟩
        · rw [hl] at h; cases h
        · rw [hl] at hl'; cases hl'; exact h
    obtain ⟨nf, np, nb, ns⟩ := only
    refine ⟨fun f _ s hs => ?_, fun v hv s hs => ?_, by rw [np]; nofun, by rw [nb]; nofun, by rw [ns]; nofun⟩
    · rw [sub hs, M.laws.fields_eq, nf] at hs; cases hs
    · rcases hf with rfl | rfl
      · rcases less.elems r v hv with hv | rfl
        · refine .entry hm ?_
          unfold entriesOf; rw [hl]; exact Val.mem_refsOfList.2 ⟨v, hv, hs⟩
        · cases hs
      · rcases hw.set with h | ⟨l', hl', _, he⟩
        · rw [hl] at h; cases h
        · rw [hl] at hl'; cases hl'
          have hf' : M.field σ' m n%"WeakSetData" = .list r := by
            rcases less.field m n%"WeakSetData" with h | ⟨_, h | h | h⟩
            · rw [h]; exact hl
            all_goals exact absurd h (by decide)
          have htarget : isTarget v = true := by
            rcases less.elems r v hv with hv | rfl
            · exact (he v hv).resolve_left fun h => by rw [h] at hs; cases hs
            · cases hs
          refine .staying (left hm (v := v) (List.mem_filter.2 ⟨List.mem_append_left _ (.tail _ ?_), htarget⟩) hs)
          rw [hf']; exact hv
  | @entry m _ hm hp =>
    have hw := well m hm
    obtain ⟨⟨nf, ne, np, nb, ns⟩, hkey⟩ := hw.entries r hp
    refine ⟨fun f _ s hs => ?_, fun v hv s hs => ?_, by rw [np]; nofun, by rw [nb]; nofun, by rw [ns]; nofun⟩
    · have hsame := sub hs
      rw [hsame] at hs
      obtain ⟨v, hv, hsv⟩ := mem_fields_of hs
      -- The key that is still there is one that the program can get to.
      have keyStays {k : Ref} (hk : M.field σ' r n%"Key" = M.field σ r n%"Key") (ht : isTarget (M.field σ r n%"Key") = true) (hkr : k ∈ (M.field σ r n%"Key").refs) :
          Staying home σ roots (NotChosen chosen) k := by
        have hE : HasEntry σ' m r := hσ' ▸ hasEntry_take t.holders σ .refl (fun s hs l hl v hv => by
          rcases (well s (holders_staying ht₀ s hs)).set with h | ⟨l', hl', _, he⟩
          · rw [hl] at h; cases h
          · rw [hl] at hl'; cases hl'; exact he v hv) (hw.hasEntry hp)
        exact left hm (v := M.field σ' r n%"Key") (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map.2 ⟨r, hE.mem, rfl⟩), by rw [hk]; exact ht⟩) (by rw [hk]; exact hkr)
      rcases nf _ hv with rfl | rfl | h
      · rcases hkey with ht | ⟨h, _⟩
        · exact .staying (keyStays hsame ht hs)
        · rw [h] at hs; cases hs
      · rcases hkey with ht | ⟨_, h⟩
        · rcases withValue r with hk | h
          · obtain ⟨k, hkr⟩ := refs_of_isTarget ht
            have hk' : k ∈ (M.field σ r n%"Key").refs := by rw [hkr]; exact .head _
            exact .staying (.value hm hp hk' (keyStays hk ht hk') hs)
          · rw [hsame] at h; rw [h] at hs; cases hs
        · rw [h] at hs; cases hs
      · rw [h] at hsv; cases hsv
    · rcases less.elems r v hv with hv | rfl
      · rw [ne] at hv; cases hv
      · cases hs

end Ecma.Machine.Garbage
