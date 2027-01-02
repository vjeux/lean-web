import Ecma.Machine.Garbage
import Ecma.Machine.Addresses.Gives

/-!
# The search for garbage goes no further either

It begins at what is used, and what it finds is held weakly by something that it came to. So also an object that nobody can get to any more but through a WeakRef is one that could be got to, when what
is held weakly counts, as it does after a collection (spec 013 FR5).
-/

namespace Ecma.Machine.Addresses.Reach

open Ecma Ecma.Machine Ecma.Machine.Garbage

variable {M : Model} {G : Reach M} {σ τ : M.Store} {home : Name} (hV : G.V = afterwards)
include hV

theorem weak_in {r : Ref} {f : Name} (hσ : G.Good σ) (hr : G.Has σ r) (hf : afterwards.hides f = false) : G.In σ (M.field σ r f) := seen_in hσ hr (by rw [hV]; exact hf)

theorem kept_full {fs : List (Frame M.toSorts)} (h : G.Kept σ fs) (hn : NoneAsks fs) : G.Full σ fs := fun t ht => by
  obtain ⟨f, hf, ht⟩ := List.mem_flatMap.1 ht
  exact h t (by rw [hV]; exact List.mem_flatMap.2 ⟨f, hf, refs_still (hn f hf) ht⟩)

theorem suspended_full {r : Ref} (hσ : G.Good σ) (hr : G.Has σ r) : G.Full σ (M.suspended σ r) := kept_full hV (suspended_in hσ hr) (by have := G.waits hσ hr; rw [hV] at this; exact this)

theorem refers_has (hσ : G.Good σ) {r s : Ref} (hr : G.Has σ r) (h : Refers σ r s) : G.Has σ s := by
  cases h with
  | @field f v h hw hs => have := followed_in.1 (fields_in hσ hr) _ h (by rw [hV, ← Bool.not_eq_true]; intro he; rw [show f = _ from Nat.eq_of_beq_eq_true he] at hw; cases hw); rw [in_field] at this; exact this s hs
  | @elem v h hs => exact in_list.1 (elems_in hσ hr) _ h s hs
  | @prop k p h hs =>
    have := in_list.1 (props_in hσ hr) _ h
    rw [in_pair] at this
    exact hs.elim (this.1 s) (this.2 s)
  | @binding n b h hs => exact bindings_in hσ hr h s hs
  | @frame f h hs => exact suspended_full hV hσ hr s (List.mem_flatMap.2 ⟨f, h, hs⟩)

theorem entriesOf_all (hσ : G.Good σ) {map : Ref} (hr : G.Has σ map) : G.All σ (entriesOf σ map) := by
  unfold entriesOf
  split
  · next es h =>
    have hl := weak_in hV (f := n%"WeakMapData") hσ hr (by decide)
    rw [h, in_listRef] at hl
    exact fun r hr => elems_in hσ hl r (mem_refs_vals.2 hr)
  · rw [all_nil]; trivial

omit hV in
theorem roots_all {callers : List (Frame M.toSorts)} {context : List Ref} {agent : Ref} (hf : G.Full σ callers) (hc : G.All σ context) (ha : G.Has σ agent) :
    G.All σ (Garbage.roots callers context agent) := by
  unfold Garbage.roots
  rw [List.cons_append, all_cons, all_append]
  refine ⟨ha, hc, fun r hr => ?_⟩
  rcases mem_addFrames.1 hr with ⟨f, h, hr⟩ | hr
  · exact hf r (List.mem_flatMap.2 ⟨f, h, hr⟩)
  · cases hr

omit hV in
theorem refs_all {vs : List (Value M)} (h : G.In σ vs) : G.All σ (Val.refsOfList vs) := fun r hr => h r (mem_refs_vals.2 hr)

omit hV in
theorem elemsOf_in (hσ : G.Good σ) {v : Value M} (hv : G.In σ v) : G.In σ (elemsOf σ v) := by
  unfold elemsOf
  split
  · rw [in_listRef] at hv; exact elems_in hσ hv
  · rw [in_nil]; trivial

theorem held_in (hσ : G.Good σ) {r : Ref} (hr : G.Has σ r) : G.In σ (held σ r) := by
  unfold held
  refine in_filter ?_
  rw [List.cons_append, in_cons, in_append, in_map]
  exact ⟨weak_in hV hσ hr (by decide), elemsOf_in hσ (weak_in hV hσ hr (by decide)), fun p hp => field_in hσ (entriesOf_all hV hσ hr p hp) (by decide)⟩

/-- What can be reached when some of what is held weakly is not taken can be got to, too. -/
theorem staying_has (hσ : G.Good σ) {roots : List Ref} {stays : Value M → Prop} (hr : G.All σ roots) {r : Ref} (h : Staying home σ roots stays r) : G.Has σ r := by
  induction h with
  | root h => exact hr _ h
  | keeps _ hs ih => exact refers_has hV hσ ih hs.2
  | value _ hp _ _ hs ih _ => exact field_in hσ (entriesOf_all hV hσ ih _ hp) (by decide) _ hs
  | weak _ hv _ hs ih => exact in_list.1 (held_in hV hσ ih) _ hv _ hs

theorem garbage_in (hσ : G.Good σ) {roots : List Ref} (hr : G.All σ roots) {vs : List (Value M)} (h : Garbage.garbage home σ roots = some vs) : G.In σ vs :=
  in_list.2 fun v hv => by
    obtain ⟨⟨r, hr', hv⟩, _⟩ := (garbage_spec h).1 v hv
    exact in_list.1 (held_in hV hσ (staying_has hV hσ hr hr')) v hv

/-! ## Taking them -/

omit hV in
theorem emptyField_goes (hσ : G.Good σ) {r : Ref} {f : Name} (hr : G.Has σ r) : G.Goes σ (emptyField r f σ) := by
  unfold emptyField
  split
  · exact setField_goes hσ hr (by unfold Garbage.empty; rw [in_enum]; trivial)
  · exact ⟨hσ, .refl σ⟩

omit hV in
theorem emptyTarget_goes (hσ : G.Good σ) {isTaken : Value M → Bool} {r : Ref} (hr : G.Has σ r) : G.Goes σ (emptyTarget isTaken r σ) := by
  unfold emptyTarget
  split
  · exact emptyField_goes hσ hr
  · exact ⟨hσ, .refl σ⟩

theorem emptySet_goes (hσ : G.Good σ) {isTaken : Value M → Bool} {r : Ref} (hr : G.Has σ r) : G.Goes σ (emptySet isTaken r σ) := by
  unfold emptySet
  split
  · next l h =>
    have hl := weak_in hV (f := n%"WeakSetData") hσ hr (by decide)
    rw [h, in_listRef] at hl
    split
    · refine setElems_goes hσ hl (in_list.2 fun v hv => ?_)
      rcases mem_emptyMembers hv with ⟨hv, _⟩ | rfl
      · exact in_list.1 (elems_in hσ hl) v hv
      · unfold Garbage.empty; rw [in_enum]; trivial
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

omit hV in
theorem emptyEntries_goes {isTaken : Value M → Bool} : ∀ {ps : List Ref} {σ : M.Store}, G.Good σ → G.All σ ps → G.Goes σ (emptyEntries isTaken ps σ)
  | [], σ, hσ, _ => ⟨hσ, .refl σ⟩
  | p :: ps, σ, hσ, hp => by
    rw [all_cons] at hp
    have h₁ : G.Goes σ (match isTaken (M.field σ p n%"Key") with | true => emptyField p n%"Value" (emptyField p n%"Key" σ) | false => σ) := by
      split
      · have h₁ := emptyField_goes (f := n%"Key") hσ hp.1
        have h₂ := emptyField_goes (f := n%"Value") h₁.1 (h₁.2.has hp.1)
        exact ⟨h₂.1, h₁.2.trans h₂.2⟩
      · exact ⟨hσ, .refl σ⟩
    have h₂ := emptyEntries_goes (isTaken := isTaken) (ps := ps) h₁.1 (h₁.2.all hp.2)
    exact ⟨h₂.1, h₁.2.trans h₂.2⟩

theorem take_goes {isTaken : Value M → Bool} : ∀ {rs : List Ref} {σ : M.Store}, G.Good σ → G.All σ rs → G.Goes σ (take isTaken rs σ)
  | [], σ, hσ, _ => ⟨hσ, .refl σ⟩
  | r :: rs, σ, hσ, hr => by
    rw [all_cons] at hr
    have h₁ := emptyTarget_goes (isTaken := isTaken) hσ hr.1
    have h₂ := emptySet_goes hV (isTaken := isTaken) h₁.1 (h₁.2.has hr.1)
    have l₂ := h₁.2.trans h₂.2
    have h₃ := emptyEntries_goes (isTaken := isTaken) h₂.1 (l₂.all (entriesOf_all hV hσ hr.1))
    have l₃ := l₂.trans h₃.2
    have h₄ := take_goes (isTaken := isTaken) h₃.1 (l₃.all hr.2)
    exact ⟨h₄.1, l₃.trans h₄.2⟩

theorem collect_goes (hσ : G.Good σ) {roots : List Ref} {chosen : List (Value M)} {registries : List Ref} (hr : G.All σ roots) (h : collect home σ roots chosen = some (registries, τ)) :
    G.Goes σ τ ∧ G.All σ registries := by
  unfold collect at h
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.1 h
  have hh : G.All σ t.holders := by
    obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact fun r h => staying_has hV hσ hr ((staying_from hF).1.aliveHolders r (List.mem_reverse.1 h))
  cases he
  exact ⟨take_goes hV hσ hh, all_filter hh⟩

section
variable {E : Env M} {args : List (Value M)} (hσ : G.Good σ) (hE : G.Around σ E) (ha : G.In σ args) (hc : G.Full σ E.callers)
include hσ hE ha hc hV

/-- A search for garbage begins at all activations below it, so these have to be looked at, too. -/
theorem garbage_gives : G.Gives σ (Machine.Prim.garbage E args σ) := by
  unfold Machine.Prim.garbage
  split
  · next held =>
    rw [in_cons, in_listRef] at ha
    split
    · split
      · next h => exact newList_gives hσ (garbage_in hV hσ (all_append.mpr ⟨roots_all hc hE.context hE.agent, refs_all (elems_in hσ ha.1)⟩) h)
      · exact ⟨hσ, .refl σ⟩
    · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

end

end Ecma.Machine.Addresses.Reach
