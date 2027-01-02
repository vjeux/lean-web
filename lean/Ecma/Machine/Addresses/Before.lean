import Ecma.Machine.Addresses.Taken
import Ecma.Machine.Act

/-!
# What an execution gets to before a collection

`never_again` is about a run after a collection. §9.9.2 asks about executions before it, in which everything that is held weakly is still there. So what is held weakly does not count here
(`beforehand`), and `Sound` says what an execution that is oblivious to some values keeps to: none of them can be got to, and it is known what the places have that hold something weakly.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine

/-! ## What counts -/

/-- Where a search in a WeakMap or a WeakSet has found nothing, the local that it used still has the last entry or member. Which one that is before an instruction, or behind the last one, and whether it is
one of a WeakSet. -/
def left (a : AlgId) (pc : Nat) : Option (Nat × Bool) :=
  match Nat.beq a n%"%WeakMap.prototype.get%" || Nat.beq a n%"%WeakMap.prototype.has%", Nat.beq a n%"%WeakMap.prototype.delete%", Nat.beq a n%"%WeakMap.prototype.set%",
    Nat.beq a n%"%WeakMap.prototype.getOrInsert%", Nat.beq a n%"%WeakMap.prototype.getOrInsertComputed%", Nat.beq a n%"%WeakSet.prototype.has%", Nat.beq a n%"%WeakSet.prototype.add%",
    Nat.beq a n%"%WeakSet.prototype.delete%", pc with
  | true, _, _, _, _, _, _, _, 8 | true, _, _, _, _, _, _, _, 9 | _, true, _, _, _, _, _, _, 10 | _, true, _, _, _, _, _, _, 11 => some (4, false)
  | _, _, true, _, _, _, _, _, 9 | _, _, _, true, _, _, _, _, 8 => some (5, false)
  | _, _, _, _, true, _, _, _, 11 | _, _, _, _, true, _, _, _, 12 | _, _, _, _, true, _, _, _, 13 | _, _, _, _, true, _, _, _, 16 => some (5, false)
  | _, _, _, _, _, true, _, _, 8 | _, _, _, _, _, true, _, _, 9 => some (4, true)
  | _, _, _, _, _, _, true, _, 8 | _, _, _, _, _, _, true, _, 9 | _, _, _, _, _, _, true, _, 10 | _, _, _, _, _, _, _, true, 9 | _, _, _, _, _, _, _, true, 10 => some (4, true)
  | _, _, _, _, _, _, _, _, _ => none

theorem left_start (a : AlgId) : left a 0 = none := by
  unfold left
  split <;> first | rfl | contradiction

/-- From instruction 3 on the algorithm that collects has the garbage in its first five locals, and then registries that lost something. -/
def isLooking (a : AlgId) (pc : Nat) : Bool := Nat.beq a collector && Nat.ble 3 pc

open Classical in
/-- How an execution is looked at before a collection. `O` are the addresses of the values that it is oblivious to, and `out` the addresses that are out of reach. What is held weakly is not followed. The
algorithm that collects may have anything in its first five locals, and registries that are out of reach in the others. What a search has left may be there; the last entry of a WeakMap is not in `O`. An activation that has the new List for the registries, and has not gone
through it, never waits. -/
noncomputable def beforehand (O out : Ref → Prop) : View where
  hides f := isAside f
  drops a pc i r := isLooking a pc && (Nat.blt i 5 || decide (out r)) || match left a pc with
    | some (x, isSet) => Nat.beq i x && (isSet || !decide (O r))
    | none => false
  busy a pc := Nat.beq a collector && (Nat.beq pc 6 || Nat.beq pc 7)
  few {f} h := by unfold isOpen; rw [h]; rfl
  rests {a} := Bool.and_false _

/-- These four are what it hides. -/
theorem aside_cases {f : Name} (h : isAside f = true) : f = n%"UnregisterToken" ∨ f = n%"WeakRefTarget" ∨ f = n%"WeakMapData" ∨ f = n%"WeakSetData" := by
  unfold isAside at h
  simpa only [Bool.or_eq_true, Nat.beq_eq, or_assoc] using h

/-- Somewhere all locals count: outside of the collector's last instructions, and where no search has left something. -/
theorem drops_nothing {O out : Ref → Prop} {a : AlgId} {pc : Nat} (h₁ : isLooking a pc = false) (h₂ : left a pc = none) (i : Nat) (r : Ref) : (beforehand O out).drops a pc i r = false := by
  show (isLooking a pc && (Nat.blt i 5 || _) || _) = false
  rw [h₁, h₂]; rfl

/-! ## What holds of each store -/

section
variable {M : Model}

/-- The addresses of some values. -/
def refsOf (S : Value M → Prop) (r : Ref) : Prop := ∃ v, S v ∧ r ∈ v.refs

/-- What may be in the List of a WeakMap when `T` can be got to: an entry that can be, or one whose key is a value that the execution is oblivious to, or ~empty~. -/
def FitsMap (S : Value M → Prop) (T : Ref → Prop) (σ : M.Store) (w : Value M) : Prop :=
  (∀ t ∈ w.refs, T t) ∨ ∃ p, w = .record p ∧ ¬refsOf S p ∧ Has σ p ∧ (S (M.field σ p n%"Key") ∨ M.field σ p n%"Key" = Garbage.empty)

/-- The same of a WeakSet. -/
def FitsSet (S : Value M → Prop) (T : Ref → Prop) (w : Value M) : Prop := (∀ t ∈ w.refs, T t) ∨ S w

/-- What may be held weakly, besides what can be got to. -/
def MayHold (S : Value M → Prop) (T : Ref → Prop) (σ : M.Store) (p : Name × Value M) : Prop :=
  p.1 = n%"UnregisterToken" ∨ p.1 = n%"WeakRefTarget" ∧ (S p.2 ∨ p.2 = Garbage.empty) ∨
  (p.1 = n%"WeakMapData" ∧ ∃ l, p.2 = .list l ∧ Has σ l ∧ ∀ w ∈ M.elems σ l, FitsMap S T σ w) ∨
  (p.1 = n%"WeakSetData" ∧ ∃ l, p.2 = .list l ∧ Has σ l ∧ ∀ w ∈ M.elems σ l, FitsSet S T w)

/-- What a store keeps to, when `T` can be got to by an execution that is oblivious to `S`. -/
structure Sound (S : Value M → Prop) (out T : Ref → Prop) (σ : M.Store) : Prop where
  /-- They are objects and symbols. -/
  targets : ∀ v, S v → Garbage.isTarget v = true
  shut : Shut (beforehand (refsOf S) out) T σ
  aside : AsideIn (beforehand (refsOf S) out) (MayHold S T σ) (fun _ => T) σ
  intrinsics : IntrinsicsIn (fun _ => T) σ
  waits : WaitsIn (beforehand (refsOf S) out) (fun _ => T) σ
  /-- None of these values can be got to, and they were there before. -/
  apart : ∀ r, refsOf S r → ¬T r
  old : ∀ r, refsOf S r → Has σ r
  there : ∀ r, T r → Has σ r
  /-- Whatever else has cells as a registry has them was out of reach before. -/
  rest : ∀ r, T r ∨ out r ∨ (M.field σ r n%"Cells").refs = []

variable {S : Value M → Prop} {out T : Ref → Prop} {σ τ : M.Store} {hM : CellLaws M} {hA : AnswersAdd M}

/-- What can be got to from such a store. -/
noncomputable abbrev now (hM : CellLaws M) (hA : AnswersAdd M) (S : Value M → Prop) (out T : Ref → Prop) (σ : M.Store) : Reach M := .fromIn hM hA (beforehand (refsOf S) out) (MayHold S T σ) T σ

theorem Sound.good (h : Sound S out T σ) : (now hM hA S out T σ).Good σ := by
  refine ⟨.refl h.shut, fun r is hr hm => ?_, fun r hr => ?_, fun r p hr hm hh => ?_⟩
  · rw [andNew_self] at hr
    have := h.intrinsics r is hr hm
    exact ⟨this.1, fun t ht => by rw [andNew_self]; exact this.2 t ht⟩
  · rw [andNew_self] at hr; exact h.waits r hr
  · rw [andNew_self] at hr ⊢; exact h.aside r p hr hm hh

theorem elems_of_cell {r : Ref} (h : cellAt τ r = cellAt σ r) : M.elems τ r = M.elems σ r := by
  have at_ : ∀ υ : M.Store, M.elems υ r = ((cellAt υ r).map (·.elems)).getD [] := fun υ => by
    unfold cellAt
    cases hk : M.kind υ r with
    | none => exact congrArg Contents.elems (M.laws.contents_none υ r hk)
    | some k => rfl
  rw [at_, at_, h]

theorem field_of_cell {r : Ref} {f : Name} (h : cellAt τ r = cellAt σ r) : M.field τ r f = M.field σ r f := by rw [M.laws.fields_eq, M.laws.fields_eq, fields_of_cell h]

/-- What may be held weakly still may be, when only what can be got to has changed. -/
theorem MayHold.on {T' : Ref → Prop} {p : Name × Value M} (h : MayHold S T σ p) (hT : ∀ r, T r → T' r) (has : ∀ r, Has σ r → Has τ r) (same : ∀ r, Has σ r → T r ∨ cellAt τ r = cellAt σ r) :
    (∀ t ∈ Holds.refs p, T' t) ∨ MayHold S T' τ p := by
  have one {l : Ref} (hl : p.2 = .list l) (ht : T l) : ∀ t ∈ Holds.refs p, T' t := fun t hm => by
    have hm : t ∈ p.2.refs := hm
    rw [hl] at hm; rw [List.mem_singleton.1 hm]; exact hT l ht
  rcases h with h | h | ⟨hf, l, hl, hh, he⟩ | ⟨hf, l, hl, hh, he⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rcases same l hh with ht | hc
    · exact .inl (one hl ht)
    · refine .inr (.inr (.inr (.inl ⟨hf, l, hl, has l hh, fun w hw => ?_⟩)))
      rw [elems_of_cell hc] at hw
      rcases he w hw with h | ⟨q, rfl, hq, hs, hk⟩
      · exact .inl fun t ht => hT t (h t ht)
      · rcases same q hs with ht | hc'
        · exact .inl fun t ht' => by rw [List.mem_singleton.1 ht']; exact hT q ht
        · exact .inr ⟨q, rfl, hq, has q hs, by rw [field_of_cell hc']; exact hk⟩
  · rcases same l hh with ht | hc
    · exact .inl (one hl ht)
    · refine .inr (.inr (.inr (.inr ⟨hf, l, hl, has l hh, fun w hw => ?_⟩)))
      rw [elems_of_cell hc] at hw
      exact (he w hw).imp (fun h t ht => hT t (h t ht)) id

theorem fields_none (hM : CellLaws M) {r : Ref} (h : ¬Has σ r) : M.fields σ r = [] := by
  refine Classical.byContradiction fun hn => h ?_
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨x, hx, _⟩ := cell_of_fields hp
  exact hM.below (by rw [hx]; exact Option.some_ne_none _)

/-- What goes no further than what can be got to keeps a store so. What is new can be got to then. -/
theorem Sound.next (h : Sound S out T σ) (hg : (now hM hA S out T σ).Good τ) : Sound S out (AndNew T σ τ) τ := by
  obtain ⟨ht, hi, hw, ha⟩ := hg
  have same (r : Ref) (hr : Has σ r) : T r ∨ cellAt τ r = cellAt σ r := (Classical.em (T r)).imp id (ht.others r hr)
  refine ⟨h.targets, ht.shut, fun r p hr hm hh => ?_, hi, hw, fun r hr hn => ?_, fun r hr => ht.has r (h.old r hr), fun r hr => hr.elim (fun hr => ht.has r (h.there r hr)) (·.2), fun r => ?_⟩
  · rcases ha r p hr hm hh with hp | hp
    · exact .inl hp
    · exact hp.on (fun _ => .inl) ht.has same
  · exact hn.elim (h.apart r hr) fun hn => hn.1 (h.old r hr)
  · by_cases hr : Has σ r
    · rcases same r hr with hr' | hc
      · exact .inl (.inl hr')
      · rw [field_of_cell hc]; exact (h.rest r).imp .inl id
    · by_cases hr' : Has τ r
      · exact .inl (.inr ⟨hr, hr'⟩)
      · exact .inr (.inr (by rw [field_of_none (fields_none hM hr')]; rfl))

/-- From the store `σ` to `τ` nothing is changed that was there, and what is new has no field. -/
structure Leaks (σ τ : M.Store) : Prop where
  old : ∀ r, Has σ r → Has τ r ∧ cellAt τ r = cellAt σ r
  new : ∀ r, ¬Has σ r → M.fields τ r = []

/-- If nobody gets to what is new, as much can be got to as before. -/
theorem Sound.leaks (h : Sound S out T σ) (hl : Leaks σ τ) : Sound S out T τ where
  targets := h.targets
  shut hr hx := by rw [(hl.old _ (h.there _ hr)).2] at hx; exact h.shut hr hx
  aside r p hr hm hh := by
    rw [fields_of_cell (hl.old _ (h.there _ hr)).2] at hm
    exact (h.aside r p hr hm hh).elim .inl fun hp => hp.on (fun _ h => h) (fun r hr => (hl.old r hr).1) fun r hr => .inr (hl.old r hr).2
  intrinsics r is hr hm := by
    rw [fields_of_cell (hl.old _ (h.there _ hr)).2] at hm
    have := h.intrinsics r is hr hm
    exact ⟨(hl.old _ this.1).1, by rw [fields_of_cell (hl.old _ this.1).2]; exact this.2⟩
  waits r hr := by rw [suspended_at, (hl.old _ (h.there _ hr)).2, ← suspended_at]; exact h.waits r hr
  apart := h.apart
  old r hr := (hl.old r (h.old r hr)).1
  there r hr := (hl.old r (h.there r hr)).1
  rest r := by
    by_cases hr : Has σ r
    · rw [field_of_cell (hl.old r hr).2]; exact h.rest r
    · exact .inr (.inr (by rw [field_of_none (hl.new r hr)]; rfl))

theorem Leaks.refl (hM : CellLaws M) (σ : M.Store) : Leaks σ σ := ⟨fun _ hr => ⟨hr, rfl⟩, fun _ => fields_none hM⟩

/-- A new List is one that nobody had, whatever is in it. -/
theorem leaks_list (hM : CellLaws M) (σ : M.Store) (k : Name) (vs : List (Value M)) :
    Leaks σ (M.setElems (M.alloc σ k []).2 (M.alloc σ k []).1 vs) ∧ ¬Has σ (M.alloc σ k []).1 ∧ Has (M.setElems (M.alloc σ k []).2 (M.alloc σ k []).1 vs) (M.alloc σ k []).1 := by
  have hn := has_alloc hM σ k []
  have hs := hM.setElems (M.alloc σ k []).2 (M.alloc σ k []).1 vs
  have has (r : Ref) : Has (M.setElems (M.alloc σ k []).2 (M.alloc σ k []).1 vs) r ↔ Has (M.alloc σ k []).2 r := by unfold Has; rw [hs.next]
  refine ⟨⟨fun r hr => ⟨(has r).2 ?_, ?_⟩, fun r hr => ?_⟩, hn.1, (has _).2 hn.2⟩
  · unfold Has; rw [hM.next_alloc]; exact Nat.lt_succ_of_lt hr
  · have hne : r ≠ (M.alloc σ k []).1 := fun e => hn.1 (e ▸ hr)
    rw [hs.cells, ite_eq_right hne, hM.alloc, ite_eq_right (by rw [← hM.alloc_next σ k []]; exact hne)]
  · refine Classical.byContradiction fun hf => ?_
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hf
    obtain ⟨x, hx, he⟩ := cell_of_fields hp
    rw [← he] at hp
    rw [hs.cells] at hx
    by_cases e : r = (M.alloc σ k []).1
    · rw [ite_eq_left e, hM.alloc, ite_eq_left (by rw [e]; exact hM.alloc_next σ k [])] at hx
      cases hx; cases hp
    · rw [ite_eq_right e, hM.alloc, ite_eq_right (by rw [← hM.alloc_next σ k []]; exact e)] at hx
      exact hr (hM.below (by rw [hx]; exact Option.some_ne_none _))

/-! ## What is changed where it is held weakly -/

/-- Only the elements of some cells are others. -/
structure ElemsOnly (σ τ : M.Store) : Prop where
  next : next τ = next σ
  fields : ∀ r, M.fields τ r = M.fields σ r
  rest : ∀ {r x}, cellAt τ r = some x → ∃ c, cellAt σ r = some c ∧ x = { c with elems := x.elems }

theorem ElemsOnly.of_changes {l : Ref} {f : Cell M → Cell M} (h : Changes σ τ l f) (hf : ∀ c, f c = { c with elems := (f c).elems }) : ElemsOnly σ τ where
  next := h.next
  fields r := by
    have at_ : ∀ υ : M.Store, M.fields υ r = ((cellAt υ r).map (·.fields)).getD [] := fun υ => by
      unfold cellAt
      cases hk : M.kind υ r with
      | none => exact congrArg Contents.fields (M.laws.contents_none υ r hk)
      | some k => rfl
    rw [at_, at_, h.cells r]
    split
    · cases cellAt σ r with
      | none => rfl
      | some c => show (f c).fields = c.fields; rw [hf c]
    · rfl
  rest {r x} hx := by
    rw [h.cells r] at hx
    split at hx
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx; exact ⟨c, hc, hf c⟩
    · exact ⟨x, hx, rfl⟩

theorem ElemsOnly.field (h : ElemsOnly σ τ) (r : Ref) (f : Name) : M.field τ r f = M.field σ r f := by rw [M.laws.fields_eq, M.laws.fields_eq, h.fields]
theorem ElemsOnly.has (h : ElemsOnly σ τ) {r : Ref} : Has τ r ↔ Has σ r := by unfold Has; rw [h.next]

theorem elems_at (σ : M.Store) (r : Ref) : M.elems σ r = ((cellAt σ r).map (·.elems)).getD [] := by
  unfold cellAt
  cases hk : M.kind σ r with
  | none => exact congrArg Contents.elems (M.laws.contents_none σ r hk)
  | some k => rfl

/-- A store stays as it has to be when elements are changed, if what can be got to has only such elements, and the Lists that hold something weakly have only what may be there. -/
theorem Sound.elems (h : Sound S out T σ) (he : ElemsOnly σ τ) (hT : ∀ r, T r → ∀ v ∈ M.elems τ r, ∀ t ∈ v.refs, T t)
    (hm : ∀ r l, T r → ¬T l → (n%"WeakMapData", .list l) ∈ M.fields σ r → (∀ w ∈ M.elems σ l, FitsMap S T σ w) → ∀ w ∈ M.elems τ l, FitsMap S T σ w)
    (hs : ∀ r l, T r → ¬T l → (n%"WeakSetData", .list l) ∈ M.fields σ r → (∀ w ∈ M.elems σ l, FitsSet S T w) → ∀ w ∈ M.elems τ l, FitsSet S T w) : Sound S out T τ where
  targets := h.targets
  shut {r x} hr hx := by
    obtain ⟨c, hc, e⟩ := he.rest hx
    intro t ht
    have elems : x.elems = M.elems τ r := by rw [elems_at, hx]; rfl
    have old := h.shut hr hc
    rw [e] at ht
    simp only [Cell.leads, List.mem_append] at ht old
    rcases ht with ht | ht | ht
    · exact old t (.inl ht)
    · obtain ⟨v, hv, ht⟩ := List.mem_flatMap.1 ht
      exact hT r hr v (elems ▸ hv) t ht
    · exact old t (.inr (.inr ht))
  aside r p hr hp hh := by
    rw [he.fields] at hp
    have map {w : Value M} (hw : FitsMap S T σ w) : FitsMap S T τ w := hw.imp id fun ⟨q, e, hq, hh, hk⟩ => ⟨q, e, hq, he.has.2 hh, by rw [he.field]; exact hk⟩
    rcases h.aside r p hr hp hh with h' | h' | h' | ⟨hf, l, hl, hh, hw⟩ | ⟨hf, l, hl, hh, hw⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · by_cases ht : T l
      · exact .inl fun t hm => by have hm : t ∈ p.2.refs := hm; rw [hl] at hm; rw [List.mem_singleton.1 hm]; exact ht
      · have hp' : (n%"WeakMapData", .list l) ∈ M.fields σ r := by obtain ⟨f, v⟩ := p; simp only at hf hl; rw [← hf, ← hl]; exact hp
        exact .inr (.inr (.inr (.inl ⟨hf, l, hl, he.has.2 hh, fun w h => map (hm r l hr ht hp' hw w h)⟩)))
    · by_cases ht : T l
      · exact .inl fun t hm => by have hm : t ∈ p.2.refs := hm; rw [hl] at hm; rw [List.mem_singleton.1 hm]; exact ht
      · have hp' : (n%"WeakSetData", .list l) ∈ M.fields σ r := by obtain ⟨f, v⟩ := p; simp only at hf hl; rw [← hf, ← hl]; exact hp
        exact .inr (.inr (.inr (.inr ⟨hf, l, hl, he.has.2 hh, hs r l hr ht hp' hw⟩)))
  intrinsics r is hr hm := by
    rw [he.fields] at hm
    have := h.intrinsics r is hr hm
    exact ⟨he.has.2 this.1, by rw [he.fields]; exact this.2⟩
  waits r hr := by
    rw [suspended_at]
    cases hx : cellAt τ r with
    | none => exact nofun
    | some x =>
      obtain ⟨c, hc, e⟩ := he.rest hx
      have := h.waits r hr
      rw [suspended_at, hc] at this
      show View.NoneBusy _ x.suspended
      rw [e]; exact this
  apart := h.apart
  old r hr := he.has.2 (h.old r hr)
  there r hr := he.has.2 (h.there r hr)
  rest r := by rw [he.field]; exact h.rest r

/-! ## A collection -/

/-- From `σ` to `τ` some fields and elements became ~empty~: what was held weakly, and an entry of a WeakMap as a whole. -/
structure Empties (σ τ : M.Store) : Prop where
  next : next τ = next σ
  less : Garbage.HoldsLess σ τ
  same : SameElse σ τ
  values : Garbage.WithValue σ τ
  /-- No field comes that was not there. -/
  names : ∀ r p, p ∈ M.fields τ r → p ∈ M.fields σ r ∨ p.2 = Garbage.empty ∧ (p.1 = n%"WeakRefTarget" ∨ p.1 = n%"Key" ∨ p.1 = n%"Value")

theorem fields_emptyField {r s : Ref} {f : Name} {p : Name × Value M} (h : p ∈ M.fields (Garbage.emptyField r f σ) s) : p ∈ M.fields σ s ∨ p = (f, Garbage.empty) := by
  unfold Garbage.emptyField at h
  split at h
  · next k hk =>
    have hf : M.fields (M.setField σ r f Garbage.empty) s = _ := congrArg Contents.fields (M.laws.setField_eq σ r f Garbage.empty (by rw [hk]; simp) s)
    rw [hf] at h
    split at h
    · next hs => subst hs; exact Reach.mem_withField h
    · exact .inl h
  · exact .inl h

theorem fields_emptySet {isTaken : Value M → Bool} {r s : Ref} : M.fields (Garbage.emptySet isTaken r σ) s = M.fields σ s := by
  unfold Garbage.emptySet
  split
  · next l _ =>
    split
    · next k _ hk =>
      have hf : M.fields (M.setElems σ l (Garbage.emptyMembers isTaken (M.elems σ l))) s = _ := congrArg Contents.fields (M.laws.setElems_eq σ l _ (by rw [hk]; simp) s)
      rw [hf]
      split
      · next hs => subst hs; rfl
      · rfl
    · rfl
  · rfl

theorem names_entries {isTaken : Value M → Bool} {s : Ref} {p : Name × Value M} : ∀ (ps : List Ref) (σ : M.Store), p ∈ M.fields (Garbage.emptyEntries isTaken ps σ) s →
    p ∈ M.fields σ s ∨ p.2 = Garbage.empty ∧ (p.1 = n%"Key" ∨ p.1 = n%"Value")
  | [], _, h => .inl h
  | q :: ps, σ, h => by
    rw [Garbage.emptyEntries] at h
    rcases names_entries ps _ h with h | h
    · split at h
      · rcases fields_emptyField h with h | rfl
        · rcases fields_emptyField h with h | rfl
          · exact .inl h
          · exact .inr ⟨rfl, .inl rfl⟩
        · exact .inr ⟨rfl, .inr rfl⟩
      · exact .inl h
    · exact .inr h

theorem names_take {isTaken : Value M → Bool} {s : Ref} {p : Name × Value M} : ∀ (rs : List Ref) (σ : M.Store), p ∈ M.fields (Garbage.take isTaken rs σ) s →
    p ∈ M.fields σ s ∨ p.2 = Garbage.empty ∧ (p.1 = n%"WeakRefTarget" ∨ p.1 = n%"Key" ∨ p.1 = n%"Value")
  | [], _, h => .inl h
  | r :: rs, σ, h => by
    rw [Garbage.take] at h
    rcases names_take rs _ h with h | h
    · rcases names_entries _ _ h with h | ⟨h, h'⟩
      · rw [fields_emptySet] at h
        unfold Garbage.emptyTarget at h
        split at h
        · exact (fields_emptyField h).imp id fun e => by subst e; exact ⟨rfl, .inl rfl⟩
        · exact .inl h
      · exact .inr ⟨h, .inr h'⟩
    · exact .inr h

theorem empties_take (hM : CellLaws M) {isTaken : Value M → Bool} (rs : List Ref) (σ : M.Store) : Empties σ (Garbage.take isTaken rs σ) :=
  ⟨next_take hM rs σ, Garbage.holdsLess_take rs σ, sameElse_take hM rs σ, Garbage.withValue_take rs σ, fun _ _ => names_take rs σ⟩

/-- After a collection in such an execution, too, a store is as it has to be. -/
theorem Sound.empties (h : Sound S out T σ) (he : Empties σ τ) : Sound S out T τ where
  targets := h.targets
  shut {r x} hr hx := by
    intro t ht
    obtain ⟨c, hc, e₁, e₂, e₃⟩ := he.same.cell hx
    obtain ⟨xf, xe, _, _, _⟩ := parts_of_cell hx
    obtain ⟨cf, ce, _, _, _⟩ := parts_of_cell hc
    have old := h.shut hr hc
    simp only [Cell.leads, List.mem_append] at ht old
    rcases ht with ht | ht | ht
    · obtain ⟨p, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨hp, hh⟩ := List.mem_filter.1 hp
      rw [xf] at hp
      rcases he.names r p hp with hp | ⟨hp, _⟩
      · exact old t (.inl (List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨cf ▸ hp, hh⟩, ht⟩))
      · have ht : t ∈ p.2.refs := ht
        rw [hp] at ht; cases ht
    · obtain ⟨v, hv, ht⟩ := List.mem_flatMap.1 ht
      rw [xe] at hv
      rcases he.less.elems r v hv with hv | rfl
      · exact old t (.inr (.inl (List.mem_flatMap.2 ⟨v, ce ▸ hv, ht⟩)))
      · cases ht
    · rw [e₁, e₂, e₃] at ht; exact old t (.inr (.inr ht))
  aside r p hr hp hh := by
    have has {r : Ref} (hr : Has σ r) : Has τ r := by unfold Has; rw [he.next]; exact hr
    rcases he.names r p hp with hp | ⟨e, hf⟩
    · rcases h.aside r p hr hp hh with h' | h' | h' | ⟨hf, l, hl, hh, hw⟩ | ⟨hf, l, hl, hh, hw⟩
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · refine .inr (.inr (.inr (.inl ⟨hf, l, hl, has hh, fun w h => ?_⟩)))
        rcases he.less.elems l w h with h | rfl
        · refine (hw w h).imp id fun ⟨q, e, hq, hh, hk⟩ => ⟨q, e, hq, has hh, ?_⟩
          rcases he.less.field q n%"Key" with h | ⟨h, _⟩
          · rw [h]; exact hk
          · exact .inr h
        · exact .inl nofun
      · refine .inr (.inr (.inr (.inr ⟨hf, l, hl, has hh, fun w h => ?_⟩)))
        rcases he.less.elems l w h with h | rfl
        · exact hw w h
        · exact .inl nofun
    · rcases hf with hf | hf | hf
      · exact .inr (.inr (.inl ⟨hf, .inr e⟩))
      all_goals rw [hf, View.follows _ (by decide)] at hh; cases hh
  intrinsics r is hr hm := by
    rcases he.names r _ hm with hm | ⟨e, _⟩
    · have := h.intrinsics r is hr hm
      refine ⟨by unfold Has; rw [he.next]; exact this.1, fun t ht => ?_⟩
      obtain ⟨p, hp, ht⟩ := List.mem_flatMap.1 ht
      rcases he.names is p hp with hp | ⟨e, _⟩
      · exact this.2 t (List.mem_flatMap.2 ⟨p, hp, ht⟩)
      · have ht : t ∈ p.2.refs := ht
        rw [e] at ht; cases ht
    · cases e
  waits r hr := by
    rw [suspended_at]
    cases hx : cellAt τ r with
    | none => exact nofun
    | some x =>
      obtain ⟨c, hc, _, _, e⟩ := he.same.cell hx
      have := h.waits r hr
      rw [suspended_at, hc] at this
      show View.NoneBusy _ x.suspended
      rw [e]; exact this
  apart := h.apart
  old r hr := by unfold Has; rw [he.next]; exact h.old r hr
  there r hr := by unfold Has; rw [he.next]; exact h.there r hr
  rest r := (h.rest r).imp id fun h => h.imp id fun h => by
    rcases he.less.field r n%"Cells" with e | ⟨_, e | e | e⟩
    · rw [e]; exact h
    all_goals exact absurd e (by decide)

end

end Ecma.Machine.Addresses
