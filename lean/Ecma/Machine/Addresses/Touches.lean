import Ecma.Machine.Step
import Ecma.Machine.Addresses.Objects

/-!
# What the operations of a store change

An algorithm can only get to what it has, to what is in there, and to what it makes. So when nothing leads out of some cells, and only these are in what is running, then after a step only these and
new ones are, and all others are as they were. `Touches` says that of two stores. Some fields can be left out (`hides`): what stands there is not counted, so nobody may read it.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine

section
variable {M : Model}

/-! ## What is in a store -/

variable {hides : Name → Bool}

theorem mem_cell_field {σ : M.Store} {r t : Ref} {f : Name} (hf : hides f = false) (h : t ∈ (M.field σ r f).refs) : ∃ x, cellAt σ r = some x ∧ t ∈ x.leads hides := by
  rw [M.laws.fields_eq] at h
  have hk : M.kind σ r ≠ none := fun hk => by
    have := congrArg Contents.fields (M.laws.contents_none σ r hk)
    rw [show M.fields σ r = [] from this] at h
    cases h
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  refine ⟨_, by rw [cellAt, hk]; rfl, List.mem_append_left _ ?_⟩
  have mem : ∀ {fs : List (Name × Value M)}, t ∈ ((find? f fs).getD .absent).refs → t ∈ Holds.refs (followed hides fs) := by
    intro fs
    induction fs with
    | nil => intro h; cases h
    | cons p fs ih =>
      intro h
      rw [find?] at h
      split at h
      · next heq =>
        have hp : p.1 = f := by first | exact Nat.eq_of_beq_eq_true heq | exact (Nat.eq_of_beq_eq_true heq).symm
        exact List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨List.mem_cons_self .., by rw [hp, hf]; rfl⟩, h⟩
      · obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 (ih h)
        exact List.mem_flatMap.2 ⟨q, List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_filter.1 hq).1, (List.mem_filter.1 hq).2⟩, h⟩
  exact mem h

theorem mem_cell_elems {σ : M.Store} {r t : Ref} (h : t ∈ Holds.refs (M.elems σ r)) : ∃ x, cellAt σ r = some x ∧ t ∈ x.leads hides := by
  have hk : M.kind σ r ≠ none := fun hk => by
    have := congrArg Contents.elems (M.laws.contents_none σ r hk)
    rw [show M.elems σ r = [] from this] at h
    cases h
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  exact ⟨_, by rw [cellAt, hk]; rfl, List.mem_append_right _ (List.mem_append_left _ h)⟩

theorem mem_local {L : Array (Value M)} {i : Nat} {t : Ref} (h : t ∈ (local? L i).refs) : t ∈ Holds.refs L.toList := by
  have : ∀ (vs : List (Value M)) (i : Nat), t ∈ (nth .absent vs i).refs → t ∈ Holds.refs vs := by
    intro vs
    induction vs with
    | nil => intro i h; cases h
    | cons v vs ih =>
      intro i h
      cases i with
      | zero => exact List.mem_append_left _ h
      | succ i => exact List.mem_append_right _ (ih i h)
  exact this _ _ h

/-! ## What the operations of a store change -/

/-- The store `τ` has another cell at `r`, if there is one in `σ`, and is the same otherwise. -/
structure Changes (σ τ : M.Store) (r : Ref) (f : Cell M → Cell M) : Prop where
  next : next τ = next σ
  cells : ∀ r', cellAt τ r' = if r' = r then (cellAt σ r').map f else cellAt σ r'

/-- spec 011 FR3: each operation of the store changes the cell that it is about, and that one only. Where there is none, none comes. A new cell gets the next address, whatever is in it. -/
structure CellLaws (M : Model) : Prop where
  /-- The keys are those of the properties. -/
  keys : ∀ (σ : M.Store) r, M.propKeys σ r = (M.props σ r).map (·.1)
  bindings_none : ∀ (σ : M.Store) r, M.kind σ r = none → M.bindings σ r = []
  /-- There is no cell at an address that wasn't given out. -/
  below : ∀ {σ : M.Store} {r}, cellAt σ r ≠ none → Has σ r
  alloc_next : ∀ (σ : M.Store) k fs, (M.alloc σ k fs).1 = next σ
  next_alloc : ∀ (σ : M.Store) k fs, next (M.alloc σ k fs).2 = next σ + 1
  alloc : ∀ (σ : M.Store) k fs r, cellAt (M.alloc σ k fs).2 r =
    if r = next σ then some { kind := k, fields := present fs, elems := [], props := [], bindings := [], suspended := [] } else cellAt σ r
  setField : ∀ (σ : M.Store) r f v, Changes σ (M.setField σ r f v) r fun c => { c with fields := setIn f v c.fields }
  setElems : ∀ (σ : M.Store) r vs, Changes σ (M.setElems σ r vs) r fun c => { c with elems := vs }
  extend : ∀ (σ : M.Store) r other vs, Changes σ (M.extend σ r other vs) r fun c => { c with elems := M.elems σ other ++ vs }
  setElem : ∀ (σ : M.Store) r i v, Changes σ (M.setElem σ r i v) r fun c => { c with elems := c.elems.set i v }
  push : ∀ (σ : M.Store) r v, Changes σ (M.push σ r v) r fun c => { c with elems := c.elems ++ [v] }
  removeFirst : ∀ (σ : M.Store) r, Changes σ (M.removeFirst σ r) r fun c => { c with elems := c.elems.tail }
  /-- A property has its key and its value, or is one that was there. -/
  setProp : ∀ (σ : M.Store) r k p, ∃ f : Cell M → List (Key M.toSorts × Ecma.Property M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.props ∨ q.2 = p ∧ (q.1 = k ∨ ∃ p', (q.1, p') ∈ c.props)) ∧ Changes σ (M.setProp σ r k p) r fun c => { c with props := f c }
  removeProp : ∀ (σ : M.Store) r k, ∃ f : Cell M → List (Key M.toSorts × Ecma.Property M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.props) ∧ Changes σ (M.removeProp σ r k) r fun c => { c with props := f c }
  setBinding : ∀ (σ : M.Store) r n b, ∃ f : Cell M → List (M.Str × Binding M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.bindings ∨ q.2 = b) ∧ Changes σ (M.setBinding σ r n b) r fun c => { c with bindings := f c }
  removeBinding : ∀ (σ : M.Store) r n, ∃ f : Cell M → List (M.Str × Binding M.toSorts),
    (∀ c, ∀ q ∈ f c, q ∈ c.bindings) ∧ Changes σ (M.removeBinding σ r n) r fun c => { c with bindings := f c }
  setSuspended : ∀ (σ : M.Store) r fs, Changes σ (M.setSuspended σ r fs) r fun c => { c with suspended := fs }

/-! ## What somebody touches who has only some objects -/

variable (hides : Name → Bool) (T : Ref → Prop)

/-- These objects, and those that are new in the second store. -/
def AndNew (σ τ : M.Store) : Ref → Prop := fun r => T r ∨ ¬Has σ r ∧ Has τ r

/-- From the store `σ` to the store `τ` somebody went who had only these objects, and nothing leads out of these and the new ones now. -/
structure Touches (σ τ : M.Store) : Prop where
  /-- No object goes away. -/
  has : ∀ r, Has σ r → Has τ r
  others : ∀ r, Has σ r → ¬T r → cellAt τ r = cellAt σ r
  cells : ∀ {r x}, AndNew T σ τ r → cellAt τ r = some x → ∀ t ∈ x.leads hides, AndNew T σ τ t

variable {hides T}

theorem andNew_self (σ : M.Store) : AndNew T σ σ = T := funext fun _ => propext ⟨fun h => h.elim id fun h => absurd h.2 h.1, .inl⟩

theorem andNew_trans {σ τ υ : M.Store} (h : ∀ r, Has σ r → Has τ r) (h' : ∀ r, Has τ r → Has υ r) : AndNew (AndNew T σ τ) τ υ = AndNew T σ υ := funext fun r => propext (by
  by_cases hr : Has τ r
  · exact ⟨fun hh => hh.elim (·.imp_right fun q => ⟨q.1, h' r q.2⟩) fun q => absurd hr q.1, fun hh => .inl (hh.imp_right fun q => ⟨q.1, hr⟩)⟩
  · exact ⟨fun hh => hh.elim (·.imp_right fun q => absurd q.2 hr) fun q => .inr ⟨fun hs => hr (h r hs), q.2⟩, fun hh => hh.elim (.inl <| .inl ·) fun q => .inr ⟨hr, q.2⟩⟩)

/-- Nothing leads out of these. -/
def Shut (hides : Name → Bool) (T : Ref → Prop) (σ : M.Store) : Prop := ∀ {r x}, T r → cellAt σ r = some x → ∀ t ∈ x.leads hides, T t

theorem Touches.refl {σ : M.Store} (h : Shut hides T σ) : Touches hides T σ σ := ⟨fun _ h => h, fun _ _ _ => rfl, by rw [andNew_self]; exact h⟩

theorem Touches.shut {σ τ : M.Store} (h : Touches hides T σ τ) : Shut hides (AndNew T σ τ) τ := h.cells

theorem Touches.trans {σ τ υ : M.Store} (h : Touches hides T σ τ) (h' : Touches hides (AndNew T σ τ) τ υ) : Touches hides T σ υ where
  has r hr := h'.has r (h.has r hr)
  others r hr ht := (h'.others r (h.has r hr) fun hn => hn.elim ht fun hn => hn.1 hr).trans (h.others r hr ht)
  cells := by rw [← andNew_trans h.has h'.has]; exact h'.cells

/-- One cell of these is another one now, which has only these in it. -/
theorem Touches.change {σ τ : M.Store} {r : Ref} {f : Cell M → Cell M} (hs : Shut hides T σ) (hr : T r) (hf : ∀ c, (∀ t ∈ c.leads hides, T t) → ∀ t ∈ (f c).leads hides, T t)
    (h : Changes σ τ r f) : Touches hides T σ τ := by
  have has : ∀ r', Has τ r' ↔ Has σ r' := fun r' => by unfold Has; rw [h.next]
  have new : AndNew T σ τ = T := funext fun r' => propext ⟨fun h => h.elim id fun h => absurd ((has r').1 h.2) h.1, .inl⟩
  refine ⟨fun r' => (has r').2, fun r' _ ht => ?_, ?_⟩
  · rw [h.cells r', ite_eq_right fun e : r' = r => ht (e ▸ hr)]
  · rw [new]
    intro r' x hr' hx
    rw [h.cells r'] at hx
    split at hx
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact hf c (hs hr' hc)
    · exact hs hr' hx

theorem has_alloc (hM : CellLaws M) (σ : M.Store) (k : Name) (fs : List (Name × Value M)) :
    ¬Has σ (M.alloc σ k fs).1 ∧ Has (M.alloc σ k fs).2 (M.alloc σ k fs).1 := by
  rw [hM.alloc_next]
  exact ⟨Nat.lt_irrefl _, by unfold Has; rw [hM.next_alloc]; exact Nat.lt_succ_self _⟩

/-- A new cell. -/
theorem Touches.alloc (hM : CellLaws M) {σ : M.Store} {k : Name} {fs : List (Name × Value M)} (hs : Shut hides T σ) (hf : ∀ t ∈ Holds.refs (followed hides (present fs)), T t) :
    Touches hides T σ (M.alloc σ k fs).2 := by
  refine ⟨fun r hr => ?_, fun r hr _ => ?_, fun {r x} hr hx t ht => ?_⟩
  · unfold Has; rw [hM.next_alloc]; exact Nat.lt_succ_of_lt hr
  · rw [hM.alloc, ite_eq_right (Nat.ne_of_lt hr)]
  · rw [hM.alloc] at hx
    split at hx
    · cases hx
      exact .inl (hf t (by simpa [Cell.leads, Holds.refs, allRefs] using ht))
    · rcases hr with hr | ⟨hn, _⟩
      · exact .inl (hs hr hx t ht)
      · exact absurd (hM.below (by rw [hx]; exact Option.some_ne_none _)) hn

end

end Ecma.Machine.Addresses
