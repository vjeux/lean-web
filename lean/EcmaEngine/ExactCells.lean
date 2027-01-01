import EcmaEngine.Answers
import Ecma.Machine.Addresses.Touches

/-!
# The cells of the exact store

Each operation of the exact store changes the cell that it is about, and no other one (`exact_cells`).
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine EcmaEngine

/-! ## Lists of pairs -/

section
variable {κ α : Type} {same : κ → κ → Bool}

theorem mem_write {k : κ} {v : α} : ∀ {ps : List (κ × α)} {q : κ × α}, q ∈ write same k v ps → q ∈ ps ∨ q.2 = v ∧ (q.1 = k ∨ ∃ w, (q.1, w) ∈ ps)
  | [], q, h => by cases List.mem_singleton.1 h; exact .inr ⟨rfl, .inl rfl⟩
  | (j, w) :: ps, q, h => by
    rw [write] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨rfl, .inr ⟨w, .head _⟩⟩
      · exact .inl (.tail _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (.head _)
      · exact (mem_write h).imp (.tail _) fun ⟨hv, hk⟩ => ⟨hv, hk.imp id fun ⟨w, hw⟩ => ⟨w, .tail _ hw⟩⟩

theorem mem_erase {k : κ} : ∀ {ps : List (κ × α)} {q : κ × α}, q ∈ erase same k ps → q ∈ ps
  | [], _, h => h
  | (j, w) :: ps, q, h => by
    rw [erase] at h
    split at h
    · exact .tail _ (mem_erase h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (mem_erase h)

end

variable {p : Profile} {answers : Answers}

/-- A cell of the exact store, as the operations show it. -/
def shown (c : EcmaEngine.Cell) : Addresses.Cell (withAnswers p answers) :=
  { kind := c.kind, fields := c.fields, elems := c.elems.toList, props := c.props.toList, bindings := c.bindings.toList, suspended := c.suspended }

theorem cellAt_exact (σ : EcmaEngine.Store) (r : Ref) : cellAt (M := withAnswers p answers) σ r = (σ.cell? r).map shown := by
  show ((EcmaEngine.Store.kind σ r).map fun k => (_ : Addresses.Cell (withAnswers p answers))) = _
  unfold EcmaEngine.Store.kind
  cases h : EcmaEngine.Store.cell? σ r with
  | none => rfl
  | some c =>
    simp only [Option.map_some, shown]
    have hf : (withAnswers p answers).fields σ r = c.fields := by show EcmaEngine.Store.fields σ r = _; unfold EcmaEngine.Store.fields; rw [h]
    have he : (withAnswers p answers).elems σ r = c.elems.toList := by show (EcmaEngine.Store.elems σ r).toList = _; unfold EcmaEngine.Store.elems; rw [h]
    have hp : (withAnswers p answers).props σ r = c.props.toList := by show (EcmaEngine.Store.props σ r).toList = _; unfold EcmaEngine.Store.props; rw [h]
    have hb : (withAnswers p answers).bindings σ r = c.bindings.toList := by show (EcmaEngine.Store.bindings σ r).toList = _; unfold EcmaEngine.Store.bindings; rw [h]
    have hs : (withAnswers p answers).suspended σ r = c.suspended := by show EcmaEngine.Store.suspended σ r = _; unfold EcmaEngine.Store.suspended; rw [h]
    rw [hf, he, hp, hb, hs]

theorem changes {f : EcmaEngine.Cell → EcmaEngine.Cell} {g : Addresses.Cell (withAnswers p answers) → Addresses.Cell (withAnswers p answers)} (h : ∀ c, shown (f c) = g (shown c))
    (σ : EcmaEngine.Store) (r : Ref) : Changes (M := withAnswers p answers) σ (σ.change f r) r g where
  next := rfl
  cells r' := by
    refine (cellAt_exact (σ.change f r) r').trans ?_
    rw [EcmaEngine.Store.cell?_change]
    have hc := cellAt_exact (p := p) (answers := answers) σ r'
    split
    · refine .trans ?_ (congrArg (Option.map g) hc).symm
      rw [Option.map_map, Option.map_map]; exact congrArg (Option.map · _) (funext h)
    · exact hc.symm

theorem elems_eq (c : EcmaEngine.Cell) {vs ws : List (Val sorts)} (h : vs = ws) :
    ({ shown c with elems := vs } : Addresses.Cell (withAnswers p answers)) = { shown c with elems := ws } := by rw [h]

variable (p : Profile) (answers : Answers)

/-- spec 011 FR3: each operation of the exact store changes one cell. -/
theorem exact_cells : CellLaws (withAnswers p answers) where
  keys _ _ := rfl
  bindings_none σ r h := by
    change EcmaEngine.Store.kind σ r = none at h
    show (EcmaEngine.Store.bindings σ r).toList = []
    unfold EcmaEngine.Store.kind at h
    unfold EcmaEngine.Store.bindings
    split at h
    · cases h
    · rfl
  below {σ r} h := Classical.byContradiction fun hn => h <| (cellAt_exact (p := p) (answers := answers) σ r).trans <|
    congrArg (Option.map _) (EcmaEngine.Memory.get?_none σ.cells (Nat.le_of_not_lt hn))
  alloc_next _ _ _ := rfl
  next_alloc _ _ _ := rfl
  alloc σ k fs r := by
    refine (cellAt_exact (p := p) (answers := answers) _ r).trans ?_
    refine (congrArg (Option.map _) (EcmaEngine.Store.cell?_add σ _ r)).trans ?_
    show _ = if r = σ.size then _ else _
    split
    · rfl
    · exact (cellAt_exact σ r).symm
  setField σ r f v := changes (fun _ => rfl) σ r
  setElems σ r vs := changes (f := (·.withElems (.ofList vs))) (g := fun c => { c with elems := vs }) (fun c => elems_eq c (Row.toList_ofList vs)) σ r
  extend σ r other vs := changes (f := (·.withElems ((EcmaEngine.Store.elems σ other).pushAll vs))) (g := fun c => { c with elems := (withAnswers p answers).elems σ other ++ vs })
    (fun c => elems_eq c (Row.toList_pushAll vs (EcmaEngine.Store.elems σ other))) σ r
  setElem σ r i v := changes (f := fun c => c.withElems (c.elems.set i v)) (g := fun c => { c with elems := c.elems.set i v }) (fun c => elems_eq c (Row.toList_set c.elems i v)) σ r
  push σ r v := changes (f := fun c => c.withElems (c.elems.push v)) (g := fun c => { c with elems := c.elems ++ [v] }) (fun c => elems_eq c (Row.toList_push c.elems v)) σ r
  removeFirst σ r := changes (f := fun c => c.withElems c.elems.removeFirst) (g := fun c => { c with elems := c.elems.tail }) (fun c => elems_eq c (Row.toList_removeFirst c.elems)) σ r
  setProp σ r k q := ⟨fun c => write (Hashed.same (κ := Key sorts)) k q c.props, fun _ _ h => mem_write h,
    changes (fun c => congrArg (fun ps => ({ shown c with props := ps } : Addresses.Cell (withAnswers p answers))) (Pairs.toList_set c.props k q)) σ r⟩
  removeProp σ r k := ⟨fun c => erase (Hashed.same (κ := Key sorts)) k c.props, fun _ _ h => mem_erase h,
    changes (fun c => congrArg (fun ps => ({ shown c with props := ps } : Addresses.Cell (withAnswers p answers))) (Pairs.toList_remove c.props k)) σ r⟩
  setBinding σ r n b := ⟨fun c => write (Hashed.same (κ := Text)) n b c.bindings, fun _ _ h => (mem_write h).imp id (·.1),
    changes (fun c => congrArg (fun bs => ({ shown c with bindings := bs } : Addresses.Cell (withAnswers p answers))) (Pairs.toList_set c.bindings n b)) σ r⟩
  removeBinding σ r n := ⟨fun c => erase (Hashed.same (κ := Text)) n c.bindings, fun _ _ h => mem_erase h,
    changes (fun c => congrArg (fun bs => ({ shown c with bindings := bs } : Addresses.Cell (withAnswers p answers))) (Pairs.toList_remove c.bindings n)) σ r⟩
  setSuspended σ r fs := changes (fun _ => rfl) σ r

end Ecma.Machine.Addresses
