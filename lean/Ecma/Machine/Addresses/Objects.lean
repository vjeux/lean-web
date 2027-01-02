import Ecma.Laws
import Ecma.Refs
import Ecma.Machine.Locals

/-!
# What holds addresses

Everything with an address in the store of the machine is a cell here: the objects of the language, Symbols, and what the steps of the standard make for themselves, such as Lists. `Holds` says of a
kind of thing which addresses are in it.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine

/-- Something that has addresses in it. -/
class Holds (X : Type) where
  refs : X → List Ref

namespace Holds

variable {X Y : Type} [Holds X] [Holds Y]

instance list : Holds (List X) := ⟨fun xs => xs.flatMap refs⟩
instance pair : Holds (X × Y) := ⟨fun p => refs p.1 ++ refs p.2⟩

/-- Something with a part that has none in it. -/
@[instance_reducible] def named (A : Type) : Holds (A × Y) := ⟨fun p => refs p.2⟩

end Holds

section
variable {S : Sorts}

instance : Holds (Val S) := ⟨Val.refs⟩
instance : Holds (LanguageValue S) := ⟨fun v => v.val.refs⟩
instance : Holds (Key S) := ⟨fun k => k.val.refs⟩
instance : Holds (Ecma.Property S) := ⟨Property.refs⟩
instance : Holds (Binding S) := ⟨Binding.refs⟩

/-- The algorithm that collects garbage (§9.9.3). -/
def collector : AlgId := n%"#collectGarbage"

/-- The fields that hold something weakly, and the token of a cell, which is only compared. -/
def isAside (f : Name) : Bool := Nat.beq f n%"UnregisterToken" || Nat.beq f n%"WeakRefTarget" || Nat.beq f n%"WeakMapData" || Nat.beq f n%"WeakSetData"

/-- Whether every view follows a field. The others are those above, and two that only the internal methods of one object read: [[Exports]] of a module namespace and [[ParameterMap]] of an arguments object. -/
def isOpen (f : Name) : Bool := !(isAside f || Nat.beq f n%"Exports" || Nat.beq f n%"ParameterMap")

/-- What counts for somebody who looks at what can be got to, and what does not. -/
structure View where
  /-- These fields are not followed. -/
  hides : Name → Bool
  /-- This address does not count in the local `i` of an activation of an algorithm that is at the instruction `pc`. -/
  drops : (a : AlgId) → (pc i : Nat) → Ref → Bool
  /-- An activation of this algorithm does not wait at this instruction: neither in a context that is suspended, nor where somebody looks at all of its locals. -/
  busy : (a : AlgId) → (pc : Nat) → Bool
  /-- No other fields can be hidden: the primitives read them. -/
  few : ∀ {f}, hides f = true → isOpen f = false
  /-- An activation can wait where it begins. -/
  rests : ∀ {a}, busy a 0 = false

namespace View

theorem follows (V : View) {f : Name} (h : isOpen f = true) : V.hides f = false := by
  rw [← Bool.not_eq_true]
  exact fun hf => by rw [V.few hf] at h; cases h

theorem follows_of {V : View} {f : Name} (h₁ : f ≠ n%"UnregisterToken") (h₂ : f ≠ n%"WeakRefTarget") (h₃ : f ≠ n%"WeakMapData") (h₄ : f ≠ n%"WeakSetData") (h₅ : f ≠ n%"Exports")
    (h₆ : f ≠ n%"ParameterMap") : V.hides f = false := V.follows (by
  have ne {g : Name} (h : f ≠ g) : Nat.beq f g = false := by rw [← Bool.not_eq_true]; exact fun e => h (Nat.eq_of_beq_eq_true e)
  unfold isOpen isAside
  rw [ne h₁, ne h₂, ne h₃, ne h₄, ne h₅, ne h₆]; rfl)
grind_pattern follows_of => V.hides f

variable (V : View)

/-- The addresses in an activation that count. -/
def still : Frame S → List Ref
  | .alg a pc L _ => L.toList.zipIdx.flatMap fun p => p.1.refs.filter fun r => !V.drops a pc p.2 r
  | .resumed c _ => [c]

def isBusy : Frame S → Bool
  | .alg a pc _ _ => V.busy a pc
  | .resumed _ _ => false

/-- The same for some activations. -/
def stillIn (fs : List (Frame S)) : List Ref := fs.flatMap V.still

/-- None of these activations is busy. -/
def NoneBusy (fs : List (Frame S)) : Prop := ∀ f ∈ fs, V.isBusy f = false

end View

/-- How a run is looked at after a collection. One field is not followed, [[UnregisterToken]]: a collection leaves it as it is, and it is read only to compare it (§26.2.3.3). The algorithm that
collects has the garbage in its first four locals until it returns, and reads none of them once it has taken what it takes, at instruction 7 (`Keeps.asks`). -/
def afterwards : View where
  hides f := Nat.beq f n%"UnregisterToken"
  drops a pc i _ := Nat.beq a collector && Nat.ble 7 pc && Nat.blt i 4
  busy a pc := Nat.beq a collector && Nat.ble 6 pc
  few h := by rw [Nat.eq_of_beq_eq_true h]; rfl
  rests := Bool.and_false _

/-- All locals of other activations count then. -/
theorem drops_none {a : AlgId} {pc i : Nat} {r : Ref} (h : ¬(a = collector ∧ 7 ≤ pc)) : afterwards.drops a pc i r = false := by
  show (Nat.beq a collector && Nat.ble 7 pc && Nat.blt i 4) = false
  rw [show (Nat.beq a collector && Nat.ble 7 pc) = false from by
    rw [← Bool.not_eq_true, Bool.and_eq_true]; exact fun hh => h ⟨Nat.eq_of_beq_eq_true hh.1, Nat.le_of_ble_eq_true hh.2⟩]; rfl

/-- Whether an activation is one of that algorithm which takes what was chosen now, or has taken it and asks for the jobs of the registries. -/
abbrev isAsking : Frame S → Bool := afterwards.isBusy

/-- None of these activations is. -/
abbrev NoneAsks (fs : List (Frame S)) : Prop := afterwards.NoneBusy fs

/-- All addresses in some activations, also those in locals that do not count. -/
def allRefs (fs : List (Frame S)) : List Ref := fs.flatMap Frame.refs

theorem mem_locals {L : Array (Val S)} {r : Ref} : r ∈ Val.refsOfList L.toList ↔ ∃ i, r ∈ (local? L i).refs := by
  have at_ (i : Nat) : local? L i = (L.toList[i]?).getD .absent := by unfold local?; rw [nth_eq, List.getD_eq_getElem?_getD]
  rw [Val.mem_refsOfList]
  constructor
  · rintro ⟨v, hv, hr⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
    exact ⟨i, by rw [at_, hi]; exact hr⟩
  · rintro ⟨i, hr⟩
    rw [at_] at hr
    cases hv : L.toList[i]? with
    | none => rw [hv] at hr; cases hr
    | some v => rw [hv] at hr; exact ⟨v, List.mem_of_getElem? hv, hr⟩

theorem View.mem_still {V : View} {a : AlgId} {pc d : Nat} {L : Array (Val S)} {r : Ref} : r ∈ V.still (.alg a pc L d) ↔ ∃ i, r ∈ (local? L i).refs ∧ V.drops a pc i r = false := by
  have at_ (i : Nat) : local? L i = (L.toList[i]?).getD .absent := by unfold local?; rw [nth_eq, List.getD_eq_getElem?_getD]
  unfold View.still
  simp only [List.mem_flatMap, List.mem_filter, Bool.not_eq_true', Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨v, i, hi, hr, hd⟩
    exact ⟨i, by rw [at_, hi]; exact hr, hd⟩
  · rintro ⟨i, hr, hd⟩
    rw [at_] at hr
    cases hv : L.toList[i]? with
    | none => rw [hv] at hr; cases hr
    | some v => rw [hv] at hr; exact ⟨v, i, hv, hr, hd⟩

theorem View.still_sub {V : View} {f : Frame S} {r : Ref} (h : r ∈ V.still f) : r ∈ f.refs := by
  cases f with
  | alg a pc L d => obtain ⟨i, hr, _⟩ := mem_still.1 h; exact mem_locals.2 ⟨i, hr⟩
  | resumed => exact h

theorem View.stillIn_sub {V : View} {fs : List (Frame S)} {r : Ref} (h : r ∈ V.stillIn fs) : r ∈ allRefs fs := by
  obtain ⟨f, hf, hr⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨f, hf, still_sub hr⟩

/-- All of an activation counts that is not at its last steps of a collection. -/
theorem refs_still {f : Frame S} (h : isAsking f = false) {r : Ref} (hr : r ∈ f.refs) : r ∈ afterwards.still f := by
  cases f with
  | alg a pc L d =>
    obtain ⟨i, hr⟩ := mem_locals.1 hr
    refine View.mem_still.2 ⟨i, hr, ?_⟩
    change (Nat.beq a collector && Nat.ble 6 pc) = false at h
    refine drops_none fun ha => ?_
    rw [ha.1, Nat.beq_refl, Nat.ble_eq_true_of_le (Nat.le_of_succ_le ha.2)] at h; cases h
  | resumed => exact hr

theorem refs_completion (t : Name) (v w : Val S) : (Val.completion t v w).refs = v.refs ++ w.refs := Val.addRefs_eq v w.refs
theorem refs_prop (o : Ref) (k : Val S) : (Val.prop o k).refs = o :: k.refs := rfl

theorem mem_refs_vals {vs : List (Val S)} {r : Ref} : r ∈ Holds.refs vs ↔ r ∈ Val.refsOfList vs := by
  rw [Val.mem_refsOfList]; exact List.mem_flatMap

end

/-! ## What is in a cell -/

/-- All that the store says about an address. -/
structure Cell (M : Model) where
  kind : Name
  fields : List (Name × Value M)
  elems : List (Value M)
  props : List (Key M.toSorts × Ecma.Property M.toSorts)
  bindings : List (M.Str × Binding M.toSorts)
  /-- The activations that wait in it, for a context that goes on later. -/
  suspended : List (Frame M.toSorts)

section
variable {M : Model}

instance : Holds (Name × Value M) := Holds.named Name
instance : Holds (M.Str × Binding M.toSorts) := Holds.named M.Str

/-- What is at an address, if there is something. -/
def cellAt (σ : M.Store) (r : Ref) : Option (Cell M) :=
  (M.kind σ r).map fun kind => { kind, fields := M.fields σ r, elems := M.elems σ r, props := M.props σ r, bindings := M.bindings σ r, suspended := M.suspended σ r }

/-- The address that the next cell gets. -/
def next (σ : M.Store) : Ref := (M.alloc σ 0 []).1

/-- There is a cell at the address, or there was one. -/
def Has (σ : M.Store) (r : Ref) : Prop := r < next σ

/-- The fields that are followed: those that `hides` does not name. -/
def followed (hides : Name → Bool) (fs : List (Name × Value M)) : List (Name × Value M) := fs.filter fun p => !hides p.1

/-- The addresses in a cell that count. -/
def Cell.leads (V : View) (c : Cell M) : List Ref :=
  Holds.refs (followed V.hides c.fields) ++ (Holds.refs c.elems ++ (Holds.refs c.props ++ (Holds.refs c.bindings ++ V.stillIn c.suspended)))

/-- All addresses in a cell. -/
def Cell.refs (c : Cell M) : List Ref := Holds.refs c.fields ++ (Holds.refs c.elems ++ (Holds.refs c.props ++ (Holds.refs c.bindings ++ allRefs c.suspended)))

theorem Cell.leads_sub {V : View} {c : Cell M} {r : Ref} (h : r ∈ c.leads V) : r ∈ c.refs := by
  simp only [Cell.leads, Cell.refs, List.mem_append] at h ⊢
  refine h.imp (fun h => ?_) fun h => h.imp id fun h => h.imp id fun h => h.imp id View.stillIn_sub
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨p, (List.mem_filter.1 hp).1, hr⟩

end

end Ecma.Machine.Addresses
