import Ecma.Laws
import Ecma.Refs

/-!
# What holds addresses

Everything with an address in the store of the machine is a cell here: the objects of the language, Symbols, and what the steps of the standard make for themselves, such as Lists. `Holds` says of a
kind of thing which addresses are in it.
-/

namespace Ecma.Machine.Addresses

open Ecma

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

/-- Whether an activation is one of that algorithm which has taken what it takes, and asks for the jobs of the registries now. -/
def isAsking : Frame S → Bool
  | .alg a pc _ _ => Nat.beq a collector && Nat.ble 7 pc
  | .resumed _ _ => false

/-- None of these activations is. -/
def NoneAsks (fs : List (Frame S)) : Prop := ∀ f ∈ fs, isAsking f = false

/-- The first local of an activation that counts. The algorithm that collects has the garbage in its first four locals until it returns, and reads none of them once it has taken what it takes, at
instruction 7 (`Keeps.asks`). All locals of other activations count. -/
def readsFrom (a : AlgId) (pc : Nat) : Nat := match Nat.beq a collector && Nat.ble 7 pc with
  | true => 4
  | false => 0

/-- The addresses in the locals of an activation that count. -/
def still : Frame S → List Ref
  | .alg a pc L _ => Val.refsOfList (L.toList.drop (readsFrom a pc))
  | .resumed c _ => [c]

instance : Holds (Frame S) := ⟨still⟩

/-- All addresses in some activations, also those in locals that are not read any more. What waits in a context counts like that, for a collection looks at all of it. -/
def allRefs (fs : List (Frame S)) : List Ref := fs.flatMap Frame.refs

theorem still_sub {f : Frame S} {r : Ref} (h : r ∈ still f) : r ∈ f.refs := by
  cases f with
  | alg a pc L d =>
    obtain ⟨v, hv, hr⟩ := Val.mem_refsOfList.1 h
    exact Val.mem_refsOfList.2 ⟨v, List.mem_of_mem_drop hv, hr⟩
  | resumed => exact h

theorem refs_still {f : Frame S} (h : isAsking f = false) : f.refs = still f := by
  cases f with
  | alg a pc L d =>
    change (Nat.beq a collector && Nat.ble 7 pc) = false at h
    show Val.refsOfList L.toList = Val.refsOfList (L.toList.drop (readsFrom a pc))
    unfold readsFrom
    rw [h]; rfl
  | resumed => rfl

theorem readsFrom_asking {a : AlgId} {pc : Nat} (ha : a = collector) (hp : 7 ≤ pc) : readsFrom a pc = 4 := by
  unfold readsFrom
  rw [ha, Nat.beq_refl, Nat.ble_eq_true_of_le hp]; rfl

theorem readsFrom_else {a : AlgId} {pc : Nat} (h : ¬(a = collector ∧ 7 ≤ pc)) : readsFrom a pc = 0 := by
  unfold readsFrom
  cases h₁ : Nat.beq a collector with
  | false => rfl
  | true =>
    cases h₂ : Nat.ble 7 pc with
    | false => rfl
    | true => exact absurd ⟨Nat.eq_of_beq_eq_true h₁, Nat.le_of_ble_eq_true h₂⟩ h

theorem readsFrom_mono {a : AlgId} {pc pc' : Nat} (h : pc ≤ pc') : readsFrom a pc ≤ readsFrom a pc' := by
  by_cases ha : a = collector ∧ 7 ≤ pc
  · rw [readsFrom_asking ha.1 ha.2, readsFrom_asking ha.1 (Nat.le_trans ha.2 h)]; exact Nat.le_refl _
  · rw [readsFrom_else ha]; exact Nat.zero_le _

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

/-- The addresses in a cell, but for those in a field that `hides` names. -/
def Cell.leads (hides : Name → Bool) (c : Cell M) : List Ref :=
  Holds.refs (followed hides c.fields) ++ (Holds.refs c.elems ++ (Holds.refs c.props ++ (Holds.refs c.bindings ++ allRefs c.suspended)))

end

end Ecma.Machine.Addresses
