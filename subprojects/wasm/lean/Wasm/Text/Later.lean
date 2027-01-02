import Wasm.Text.Derivations

/-!
# Types that come later, without a name

A name of a type stands for the same index when more types without a name come behind all others, so the types of a module can be read before it is known which ones are inserted (spec 016 FR2).
-/

namespace Wasm.Text

variable {s t : Scope}

/-- The names of types give the same indices in both. -/
def SameTypes (s t : Scope) : Prop := ∀ nodes, index "type" s.types nodes = index "type" t.types nodes

theorem same_later {n : Nat} (h : t.types = s.types ++ List.replicate n none) : SameTypes s t := by
  intro nodes
  have find (nm : Name) : t.types.findIdx? (· == some nm) = s.types.findIdx? (· == some nm) := by
    have none_ : (List.replicate n (none : Option Name)).findIdx? (· == some nm) = none := List.findIdx?_eq_none_iff.mpr fun x hx => by rw [(List.mem_replicate.mp hx).2]; rfl
    rw [h, List.findIdx?_append, none_]; simp
  unfold index
  split <;> simp only [find]

theorem heaptype_same (h : SameTypes s t) : heaptype s = heaptype t := by funext nodes; unfold heaptype; simp only [h _]
theorem reftype?_same (h : SameTypes s t) : reftype? s = reftype? t := by funext nodes; unfold reftype?; simp only [heaptype_same h]
theorem valtype_same (h : SameTypes s t) : valtype s = valtype t := by funext nodes; unfold valtype valtype?; simp only [reftype?_same h]
theorem fieldtype_same (h : SameTypes s t) : fieldtype s = fieldtype t := by funext nodes; unfold fieldtype storagetype; simp only [valtype_same h]
theorem signature_sameTypes (h : SameTypes s t) : signature s = signature t := by funext nodes; unfold signature; simp only [valtype_same h]
theorem comptype_same (h : SameTypes s t) : comptype s = comptype t := by funext nodes; unfold comptype; simp only [fieldtype_same h, signature_sameTypes h]
theorem supertypes_same (h : SameTypes s t) : supertypes s = supertypes t := by
  funext fuel
  induction fuel with
  | zero => rfl
  | succ n ih => funext acc nodes; unfold supertypes; simp only [h _, ih]
theorem subtype_same (h : SameTypes s t) : subtype s = subtype t := by funext nodes; unfold subtype; simp only [comptype_same h, supertypes_same h]
theorem recursive_same (h : SameTypes s t) : recursive s = recursive t := by funext d; unfold recursive; simp only [subtype_same h]

theorem newTypes_same (h : SameTypes s t) : newTypes s = newTypes t := by
  funext defs uses
  induction uses generalizing defs with
  | nil => rfl
  | cons u uses ih => obtain ⟨isBlock, nodes⟩ := u; rw [newTypes_step, newTypes_step, signature_sameTypes h]; simp only [ih]

end Wasm.Text
