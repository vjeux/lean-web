import Wasm.Steps.Runs

/-!
# Calls from outside

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types Validation

variable {H : Host} {P : Profile}

/-- spec 016 FR16: **whether a value is of a closed type** is decided as the rules say. -/
theorem hasType_iff {s : Store} (t : TypesIn s) {v : Val} {vt : ValType} (closed : vt.Every ClosedHeap) : hasType s v vt = true ↔ Spec.Val_ok s.spec v vt := by
  have back {v : Val} {vt : ValType} (h : Spec.Val_ok s.spec v vt) : (∃ nt n, v = .CONST nt n ∧ vt = nt.toValType) ∨ (∃ vt' n, v = .VCONST vt' n ∧ vt = vt'.toValType) ∨ ∃ r n ht, v = r.toVal ∧ vt = .REF n ht ∧ Spec.Ref_ok s.spec r (.REF n ht) := by
    cases h with
    | num h => cases h; exact .inl ⟨_, _, rfl, rfl⟩
    | vec h => cases h; exact .inr (.inl ⟨_, _, rfl, rfl⟩)
    | @ref r rt h => obtain ⟨n, ht⟩ := rt; exact .inr (.inr ⟨r, n, ht, rfl, rfl, h⟩)
  constructor
  · intro h
    unfold hasType at h
    split at h
    · exact .num (num := .CONST .I32 _) .mk
    · exact .num (num := .CONST .I64 _) .mk
    · exact .num (num := .CONST .F32 _) .mk
    · exact .num (num := .CONST .F64 _) .mk
    · next vt c => cases vt; exact .vec (vec := .VCONST .V128 _) .mk
    · next n ht _ _ =>
      split at h
      · next r e =>
        rw [ref?_some e]
        exact .ref (rt := .REF _ _) ((hasRefType_iff t (rt := .REF _ _) closed).mp h)
      · cases h
    · cases h
  · intro h
    rcases back h with ⟨nt, n, rfl, rfl⟩ | ⟨vt', n, rfl, rfl⟩ | ⟨r, n, ht, rfl, rfl, ok⟩
    · cases nt <;> rfl
    · cases vt'; rfl
    · have := (hasRefType_iff t (rt := .REF n ht) closed).mpr ok
      cases r <;> exact this

/-- spec 016 FR16: **a call from outside** begins where the specification's `$invoke` begins: exactly for an address of a function, and for as many arguments of the types of its parameters. -/
theorem invoke_spec {s : Store} (k : StoreKept s) {a : FuncAddr} {args : List Val} (C : Wasm.Config) : Spec.invoke s.spec a args C ↔ ∃ c, invoke s a args = some c ∧ C = c.spec := by
  have funcs : s.spec.FUNCS[a]? = (s.funcs[a]?).map (Function.spec s.instances) := by show (s.funcs.toList.map _)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]
  have all {ts : List ValType} (closed : ∀ t ∈ ts, t.Every ClosedHeap) : (∀ t v, (t, v) ∈ ts.zip args → Spec.Val_ok s.spec v t) ↔ (args.zip ts).all (fun (v, t) => hasType s v t) = true := by
    rw [List.all_eq_true]
    constructor
    · rintro h ⟨v, t⟩ m
      obtain ⟨i, e⟩ := List.getElem?_of_mem m
      obtain ⟨e₁, e₂⟩ := List.getElem?_zip_eq_some.mp e
      exact (hasType_iff k.types (closed t (List.mem_of_getElem? e₂))).mpr (h t v (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨e₂, e₁⟩)))
    · intro h t v m
      obtain ⟨i, e⟩ := List.getElem?_of_mem m
      obtain ⟨e₁, e₂⟩ := List.getElem?_zip_eq_some.mp e
      exact (hasType_iff k.types (closed t (List.mem_of_getElem? e₁))).mp (h ⟨v, t⟩ (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨e₂, e₁⟩)))
  have begins (dt : DefType) (n : Nat) : Config.spec { store := s, frame := { arity := n, vals := args.reverse, code := [.REF_FUNC_ADDR a, .CALL_REF dt.toTypeUse] } } =
      ⟨⟨s.spec, ⟨[], ⟨[], [], [], [], [], [], [], [], []⟩⟩⟩, valueCode args ++ [.REF_FUNC_ADDR a, .CALL_REF dt.toTypeUse]⟩ := by
    show (⟨⟨s.spec, _⟩, valueCode args.reverse.reverse ++ _⟩ : Wasm.Config) = _
    rw [List.reverse_reverse]; rfl
  constructor
  · intro h
    cases h with
    | @clause_1 t_1s t_2s _ g exp len ok =>
      rw [funcs] at g
      obtain ⟨f, there, rfl⟩ := Option.map_eq_some_iff.mp g
      have e := expand_iff.mp exp
      have e : expand f.type = _ := e
      refine ⟨_, ?_, (begins f.type t_2s.length).symm⟩
      unfold invoke
      simp only [there, Option.bind_eq_bind, Option.bind_some, e]
      rw [ite_eq_left ⟨len.symm, (all (k.params a f _ _ there e)).mp ok⟩]
  · rintro ⟨c, h, rfl⟩
    unfold invoke at h
    simp only [Option.bind_eq_bind] at h
    obtain ⟨f, there, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ct, e, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next t_1s t_2s =>
      split at h
      · next ok =>
        cases h
        rw [begins]
        exact .clause_1 (funcinst := f.spec s.instances) (by rw [funcs, there]; rfl) (expand_iff.mpr e) ok.1.symm ((all (k.params a f _ _ there e)).mpr ok.2)
      · cases h
    · cases h

end Wasm.Machine
