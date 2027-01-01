import Wasm.Binary.Modules
import Wasm.ModuleTypes

/-!
# What a module in binary form names in its types

The binary format has an abstract type or the index of a type where a heap type stands, and neither a recursive index nor a defined type, which are for the semantics alone. So every module that is read is `TypesAsWritten`, and
the theorem on a module's types (`Types.module_types`) is about it (spec 016 FR9).
-/

namespace Wasm.Binary

open Types

theorem heaptype_syntax {bs : List Byte} {ht : HeapType} (h : Spec.Bheaptype bs ht) : SyntaxOnly ht := by
  cases h with
  | absheaptype h => left; cases h <;> rfl
  | IDX => exact .inr ⟨_, rfl⟩

theorem reftype_syntax {bs : List Byte} {rt : RefType} (h : Spec.Breftype bs rt) : SyntaxOnly rt.heaptype := by
  cases h with
  | REF_NULL h | REF h => exact heaptype_syntax h
  | REF_NULL_2 h => left; cases h <;> rfl

theorem valtype_syntax {bs : List Byte} {t : ValType} (h : Spec.Bvaltype bs t) : t.Every SyntaxOnly := by
  cases h with
  | reftype h => rename_i rt; have := reftype_syntax h; cases rt; exact this
  | numtype => rename_i n _; cases n <;> trivial
  | vectype => rename_i v _; cases v; trivial

theorem fieldtype_syntax {bs : List Byte} {t : FieldType} (h : Spec.Bfieldtype bs t) : t.Every SyntaxOnly := by
  cases h with
  | mk h => cases h with
    | valtype h => rename_i t; have := valtype_syntax h; cases t <;> first | exact this | trivial
    | packtype => rename_i p _; cases p <;> trivial

/-- What every element of a list is, if what its bytes derive is. -/
theorem list_each {α : Type} {BX : List Byte → α → Prop} {P : α → Prop} (each : ∀ bs x, BX bs x → P x) {bs : List Byte} {xs : List α} (h : Spec.Blist BX bs xs) : ∀ x ∈ xs, P x := by
  cases h with
  | @mk _ _ _ bss _ _ len all =>
    intro x m
    obtain ⟨i, e⟩ := List.getElem?_of_mem m
    have l := (List.getElem?_eq_some_iff.mp e).1
    exact each bss[i] x (all x _ (List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨e, List.getElem?_eq_getElem (len ▸ l)⟩)))

theorem comptype_syntax {bs : List Byte} {ct : CompType} (h : Spec.Bcomptype bs ct) : ct.Every SyntaxOnly := by
  cases h with
  | ARRAY h => exact fieldtype_syntax h
  | STRUCT h => exact list_each (fun _ _ h => fieldtype_syntax h) h
  | FUNC h h' => cases h with | mk h => cases h' with | mk h' => exact ⟨list_each (fun _ _ h => valtype_syntax h) h, list_each (fun _ _ h => valtype_syntax h) h'⟩

theorem subtype_syntax {bs : List Byte} {st : SubType} (h : Spec.Bsubtype bs st) : ∀ f tus ct, st = .SUB f tus ct → ct.Every SyntaxOnly := by
  intro f tus ct e
  cases h with
  | SUB_FINAL_IDX _ h | SUB_IDX _ h | SUB_FINAL h => cases e; exact comptype_syntax h

theorem rectype_syntax {bs : List Byte} {rt : RecType} (h : Spec.Brectype bs rt) : ∀ sts, rt = .REC sts → ∀ st ∈ sts, ∀ f tus ct, st = .SUB f tus ct → ct.Every SyntaxOnly := by
  intro sts e
  cases h with
  | REC h => cases e; exact list_each (fun _ _ h => subtype_syntax h) h
  | REC_2 h => cases e; intro st m; obtain rfl := List.mem_singleton.mp m; exact subtype_syntax h

theorem typesec_written {bs : List Byte} {types : List TypeDef} (h : Spec.Btypesec bs types) : TypesAsWritten types := by
  intro sts m f tus ct m'
  cases h with
  | mk h => cases h with
    | mk => cases m
    | X _ _ _ h =>
      have := list_each (P := fun t => ∀ sts, t = .TYPE (.REC sts) → ∀ st ∈ sts, ∀ f tus ct, st = .SUB f tus ct → ct.Every SyntaxOnly) (fun _ t h sts e => by cases h with | mk h => cases e; exact rectype_syntax h sts rfl) h
      exact this _ m sts rfl _ m' f tus ct rfl

/-- spec 016 FR9: in the types of a module that the binary format derives there are only abstract types and indices, with every choice of proposals. -/
theorem module_written {BIM : List Byte → List Import → Prop} {bs : List Byte} {m : Module} (h : Spec.Bmodule_ BIM bs m) : TypesAsWritten m.types := by
  cases h; exact typesec_written (by assumption)

/-- spec 016 FR9: so the types of a module that is read and valid are what the theorems on matching are about. -/
theorem decoded_types {a : ByteArray} {limits : Limits} {f : Features} {m : Module} {mt : ModuleType} (h : decode a limits f = .ok m) (ok : Spec.Module_ok m mt) :
    ∃ (dts cs : List DefType), Spec.Types_ok noContext m.types dts ∧ addAll #[] m.types = some cs.toArray ∧
      ∀ C : Context, C.TYPES = dts → C.RECS = [] → ValidTypes C ∧ Closures C cs ∧ ∀ ht, SyntaxOnly ht → Spec.Heaptype_ok C ht → Fit C ht :=
  module_types ok (module_written (decode_within.mp h).1.1)

end Wasm.Binary
