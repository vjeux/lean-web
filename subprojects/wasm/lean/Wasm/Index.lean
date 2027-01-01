import Wasm.Binary.Types
import Wasm.Gen.BinaryInstructions
import Wasm.Gen.SoundnessConfigurations
import Wasm.Soundness

/-!
# The indices of the document

`appendix/index-types.rst` has the code of each type, `index-instructions.py` the opcode, the name, the type and the rules of each instruction, and `index-rules.rst` every judgement. What they say is here for the
types; a test compares the other two with the source, row by row (`the_indices_of_the_document_are_covered`; spec 016 FR1). Where an index is not what the grammars and rules have is in
`docs/spec-issues/wasm-indices.md`.
-/

namespace Wasm.Index

/-- The rows of the index of types that have a code: the byte, and the number of seven bits that it is. -/
def codes : List (Byte × Int) :=
  [(0x7F, -1), (0x7E, -2), (0x7D, -3), (0x7C, -4), (0x7B, -5), (0x78, -8), (0x77, -9), (0x74, -12), (0x73, -13), (0x72, -14), (0x71, -15), (0x70, -16), (0x6F, -17), (0x6E, -18), (0x6D, -19),
    (0x6C, -20), (0x6B, -21), (0x6A, -22), (0x69, -23), (0x64, -28), (0x63, -29), (0x60, -32), (0x5F, -33), (0x5E, -34), (0x50, -48), (0x4F, -49), (0x4E, -50), (0x40, -64)]

/-- spec 016 FR1: each code is the number beside it, "(-1 as `s7`)", in the signed format of seven bits. -/
theorem codes_are_numbers : ∀ c ∈ codes, ∃ i : sN 7, i.toInt = c.2 ∧ Spec.BsN 7 [c.1] i := by
  intro c h
  have key : ∀ c ∈ codes, ∃ i : sN 7, i.toInt = c.2 ∧ 64 ≤ c.1.toNat ∧ c.1.toNat < 2 ^ 7 ∧ (c.1.toNat : Int) ≥ ((2 ^ 7 : Nat) : Int) - ((2 ^ (7 - 1) : Nat) : Int) ∧
      sN.mk? 7 ((c.1.toNat : Int) - ((2 ^ 7 : Nat) : Int)) = some i := by
    have all : codes.all (fun c => decide (64 ≤ c.1.toNat ∧ c.1.toNat < 2 ^ 7 ∧ (c.1.toNat : Int) ≥ ((2 ^ 7 : Nat) : Int) - ((2 ^ (7 - 1) : Nat) : Int)) &&
        match sN.mk? 7 ((c.1.toNat : Int) - ((2 ^ 7 : Nat) : Int)) with | some i => i.toInt == c.2 | none => false) = true := by decide +kernel
    intro c h
    have := List.all_eq_true.mp all c h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨a, b, d⟩, e⟩ := this
    split at e
    · next i found => exact ⟨i, by simpa using e, a, b, d, found⟩
    · cases e
  obtain ⟨i, is, low, high, small, found⟩ := key c h
  exact ⟨i, is, .byte_2 .mk low high (by decide) small found⟩

/-- spec 016 FR1: the code of each type, for all rows of the index that have one. The codes of number, vector, packed and heap types are the whole type. -/
theorem codes_of_types :
    (Spec.Bnumtype [0x7F] .I32 ∧ Spec.Bnumtype [0x7E] .I64 ∧ Spec.Bnumtype [0x7D] .F32 ∧ Spec.Bnumtype [0x7C] .F64 ∧ Spec.Bvectype [0x7B] .V128 ∧ Spec.Bpacktype [0x78] .I8 ∧ Spec.Bpacktype [0x77] .I16) ∧
      (Spec.Bheaptype [0x74] .NOEXN ∧ Spec.Bheaptype [0x73] .NOFUNC ∧ Spec.Bheaptype [0x72] .NOEXTERN ∧ Spec.Bheaptype [0x71] .NONE ∧ Spec.Bheaptype [0x70] .FUNC ∧ Spec.Bheaptype [0x6F] .EXTERN ∧
        Spec.Bheaptype [0x6E] .ANY ∧ Spec.Bheaptype [0x6D] .EQ ∧ Spec.Bheaptype [0x6C] .I31 ∧ Spec.Bheaptype [0x6B] .STRUCT ∧ Spec.Bheaptype [0x6A] .ARRAY ∧ Spec.Bheaptype [0x69] .EXN) ∧
      (∀ bs ht, Spec.Bheaptype bs ht → Spec.Breftype ([0x64] ++ bs) (.REF none ht) ∧ Spec.Breftype ([0x63] ++ bs) (.REF (some .NULL) ht)) ∧
      (∀ bs bs_1 t_1s t_2s, Spec.Bresulttype bs t_1s → Spec.Bresulttype bs_1 t_2s → Spec.Bcomptype ([0x60] ++ bs ++ bs_1) (.FUNC t_1s t_2s)) ∧
      (∀ bs fts, Spec.Blist Spec.Bfieldtype bs fts → Spec.Bcomptype ([0x5F] ++ bs) (.STRUCT fts)) ∧ (∀ bs ft, Spec.Bfieldtype bs ft → Spec.Bcomptype ([0x5E] ++ bs) (.ARRAY ft)) ∧
      (∀ bs bs_1 xs ct, Spec.Blist Spec.Btypeidx bs xs → Spec.Bcomptype bs_1 ct →
        Spec.Bsubtype ([0x50] ++ bs ++ bs_1) (.SUB none (xs.map .IDX) ct) ∧ Spec.Bsubtype ([0x4F] ++ bs ++ bs_1) (.SUB (some .FINAL) (xs.map .IDX) ct)) ∧
      (∀ bs sts, Spec.Blist Spec.Bsubtype bs sts → Spec.Brectype ([0x4E] ++ bs) (.REC sts)) ∧ Spec.Bblocktype [0x40] (.RESULT none) :=
  ⟨⟨.I32, .I64, .F32, .F64, .mk, .I8, .I16⟩, ⟨.absheaptype .NOEXN, .absheaptype .NOFUNC, .absheaptype .NOEXTERN, .absheaptype .NONE, .absheaptype .FUNC, .absheaptype .EXTERN, .absheaptype .ANY, .absheaptype .EQ,
      .absheaptype .I31, .absheaptype .STRUCT, .absheaptype .ARRAY, .absheaptype .EXN⟩, fun _ _ g => ⟨.REF g, .REF_NULL g⟩, fun _ _ _ _ g g' => .FUNC g g', fun _ _ g => .STRUCT g, fun _ _ g => .ARRAY g,
    fun _ _ _ _ g g' => ⟨.SUB_IDX g g', .SUB_FINAL_IDX g g'⟩, fun _ _ g => .REC g, .RESULT⟩

/-- Between 0x40 and 0x7F, the bytes that the index calls reserved: all that is no code. It has `0x78 .. 0x75` for the third range, whose first two are the packed types (`wasm-indices`). -/
def reserved : List Byte :=
  [0x7A, 0x79, 0x76, 0x75, 0x68, 0x67, 0x66, 0x65, 0x62, 0x61, 0x5D, 0x5C, 0x5B, 0x5A, 0x59, 0x58, 0x57, 0x56, 0x55, 0x54, 0x53, 0x52, 0x51, 0x4D, 0x4C, 0x4B, 0x4A, 0x49, 0x48, 0x47, 0x46, 0x45, 0x44, 0x43, 0x42, 0x41]

/-- spec 016 FR1: the codes and the reserved bytes are all from 0x40 to 0x7F. -/
theorem every_code_is_there : ∀ b : Byte, 0x40 ≤ b ∧ b ≤ 0x7F ↔ b ∈ codes.map (·.1) ++ reserved := by
  have key : (List.range 256).all (fun n => decide ((0x40 ≤ UInt8.ofNat n ∧ UInt8.ofNat n ≤ 0x7F) ↔ UInt8.ofNat n ∈ codes.map (·.1) ++ reserved)) = true := by decide +kernel
  intro b
  have := of_decide_eq_true (List.all_eq_true.mp key b.toNat (List.mem_range.mpr b.toNat_lt))
  rwa [UInt8.ofNat_toNat] at this

theorem heap_not_reserved {b : Byte} {bs : List Byte} {ht : HeapType} (g : Spec.Babsheaptype (b :: bs) ht) : b ∉ reserved := by cases g <;> decide

theorem value_not_reserved {b : Byte} {bs : List Byte} {t : ValType} (g : Spec.Bvaltype (b :: bs) t) : b ∉ reserved := by
  cases g with
  | numtype g => cases g <;> decide
  | vectype g => cases g; decide
  | reftype g =>
    generalize e : b :: bs = cs at g
    cases g with
    | REF_NULL _ => cases e; decide
    | REF _ => cases e; decide
    | REF_NULL_2 g => subst e; exact heap_not_reserved g

theorem composite_not_reserved {b : Byte} {bs : List Byte} {ct : CompType} (g : Spec.Bcomptype (b :: bs) ct) : b ∉ reserved := by
  generalize e : b :: bs = cs at g
  cases g <;> · simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, _⟩ := e; decide

theorem sub_not_reserved {b : Byte} {bs : List Byte} {st : SubType} (g : Spec.Bsubtype (b :: bs) st) : b ∉ reserved := by
  generalize e : b :: bs = cs at g
  cases g with
  | SUB_FINAL_IDX _ _ | SUB_IDX _ _ => simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, _⟩ := e; decide
  | SUB_FINAL g => subst e; exact composite_not_reserved g

/-- spec 016 FR1: no type begins with a reserved byte. -/
theorem reserved_begin_no_type {b : Byte} {bs : List Byte} (h : b ∈ reserved) :
    (∀ t, ¬Spec.Bvaltype (b :: bs) t) ∧ (∀ pt, ¬Spec.Bpacktype (b :: bs) pt) ∧ (∀ ct, ¬Spec.Bcomptype (b :: bs) ct) ∧ (∀ st, ¬Spec.Bsubtype (b :: bs) st) ∧ ∀ rt, ¬Spec.Brectype (b :: bs) rt := by
  refine ⟨fun _ g => value_not_reserved g h, fun _ g => ?_, fun _ g => composite_not_reserved g h, fun _ g => sub_not_reserved g h, fun _ g => ?_⟩
  · revert h; cases g <;> decide
  · generalize e : b :: bs = cs at g
    cases g with
    | REC _ => simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, _⟩ := e; revert h; decide
    | REC_2 g => subst e; exact sub_not_reserved g h

/-! ## What the decoder does with them -/

/-- The bytes of the index from 0x40 to 0x7F: a code begins a type, and a reserved one begins none. -/
def Rows : Prop := (∀ b : Byte, 0x40 ≤ b ∧ b ≤ 0x7F ↔ b ∈ codes.map (·.1) ++ reserved) ∧ (∀ c ∈ codes, ∃ i : sN 7, i.toInt = c.2 ∧ Spec.BsN 7 [c.1] i) ∧
  ∀ b ∈ reserved, ∀ (a : ByteArray), a[0]? = some b → ∀ (t : ValType) (j : Nat), Binary.Bvaltype.read a 0 ≠ .ok t j

theorem value_not_empty {t : ValType} (g : Spec.Bvaltype [] t) : False := by
  cases g with
  | numtype g => cases g
  | vectype g => cases g
  | reftype g =>
    generalize e : ([] : List Byte) = cs at g
    cases g with
    | REF_NULL _ | REF _ => cases e
    | REF_NULL_2 g => subst e; cases g

/-- spec 016 FR1, FR2: **the index of types and the decoder agree**: of the bytes from 0x40 to 0x7F each is a code or reserved, and where the decoder is asked for a value type, it reads none from a reserved byte on. -/
theorem rows : Rows := by
  refine ⟨every_code_is_there, codes_are_numbers, fun b mem a first t j h => ?_⟩
  obtain ⟨bs, ⟨s, _⟩, g⟩ := (Binary.Bvaltype.reads a.size a 0 (Nat.zero_le _) (by omega) t j).mp h
  cases bs with
  | nil => exact value_not_empty g
  | cons b' bs =>
    have here : a.data.toList[0]? = some b' := by
      rw [List.drop_zero] at s; rw [s]; rfl
    have there : a.data.toList[0]? = some b := by
      rw [Array.getElem?_toList]
      obtain ⟨less, e⟩ := getElem?_eq_some_iff.mp first
      exact Array.getElem?_eq_some_iff.mpr ⟨less, e⟩
    obtain rfl : b' = b := Option.some.inj (here.symm.trans there)
    exact (reserved_begin_no_type mem).1 t g

end Wasm.Index
