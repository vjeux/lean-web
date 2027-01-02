import Wasm.Test.Corrections

/-!
# Texts that the grammars give two meanings

The document says that a production has at most one attribute, and in its prose which meaning is meant in some places where the
grammars have two. The parser has to take the one that is meant, so these say where it must choose.
-/

namespace Wasm.Test.TwoMeanings

open Wasm.Test.Corrections

variable {I : IdCtxt}

/-- spec 016 FR2: `select` is the instruction without types, and also the one with a list of no types, which is never valid. Both parsers
take the first, and give the second only to `select (result)`. -/
theorem select_has_two : Spec.Tplaininstr_ I ["select"] (.SELECT none) ∧ Spec.Tplaininstr_ I ["select"] (.SELECT (some [])) := by
  constructor
  · simpa using Spec.Tplaininstr_.SELECT (I := I) (ts? := none) (bs? := none) rfl (by simp [zip?])
  · simpa using Spec.Tplaininstr_.SELECT (I := I) (ts? := some []) (bs? := some []) rfl (by
      intro a b h
      simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .nil)

/-- A context with the type of a function from nothing to nothing, which has the index 0. -/
def fromNothing : IdCtxt :=
  { nothing with TYPES := [none], TYPEDEFS := [some (.DEF (.REC [.SUB (some .FINAL) [] (.FUNC [] [])]) 0)] }

/-- spec 016 FR2: where such a type is there, a block without a type has no result, and also the type with this index. The document says that
an empty type use, or one with a single result, “is not regarded as an abbreviation” there. -/
theorem block_has_two : Spec.Tblocktype_ fromNothing [] (.RESULT none) ∧ Spec.Tblocktype_ fromNothing [] (.IDX 0) := by
  refine ⟨.RESULT (t? := none) (bs := []) (bs_1 := []) .nil .nil, .IDX (id?s := []) ?_ rfl (by simp)⟩
  exact .abbrev_param (id?s := []) (t_1s := []) (t_2s := []) (x := 0) (bs := []) (bs_1 := []) (bs_2 := ["0"]) rfl .nil .nil rfl
    (fun i hi => absurd hi (by simp)) (.mk (zero_is_read _)) (.result (bs := ["0"]) (bs_1 := []) (bs_2 := []) (.mk (zero_is_read _)) .nil .nil rfl rfl rfl)

/-- spec 016 FR2: a line comment can end anywhere, since the end of the input is written as nothing: `;;` is one, and so is `;;)`, so that
`(module ;; )` is a module and none. The document says that it goes to the end of the line. -/
theorem line_comments_end_anywhere : Spec.Tlinecomment ";;".toList ∧ Spec.Tlinecomment ";;)".toList :=
  ⟨.mk (bss := []) (by simp) (.case_2 .mk), .mk (bss := [[')']]) (by
    simp only [List.mem_singleton, forall_eq]
    exact .mk (char_is_read ')') (by decide) (by decide)) (.case_2 .mk)⟩

/-- spec 016 FR2: what stands in a folded instruction need not be folded: `(drop i32.const 0)`. SpiderMonkey reads it, the reference
interpreter does not, and the document says “nested folded instructions”. -/
theorem operands_need_not_be_folded :
    Spec.Tfoldedinstr_ I ["(", "drop", "i32.const", "0", ")"] [.CONST .I32 (0 : BitVec 32), .DROP] := by
  have const : Spec.Tplaininstr_ I ["i32.const", "0"] (.CONST .I32 (0 : BitVec 32)) :=
    .CONST_I32 (bs := ["0"]) (.token (by decide) (.mk (.uN (.num (.digit .mk) (by decide) rfl))))
  have operand : Spec.Tinstrs_ I ["i32.const", "0"] [.CONST .I32 (0 : BitVec 32)] := by
    simpa using Spec.Tinstrs_.instrs_2 (.plaininstr const) no_instructions
  have both : Spec.Tinstrs_ I ["i32.const", "0", "drop"] [.CONST .I32 (0 : BitVec 32), .DROP] :=
    .instrs_2 (bs := ["i32.const", "0"]) (bs_1 := ["drop"]) (.plaininstr const)
      (.instrs_2 (bs := ["drop"]) (bs_1 := []) (.plaininstr .DROP) no_instructions)
  exact .abbrev_plaininstr (bs := ["drop"]) (bs_1 := ["i32.const", "0"]) .DROP operand both

end Wasm.Test.TwoMeanings
