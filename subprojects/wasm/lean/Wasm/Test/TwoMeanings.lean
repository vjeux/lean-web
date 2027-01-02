import Wasm.Test.Corrections

/-!
# Texts that the grammars give two meanings

The document says that a production has at most one attribute, and in its prose which meaning is meant in some places where the
grammars have two. The parser has to take the one that is meant, so these say where it must choose.
-/

namespace Wasm.Test.TwoMeanings

open Wasm.Test.Corrections

variable {I : IdCtxt}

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
