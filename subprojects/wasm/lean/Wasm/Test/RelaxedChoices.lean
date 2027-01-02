import Wasm.Operators.Relaxed

/-!
# Choices that make a difference

`Wasm.Operators.Relaxed` has the theorems on when a relaxed operator's choice makes none. Here are operands for which it does, those that the document's notes name.
-/

namespace Wasm.Sentences

/-- The parameters of the relaxed operations, all with one choice. -/
def chosen (two : Relaxed2) (four : Relaxed4) : Choices := ⟨true, two, four, four, two, two, two, two, two, two, two, ()⟩

/-- With the choices 0 and 1 of an implementation. -/
def first : Choices := chosen ⟨0, by decide⟩ ⟨0, by decide⟩
def other : Choices := chosen ⟨1, by decide⟩ ⟨1, by decide⟩

/-- spec 016 FR1, FR3: for the operands that the notes name, the choice does make a difference: a product that has more digits than a
number, two zeroes with different signs, a product that overflows, the index 16, a negative factor, a mask with set and cleared bits. -/
theorem choices_make_a_difference :
    Spec.frelaxed_madd_ first 32 (.POS (.NORM 1 0 (by decide +kernel))) (.POS (.NORM 1 0 (by decide +kernel))) (.NEG (.NORM 2 0 (by decide +kernel))) ≠
      Spec.frelaxed_madd_ other 32 (.POS (.NORM 1 0 (by decide +kernel))) (.POS (.NORM 1 0 (by decide +kernel))) (.NEG (.NORM 2 0 (by decide +kernel))) ∧
    Spec.frelaxed_min_ first 32 (.POS (.SUBNORM 0 (by decide +kernel))) (.NEG (.SUBNORM 0 (by decide +kernel))) ≠
      Spec.frelaxed_min_ other 32 (.POS (.SUBNORM 0 (by decide +kernel))) (.NEG (.SUBNORM 0 (by decide +kernel))) ∧
    Spec.frelaxed_max_ first 32 (.NEG (.SUBNORM 0 (by decide +kernel))) (.POS (.SUBNORM 0 (by decide +kernel))) ≠
      Spec.frelaxed_max_ other 32 (.NEG (.SUBNORM 0 (by decide +kernel))) (.POS (.SUBNORM 0 (by decide +kernel))) ∧
    Spec.irelaxed_q15mulr_ first 16 .S 0x8000 0x8000 ≠ Spec.irelaxed_q15mulr_ other 16 .S 0x8000 0x8000 ∧
    Spec.irelaxed_swizzle_lane_ first 8 (List.replicate 16 1) 16 ≠ Spec.irelaxed_swizzle_lane_ other 8 (List.replicate 16 1) 16 ∧
    Spec.extend__ 8 16 .S 0xFF ≠ Spec.extend__ 8 16 .U 0xFF ∧
    Spec.irelaxed_laneselect_ first 8 0xFF 0 0x0F ≠ Spec.irelaxed_laneselect_ other 8 0xFF 0 0x0F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `i8x16` and `i16x8`. -/
def bytes16 : IShape := .mk (.X .I8 (.mk 16 (by decide)) (by decide)) (by decide)
def words8 : IShape := .mk (.X .I16 (.mk 8 (by decide)) (by decide)) (by decide)

/-- `i16x8.relaxed_dot_i8x16_i7x16_s`. -/
def dot (P : Choices) (v_1 v_2 : BitVec 128) : Option (BitVec 128) :=
  Spec.vextbinop__ P bytes16 words8 (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S (by decide)) v_1 v_2

/-- spec 016 FR1, FR3: "Relaxed dot product is implementation-dependent when the second operand is negative in a signed" interpretation: the
product of 1 and -1 is -1 with one choice, and 255 with the other. -/
theorem dot_of_a_negative_number : dot first 1 0xFF = some 0xFFFF ∧ dot other 1 0xFF = some 0xFF := by decide +kernel

end Wasm.Sentences
