import Wasm.Test.RelaxedChoices
import Wasm.Test.Runs

/-!
# Runs with operators that have several results

`Wasm.Operators.Open` has the theorems that the machine has the results of the source. Here are programs that ask for one of them.
-/

namespace Wasm.Test.OpenResults

open Machine Runs

/-- With every choice open, and the second one of each relaxed operator. -/
def open_ : Choices := Sentences.other

/-- spec 016 FR3, FR11: a relaxed truncation of a NaN and of numbers out of range has a result, that of `trunc_sat` in the deterministic profile. -/
def truncations_out_of_range_have_a_result : Bool :=
  let lanes (instruction vector : String) : List Came := [0, 1, 2, 3].map fun i => body s!"(result i32) (i32x4.extract_lane {i} ({instruction} (v128.const {vector})))"
  lanes "i32x4.relaxed_trunc_f32x4_s" "f32x4 nan inf -inf 5e9" = [i32s [0], i32s [0x7FFFFFFF], i32s [0x80000000], i32s [0x7FFFFFFF]] ∧
  lanes "i32x4.relaxed_trunc_f32x4_u" "f32x4 nan:0x1 -1 3e9 5e9" = [i32s [0], i32s [0], i32s [3000000000], i32s [0xFFFFFFFF]] ∧
  lanes "i32x4.relaxed_trunc_f64x2_s_zero" "f64x2 -3e9 -nan" = [i32s [0x80000000], i32s [0], i32s [0], i32s [0]] ∧
  lanes "i32x4.relaxed_trunc_f64x2_u_zero" "f64x2 inf 7.9" = [i32s [0xFFFFFFFF], i32s [7], i32s [0], i32s [0]]

#guard truncations_out_of_range_have_a_result

/-- spec 016 FR3, FR14: a run can take the last one of 2^52 NaNs and of 2^128 vectors, and nothing makes the list. -/
def every_result_can_be_taken : Bool :=
  let text := "(func (export \"f\") (result i64) (i64.reinterpret_f64 (f64.sqrt (f64.const nan:0x1))))"
  let vector := "(func (export \"f\") (result i32) (i32x4.extract_lane 3 (i32x4.relaxed_trunc_f32x4_s (v128.const f32x4 nan nan nan nan))))"
  call text [] first (choices := open_) = .ended (.values [.CONST .I64 0x7FF8000000000000]) ∧ call text [] last (choices := open_) = .ended (.values [.CONST .I64 0xFFFFFFFFFFFFFFFF]) ∧
  call vector [] first (choices := open_) = i32s [0] ∧ call vector [] last (choices := open_) = i32s [0xFFFFFFFF]

#guard every_result_can_be_taken

end Wasm.Test.OpenResults
