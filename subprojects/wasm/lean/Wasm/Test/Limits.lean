import Wasm.Limits.Later
import Wasm.Limits.Refuse
import Wasm.Test.Runs

/-!
# Each dimension that can be limited

Modules and runs with a known number of each thing that the document's appendix lets an implementation limit. They pass where as many are allowed, and where one less is, the answer names the dimension. The numbers are counted by
hand, and a comment says what there is.
-/

namespace Wasm.Test.Limits

open Limit

/-- Only this dimension has a limit. -/
def only {δ : Type} [DecidableEq δ] (d : δ) (most : Nat) : δ → Option Nat := fun d' => if d' = d then some most else none

/-! ## The structure of a module -/

/-- A text with so many of this is a module where that many are allowed, and where one less is, it is refused for that. -/
def hasOf (text : String) (d : Structure) (count : Nat) : Bool :=
  (match parse { structure_ := only d count } text with | .ok _ => true | .error _ => false) &&
    match parse { structure_ := only d (count - 1) } text with
    | .error (.structure_ d' most) => d' = d ∧ most = count - 1
    | _ => false

/-- Six types, three of them in the first group; the third type has two above it, one above the other. There are two functions, two tables, two memories, three globals and two tags, of which one each is imported. -/
def whole : String := "
  (rec (type $s (sub (struct (field i32) (field i64)))) (type $t (sub $s (struct (field i32) (field i64) (field f32)))) (type $u (sub $t (struct (field i32) (field i64) (field f32) (field f64)))))
  (type $f (func (param i32 i32 i32 i32 i32) (result i32)))
  (type $g (func (param i32 i32) (result i32 i32 i32)))
  (type $e (func))
  (import \"m\" \"f\" (func (type $e)))
  (import \"m\" \"table\" (table 1 funcref))
  (import \"m\" \"mem\" (memory 1))
  (import \"n\" \"globals\" (global i32))
  (import \"m\" \"é\" (tag (type $e)))
  (table 2 funcref)
  (memory 1)
  (global i32 (i32.const 1))
  (global i32 (i32.add (i32.const 1) (i32.add (i32.const 2) (i32.const 3))))
  (tag (type $e))
  (elem func 0 0 0)
  (elem (table 1) (i32.const 0) func 1)
  (data \"four\") (data \"\") (data \"seventh\")
  (export \"a\" (func 1)) (export \"b\" (memory 0))
  (func (type $f) (local i32 i64 f32 f64) (local.get 0) (block (type $g) (drop) (drop) (i32.const 1) (i32.const 2) (i32.const 3)) (drop) (drop))"

/-- spec 016 FR13: what a module has of each dimension, and that it is refused where less is allowed. -/
def modules_are_refused_for_their_size : Bool :=
  let has := hasOf whole
  has .types 6 ∧ has .functions 2 ∧ has .tables 2 ∧ has .memories 2 ∧ has .globals 3 ∧ has .tags 2 ∧ has .elementSegments 2 ∧ has .dataSegments 3 ∧ has .imports 5 ∧ has .exports 2 ∧
  has .subtypesOfGroup 3 ∧ has .subtypingDepth 2 ∧ has .fields 4 ∧ has .parameters 5 ∧ has .results 3 ∧ has .blockParameters 2 ∧ has .blockResults 3 ∧ has .locals 4 ∧
  -- The five constants and operators of the second global; three references to functions; seven bytes of data; the name `globals`, and two bytes for `é`, which is U+00E9.
  has .constantInstructions 5 ∧ has .elementSegment 3 ∧ has .dataSegment 7 ∧ has .name 7 ∧ has .characters 0xE9

#guard modules_are_refused_for_their_size

/-- A function with two blocks, one in the other, and then a loop: eleven instructions, of which six are in the first block. The `br_table` has three labels. From `br 1`, which goes behind the first block, there is the `nop` behind it
and the one behind the second block. The branch in the loop goes back to its first instruction, and there is none in between. -/
def branches : String := "(func
  (block                                     ;; 0
    (block                                   ;; 1
      (i32.const 0) (br_table 0 1 0)         ;; 2, 3
      (br 1) (nop))                          ;; 4, 5
    (nop))                                   ;; 6
  (loop                                      ;; 7
    (nop) (br 0))                            ;; 8, 9
  (nop))                                     ;; 10"

/-- spec 016 FR13: what a function has of each dimension of its instructions. -/
def functions_are_measured : Bool :=
  let has := hasOf branches
  has .instructions 11 ∧ has .instructionsOfBlock 6 ∧ has .blocks 3 ∧ has .blockDepth 2 ∧ has .tableLabels 3 ∧
  -- The `br_table` at 3 goes to 7, behind the instructions 4, 5 and 6; its label 1 is the outer block.
  has .branchDistance 3 ∧ has .branchDepth 1 ∧
  -- A branch out of a function goes behind its last instruction, and one in the second half of an `if` is behind all of the first.
  hasOf "(func (br 0) (nop) (nop) (nop))" .branchDistance 3 ∧ hasOf "(func (if (i32.const 0) (then (br 0) (nop)) (else (nop) (nop))))" .branchDistance 3 ∧
  hasOf "(type $a (array i32)) (func (drop (array.new_fixed $a 3 (i32.const 0) (i32.const 0) (i32.const 0))))" .fixedArray 3

#guard functions_are_measured

/-! ## Its bytes -/

/-- Four sections, of 6, 2, 14 and 12 bytes. The third one has the constant expressions `i32.const 42` and `i32.const 1, i32.const 2, i32.add`, of 3 and 6 bytes with their `end`. The code of the only function has 10 bytes: no locals, a
block of 8 with a loop of 3 in it, and its `end`. -/
def bytes : ByteArray := ⟨#[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
  0x01, 0x06, 0x01, 0x60, 0x01, 0x7F, 0x01, 0x7F,
  0x03, 0x02, 0x01, 0x00,
  0x06, 0x0E, 0x02, 0x7F, 0x00, 0x41, 0x2A, 0x0B, 0x7F, 0x00, 0x41, 0x01, 0x41, 0x02, 0x6A, 0x0B,
  0x0A, 0x0C, 0x01, 0x0A, 0x00, 0x02, 0x7F, 0x20, 0x00, 0x03, 0x40, 0x0B, 0x0B, 0x0B]⟩

/-- spec 016 FR13: what the bytes of a module have of each dimension, and that they are refused where less is allowed. -/
def bytes_are_refused_for_their_size : Bool :=
  let has (d : Binary) (count : Nat) : Bool :=
    (match decode { binary := only d count } bytes with | .ok _ => true | .error _ => false) &&
      match decode { binary := only d (count - 1) } bytes with
      | .error (.binary d' most) => d' = d ∧ most = count - 1
      | _ => false
  has .module 50 ∧ has .section_ 14 ∧ has .code 10 ∧ has .block 8 ∧ has .constant 6 ∧ has .sections 4

#guard bytes_are_refused_for_their_size

/-- spec 016 FR13: a few bytes can ask for a function with 2^32 - 1 locals, and with a limit they are refused before there is a list of them. -/
def locals_are_counted_first : Bool :=
  let head : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00, 0x01, 0x04, 0x01, 0x60, 0x00, 0x00, 0x03, 0x02, 0x01, 0x00]
  -- One group of 2^32 - 1 locals of type `i32`, and the `end`.
  let code : List UInt8 := [0x0A, 0x0A, 0x01, 0x08, 0x01, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x7F, 0x0B]
  match decode { structure_ := only .locals 50000 } ⟨(head ++ code).toArray⟩ with
  | .error (.structure_ .locals most) => most = 50000
  | _ => false

#guard locals_are_counted_first

/-! ## Its text -/

/-- 65 characters and 21 tokens, the longest of them `i32.const`; the constants are in an `add`, and that in a `drop`. The identifier has three characters without its `$`, and no character is above `u`. -/
def folded : String := "(module (func $abc (drop (i32.add (i32.const 1) (i32.const 2)))))"

/-- spec 016 FR13: what a text has of each dimension, and that it is refused where less is allowed. -/
def texts_are_refused_for_their_size : Bool :=
  let has (d : Text) (count : Nat) : Bool :=
    (match parse { text := only d count } folded with | .ok _ => true | .error _ => false) &&
      match parse { text := only d (count - 1) } folded with
      | .error (.text d' most) => d' = d ∧ most = count - 1
      | _ => false
  has .source 65 ∧ has .element 21 ∧ has .token 9 ∧ has .folded 3 ∧ has .identifiers 3 ∧ has .characters 117

#guard texts_are_refused_for_their_size

/-! ## A run -/

/-- A call of `f` gives its values where there may be so many of this, and ends with the dimension where there may be one less. -/
def runsWith (text : String) (d : Execution) (count : Nat) : Bool :=
  let came (most : Nat) : Runs.Came := Runs.call text (frames := none) (most := some (only d most))
  (match came count with | .ended (.values _) => true | _ => false) && came (count - 1) = .ended (.exhausted d (count - 1))

/-- spec 016 FR3, FR13: **every dimension of a run is a parameter of a profile**: a run that has as many as are allowed goes on to its end, and one that has more ends at the dimension. -/
def runs_end_at_each_limit : Bool :=
  let f (is : String) (before : String := "") : String := s!"{before} (func $f (export \"f\") {is})"
  -- What a module defines.
  runsWith (f "") .moduleInstances 1 ∧ runsWith (f "" "(func) (func)") .functionInstances 3 ∧ runsWith (f "" "(table 1 funcref) (table 1 funcref)") .tableInstances 2 ∧ runsWith (f "" "(memory 1) (memory 1)") .memoryInstances 2 ∧
  -- `$evalglobals` allocates a global for the constant expressions behind it, and `$allocmodule` allocates it again for the instance.
  runsWith (f "" "(global i32 (i32.const 0))") .globalInstances 2 ∧ runsWith (f "" "(tag) (tag) (tag)") .tagInstances 3 ∧ runsWith (f "" "(table 5 funcref) (table 2 funcref)") .table 5 ∧ runsWith (f "" "(memory 2) (memory 1)") .memory 131072 ∧
  -- What a run allocates.
  runsWith (f "(drop (struct.new $s)) (drop (struct.new $s))" "(type $s (struct))") .structureInstances 2 ∧
  runsWith (f "(drop (array.new_default $a (i32.const 7))) (drop (array.new_default $a (i32.const 3)))" "(type $a (array i32))") .arrayInstances 2 ∧
  runsWith (f "(drop (array.new_default $a (i32.const 7))) (drop (array.new_default $a (i32.const 3)))" "(type $a (array i32))") .array 7 ∧
  runsWith (f "(block $b (try_table (catch $t $b) (throw $t))) (block $b (try_table (catch $t $b) (throw $t)))" "(tag $t)") .exceptionInstances 2 ∧
  -- The body of a function has a label of its own; a `try_table` has one, and a handler.
  runsWith (f "(block (block (block (nop))))") .labels 4 ∧ runsWith (f "(block $b (try_table (catch_all $b) (try_table (catch_all $b) (nop))))") .handlers 2 ∧
  -- The call that waits has a label, too.
  runsWith (f "(call 0) (nop)" "(func (block (nop)))") .labels 3 ∧
  runsWith (f "(drop (i32.add (i32.const 1) (i32.add (i32.const 2) (i32.const 3))))") .values 3 ∧
  -- Three labels are dropped by a branch to the third one, with the values in all of its blocks but those that it takes along.
  runsWith (f "(block (block (block (br 2))))") .droppedLabels 3 ∧
  runsWith (f "(drop (block (result i32) (i32.const 1) (i32.const 2) (block (i32.const 3) (i32.const 4) (br 1)) (unreachable)))") .droppedValues 3

#guard runs_end_at_each_limit

/-- spec 016 FR13: calls in one another have a limit of their own. -/
def frames_have_a_limit : Bool :=
  let text := "(func (export \"f\") (call 1)) (func (call 2)) (func)"
  Runs.call text (frames := some 3) = Runs.i32s [] ∧ Runs.call text (frames := some 2) = .ended (.exhausted .frames 2)

#guard frames_have_a_limit

/-! ## Validation at the first call -/

/-- The function `g` leaves an `i64` for its result of type `i32`. -/
def half : String := "(func (export \"f\") (result i32) (i32.const 7)) (func (export \"g\") (result i32) (i64.const 7)) (func (export \"h\") (result i32) (call 1))"

/-- What the calls of `f`, `g` and `h` come to, one after the other in the same instance, when functions are validated at their first call. -/
def laterCalls (names : List String) : List (Option Machine.Outcome) := Option.getD (dflt := []) do
  let m ← (Wasm.Text.parse half).toOption
  let (m', _) ← (validateLater m).toOption
  let (i, c) ← (Machine.instantiate Machine.Profile.deterministic {} m' []).toOption
  let .done s (.values _) := Machine.run .deterministic Machine.first 100 c | none
  return names.map fun name => do
    let .done _ o := Machine.run .deterministic Machine.first 100 (← Machine.callExport s i name []) | none
    return o

/-- spec 016 FR13: a module with a function that is not valid is refused; and when functions are validated at their first call, it has an instance, and only each call of that one traps. The engines do that, too: V8 with
`--wasm-lazy-validation`, and JavaScriptCore always. Their exception is a `CompileError`. -/
def functions_can_be_validated_later : Bool :=
  (match (Wasm.Text.parse half).toOption.map (validate ·) with | some (.error (.operands [.I32] [.I64])) => true | _ => false) &&
  laterCalls ["f", "g", "g", "h", "f"] = [some (.values [Machine.i32 7]), some (.trap .unreachable), some (.trap .unreachable), some (.trap .unreachable), some (.values [Machine.i32 7])] &&
  -- What is no function's code is looked at before.
  (match (Wasm.Text.parse "(global i32 (i64.const 1))").toOption.map (validateLater ·) with | some (.error _) => true | _ => false)

#guard functions_can_be_validated_later

end Wasm.Test.Limits
