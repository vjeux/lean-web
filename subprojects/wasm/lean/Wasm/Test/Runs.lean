import Wasm.Machine.Instance
import Wasm.Text.Parser
import Wasm.Validation.Modules

/-!
# What the parser, the validator and the machine do together

Modules written as text here, not taken from the core suite: each condition that ends a run in a trap, the choice that growing leaves open, calls that need no more room than one, and why a module is refused.
-/

namespace Wasm.Test.Runs

open Machine

/-- What came of a text: why it was refused, or how the call of its export `f` ended. -/
inductive Came where
  | malformed (why : Text.Malformed)
  | invalid (why : Validation.Invalid)
  | link (why : LinkError)
  | ended (o : Outcome)
  | other
deriving DecidableEq

/-- The last one of so many results. -/
def last (count : Nat) : Nat := count - 1

/-- The call of `f` in a text, with a choice where one is open, and room for so many frames and for the most of each other dimension. -/
def call (text : String) (arguments : List Val := []) (pick : Nat → Nat := Machine.first) (frames : Option Nat := some 100) (choices : Choices := Profile.deterministic.choices)
    (most : Option (Limit.Execution → Option Nat) := none) : Came :=
  let P : Profile := { choices := choices, frames := frames, most := most }
  match Text.parse text with
  | .error e => .malformed e.why
  | .ok m => match validate m with
    | .error why => .invalid why
    | .ok _ => match instantiate P {} m [] with
      | .error why => .link why
      | .ok (i, c) => match run P pick 10000 c with
        | .done s (.values _) =>
          match (callExport s i "f" arguments).map (run P pick 100000) with
          | some (.done _ o) => .ended o
          | _ => .other
        | .done _ o => .ended o
        | _ => .other

/-- A function `f` without parameters, with these instructions, behind these declarations. -/
def body (instructions : String) (declarations : String := "") : Came := call s!"{declarations} (func (export \"f\") {instructions})"

def i32s (ns : List Nat) : Came := .ended (.values (ns.map Machine.i32))

/-! ## Results -/

/-- spec 016 FR2, FR11: names, folded instructions, a loop and a call. -/
def programs_give_their_results : Bool :=
  call "(func $fac (export \"f\") (param $n i32) (result i32) (if (result i32) (i32.eqz (local.get $n)) (then (i32.const 1)) (else (i32.mul (local.get $n) (call $fac (i32.sub (local.get $n) (i32.const 1)))))))" [Machine.i32 5] = i32s [120] ∧
  call "(func (export \"f\") (param $n i32) (result i32) (local $sum i32) (block $out (loop $next (br_if $out (i32.eqz (local.get $n))) (local.set $sum (i32.add (local.get $sum) (local.get $n)))
    (local.set $n (i32.sub (local.get $n) (i32.const 1))) (br $next))) (local.get $sum))" [Machine.i32 10] = i32s [55]

#guard programs_give_their_results

/-- spec 016 FR11: what a memory, a table, a structure, an array and an exception give back. -/
def stores_give_back_what_they_have : Bool :=
  body "(result i32) (i32.store16 (i32.const 3) (i32.const 0x12345)) (i32.load8_u (i32.const 4))" "(memory 1)" = i32s [0x23] ∧
  body "(result i32) (i32.load16_s offset=1 (i32.const 0))" "(memory 1) (data (i32.const 0) \"a\\fe\\ff\")" = i32s [0xFFFFFFFE] ∧
  body "(result i32) (call_indirect (result i32) (i32.const 1))" "(table funcref (elem $a $b)) (func $a (result i32) (i32.const 7)) (func $b (result i32) (i32.const 8))" = i32s [8] ∧
  body "(result i32) (struct.get_s $s 1 (struct.new $s (i32.const 1) (i32.const 0x80)))" "(type $s (struct (field i32) (field (mut i8))))" = i32s [0xFFFFFF80] ∧
  body "(result i32) (array.len (array.new_data $a $d (i32.const 1) (i32.const 2)))" "(type $a (array i16)) (data $d \"abcde\")" = i32s [2] ∧
  body "(result i32) (block $h (result i32) (try_table (catch $e $h) (throw $e (i32.const 9))) (i32.const 0))" "(tag $e (param i32))" = i32s [9]

#guard stores_give_back_what_they_have

/-! ## Traps -/

/-- spec 016 FR11: each condition that ends a run in a trap, and which one it was. -/
def every_trap_is_reached : Bool :=
  let table := "(type $g (func)) (type $a (array (mut i32))) (type $s (struct (field i32))) (table $t 2 funcref) (func $w (param i32)) (elem $n (i32.const 0) $w) (memory 1) (tag $e) (data $d \"abc\")"
  let traps : List (String × Trap) := [
    ("(unreachable)", .unreachable),
    ("(drop (i32.div_u (i32.const 1) (i32.const 0)))", .divideByZero),
    ("(drop (i64.rem_s (i64.const 1) (i64.const 0)))", .divideByZero),
    ("(drop (i32.div_s (i32.const 0x80000000) (i32.const -1)))", .integerOverflow),
    ("(drop (i32.trunc_f32_s (f32.const inf)))", .integerOverflow),
    ("(drop (i32.trunc_f64_u (f64.const 4294967296)))", .integerOverflow),
    ("(drop (i64.trunc_f64_s (f64.const nan)))", .invalidConversion),
    ("(drop (i32.load (i32.const 65533)))", .memoryBounds),
    ("(i32.store8 (i32.const -1) (i32.const 0))", .memoryBounds),
    ("(memory.fill (i32.const 65536) (i32.const 0) (i32.const 1))", .memoryBounds),
    ("(drop (table.get $t (i32.const 2)))", .tableBounds),
    ("(drop (array.get $a (array.new $a (i32.const 0) (i32.const 1)) (i32.const 1)))", .arrayBounds),
    ("(memory.init $d (i32.const 0) (i32.const 2) (i32.const 2))", .dataBounds),
    ("(memory.init $d (i32.const 65536) (i32.const 0) (i32.const 1))", .memoryBounds),
    ("(drop (array.new_data $a $d (i32.const 0) (i32.const 1)))", .dataBounds),
    ("(table.init $t $n (i32.const 0) (i32.const 0) (i32.const 1))", .elemBounds),
    ("(table.init $t $n (i32.const 3) (i32.const 0) (i32.const 0))", .tableBounds),
    ("(call_indirect $t (type $g) (i32.const 2))", .undefinedElement 2),
    ("(call_indirect $t (type $g) (i32.const 1))", .uninitializedElement 1),
    ("(call_indirect $t (type $g) (i32.const 0))", .signature),
    ("(drop (ref.cast (ref i31) (struct.new $s (i32.const 1))))", .cast),
    ("(call_ref $g (ref.null $g))", .nullFunction),
    ("(return_call_ref $g (ref.null $g))", .nullFunction),
    ("(drop (ref.as_non_null (ref.null any)))", .nullReference),
    ("(throw_ref (ref.null exn))", .nullException),
    ("(drop (i31.get_u (ref.null i31)))", .nullI31),
    ("(drop (struct.get $s 0 (ref.null $s)))", .nullStructure),
    ("(drop (array.len (ref.null array)))", .nullArray)]
  traps.all fun (instructions, why) => body instructions table = .ended (.trap why)

#guard every_trap_is_reached

/-- spec 016 FR11: a copy that does not fit changes nothing, not even the part that would. -/
def bulk_operations_that_trap_change_nothing : Bool :=
  let text := "(memory (export \"m\") 1) (func (export \"f\") (memory.fill (i32.const 65530) (i32.const 7) (i32.const 10)))"
  match Text.parse text with
  | .error _ => false
  | .ok m => match instantiate .deterministic {} m [] with
    | .error _ => false
    | .ok (_, c) => match run .deterministic Machine.first 100 c with
      | .done s _ => match (invoke s 0 []).map (run .deterministic Machine.first 100) with
        | some (.done s (.trap .memoryBounds)) => s.mems.any fun mem => mem.bytes.size = 65536 ∧ mem.bytes.data.all (· == 0)
        | _ => false
      | _ => false

#guard bulk_operations_that_trap_change_nothing

/-! ## Choices and room -/

/-- spec 016 FR3: growing may succeed or fail, whatever the size, and both are among the choices. -/
def growth_is_a_choice : Bool :=
  let grow := "(result i32) (memory.grow (i32.const 1))"
  let text := s!"(memory 1 3) (func (export \"f\") {grow})"
  call text = i32s [1] ∧ call text [] last = i32s [0xFFFFFFFF] ∧
  -- Above the limits it only fails.
  call s!"(memory 3 3) (func (export \"f\") {grow})" = i32s [0xFFFFFFFF] ∧
  call "(table 1 externref) (func (export \"f\") (result i32) (table.grow (ref.null extern) (i32.const 2)))" [] last = i32s [0xFFFFFFFF]

#guard growth_is_a_choice

/-- spec 016 FR13: an embedding says how many pages and entries there is room for, and a module that defines more has no instance. -/
def a_module_needs_room_for_what_it_defines : Bool :=
  let P : Profile := { Profile.deterministic with pages := some 3, entries := some 5 }
  let came (text : String) : Option LinkError := match Text.parse text with
    | .error _ => some .missing
    | .ok m => match instantiate P {} m [] with
      | .error why => some why
      | .ok _ => none
  came "(memory 3) (table 5 funcref)" = none ∧ came "(memory i64 4)" = some (.noRoom "a memory") ∧ came "(memory 1) (memory 4)" = some (.noRoom "a memory") ∧
  came "(table 6 funcref)" = some (.noRoom "a table")

#guard a_module_needs_room_for_what_it_defines

/-- spec 016 FR11: a tail call takes the place of its frame, and any other call one more. -/
def tail_calls_do_not_grow_the_stack : Bool :=
  let count (word : String) := s!"(func $f (export \"f\") (param i32) (result i32) (if (result i32) (local.get 0) (then ({word} $f (i32.sub (local.get 0) (i32.const 1)))) (else (i32.const 4))))"
  call (count "return_call") [Machine.i32 2000] = i32s [4] ∧ call (count "call") [Machine.i32 2000] = .ended (.exhausted .frames 100) ∧ call (count "call") [Machine.i32 90] = i32s [4]

#guard tail_calls_do_not_grow_the_stack

/-! ## Annotations -/

/-- spec 016 FR2: in an annotation everything stands that the grammar derives there, also a dollar sign without a name and `@` without an id, and it is white space. A comment in one goes to the end of its line, over the
bracket that would close the annotation. Outside of annotations a dollar sign needs a name. -/
def annotations_are_read_as_the_grammar_has_them : Bool :=
  let empty (text : String) : Bool := match Text.parse text with
    | .ok (.MODULE [] [] [] [] [] [] [] [] [] none []) => true
    | _ => false
  let because (text : String) (why : Text.Malformed) : Bool := call text = .malformed why
  empty "(module (@a $))" ∧ empty "(module (@a $\"\"))" ∧ empty "(module (@a $\"\\ff\"))" ∧ empty "(module (@a (@)))" ∧ empty "(module (@a (@\"\")))" ∧ empty "(module (@a,))" ∧ empty "(module (@\"x\"y))" ∧ empty "(module (@a (@b) $))" ∧
  because "(module (@a ;;))" .unclosedAnnotation ∧ empty "(module (@a ;;)\n))" ∧ because "(module (@\"\"))" .emptyAnnotation ∧ because "(module (@a))\n$" .emptyId ∧
  because "(func $)" .emptyId ∧ because "(func $\"\")" .emptyId ∧ because "(func $\"\\ff\")" .utf8

#guard annotations_are_read_as_the_grammar_has_them

/-! ## Refusals -/

/-- spec 016 FR2, FR12: why a text is no module, with the condition that failed. -/
def texts_are_refused_for_a_reason : Bool :=
  let because (text : String) (why : Text.Malformed) : Bool := call text = .malformed why
  because "(func (i32.nothing))" (.reserved "i32.nothing") ∧ because "(func (i32.const 0x1_0000_0000))" .constantRange ∧ because "(func (br $l))" (.unknown "label" "l") ∧
  because "(func $f) (func $f)" (.duplicate "function" "f") ∧ because "(func) (import \"a\" \"b\" (func))" (.importAfter "function") ∧ because "(func block $a end $b)" .mismatchingLabel ∧ because "(func (block $a end $b))" (.unexpectedToken "end") ∧
  because "(func (param $x i32) (local $x i32))" (.duplicate "local" "x") ∧ because "(type $t (func)) (func (type $t) (param i32))" .inlineType ∧
  because "(memory 1) (func (drop (i32.load align=3 (i32.const 0))))" .alignment ∧ because "(func (v128.const i64x2 1) (drop))" .laneLiterals ∧
  because "(func (i32.const nan:canonical))" (.reserved "nan:canonical") ∧ because "(@a (func)" .unclosedAnnotation ∧ because "(; (; ;)" .unclosedComment ∧ because "(func \"a" .unclosedString ∧ because "(func $\"a\tb\")" .controlCharacter ∧ because "(func $\"\")" .emptyId

#guard texts_are_refused_for_a_reason

/-- spec 016 FR12, FR16: why a module is not valid. -/
def modules_are_refused_for_a_reason : Bool :=
  let because (text : String) (why : Validation.Invalid) : Bool := call text = .invalid why
  because "(func (result i32) (i64.const 0))" (.operands [.I32] [.I64]) ∧ because "(func (i32.add (i32.const 0)))" (.operands [.I32, .I32] [.I32]) ∧
  because "(func (drop (local.get 3)))" (.unknown "local" 3) ∧ because "(global i32 (i32.clz (i32.const 0)))" .constant ∧
  because "(memory 1) (func (drop (i32.load8_u align=2 (i32.const 0))))" .alignment ∧ because "(memory 70000)" .memorySize ∧ because "(memory 2 1)" .minimum ∧
  because "(func (local (ref any)) (drop (local.get 0)))" (.uninitialized 0) ∧ because "(func $f) (func (drop (ref.func $f)))" (.undeclared 0) ∧
  because "(global i32 (i32.const 0)) (func (global.set 0 (i32.const 1)))" (.immutable "global") ∧ because "(func (export \"a\")) (func (export \"a\"))" (.exported "a".toList) ∧
  because "(func $f (param i32)) (start $f)" .start ∧ because "(type (sub (struct (field i32)))) (type (sub 0 (struct (field i64))))" (.subtype 1) ∧
  because "(tag (result i32))" .tagResults ∧ because "(func (drop (i8x16.extract_lane_u 16 (v128.const i64x2 0 0))))" .lane

#guard modules_are_refused_for_a_reason

/-- spec 016 FR9: two groups with the same definitions are the same types, and the same definitions in another group are others. -/
def recursive_types_are_iso_recursive : Bool :=
  let cast (types : String) := call s!"{types} (func (export \"f\") (result i32) (ref.test (ref $b) (struct.new_default $a)))"
  cast "(type $a (struct (field (ref null $a)))) (type $b (struct (field (ref null $b))))" = i32s [1] ∧
  cast "(rec (type $a (struct (field (ref null $a)))) (type $o (struct))) (rec (type $b (struct (field (ref null $b)))) (type $p (struct)))" = i32s [1] ∧
  cast "(type $a (struct (field (ref null $a)))) (rec (type $b (struct (field (ref null $b)))) (type $p (struct)))" = i32s [0] ∧
  cast "(type $b (sub (struct))) (type $a (sub $b (struct (field i32))))" = i32s [1]

#guard recursive_types_are_iso_recursive

end Wasm.Test.Runs
