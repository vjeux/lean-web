import Wasm.Names.Hints
import Wasm.Test.Names

/-!
# Custom sections and branch hints of a module

Where the sections go that annotations stand for, and what the hints in the bytes of a module say of its branches (spec 016 FR17).
-/

namespace Wasm.Test.Sections

open Wasm.Test.Names (nm letters)
open Wasm.Metadata (likelihoods)

/-! ## The order of sections -/

/-- A piece of a module in words: a known section, a custom one with its name, or the names. -/
inductive Shown where
  | known (s : Sec)
  | custom (name : String)
  | names (n : Extended.NameSection)
deriving DecidableEq

/-- The sections of the module that a text has, and those of its annotations that stand beside one which is not there. -/
def order (text : String) : Option (List Shown × List String) := match Annotations.ofText text.toList with
  | .ok (m, .ok a) => some ((a.order m).map fun | .known s => .known s | .custom c => .custom (String.ofList c.name) | .names n => .names n, (a.beside m).map fun c => String.ofList c.name)
  | _ => none

/-- spec 016 FR17: the document's own example, read from its text: sections for one position stand in the order of the text, and those without a placement behind all others. -/
def sections_stand_where_annotations_place_them : Bool :=
  order "(module (@custom \"A\" \"aaa\") (type $t (func)) (@custom \"B\" (after func) \"bbb\") (@custom \"C\" (before func) \"ccc\") (@custom \"D\" (after last) \"ddd\") (table 10 funcref) (func (type $t))
    (@custom \"E\" (after import) \"eee\") (@custom \"F\" (before type) \"fff\") (@custom \"G\" (after data) \"ggg\") (@custom \"H\" (after code) \"hhh\") (@custom \"I\" (after func) \"iii\") (@custom \"J\" (before func) \"jjj\")
    (@custom \"K\" (before first) \"kkk\"))" =
    some ([.custom "K", .custom "F", .known .type, .custom "E", .custom "C", .custom "J", .known .func, .custom "B", .custom "I", .known .table, .known .code, .custom "H", .custom "G", .custom "A", .custom "D"], ["E", "G"]) ∧
  -- Names go behind the data section, in front of what is placed last, and no section is empty.
  order "(module (@name \"M\") (@custom \"a\" (after data) \"\") (@custom \"b\" \"\") (memory 1) (data \"d\"))" =
    some ([.known .memory, .known .data, .custom "a", .names { module := some (nm "M") }, .custom "b"], []) ∧
  -- Only a function that names a data segment needs their number in front.
  order "(memory 1) (data \"d\") (func (data.drop 0))" = some ([.known .type, .known .func, .known .memory, .known .datacount, .known .code, .known .data], []) ∧
  order "(type (func)) (import \"a\" \"b\" (func)) (tag) (global i32 (i32.const 0)) (export \"x\" (func 0)) (start 0) (elem func 0) (table 1 funcref)" =
    some ([.known .type, .known .import_, .known .table, .known .tag, .known .global_, .known .export_, .known .start, .known .elem], [])

#guard sections_stand_where_annotations_place_them

/-- spec 016 FR17: an annotation in another one is white space, so `(@before first)` is no placement, and a section without one goes last. -/
def annotations_in_annotations_are_white_space : Bool :=
  order "(module (@custom \"a\" (@before first) \"x\") (type (func)))" = some ([.known .type, .custom "a"], []) ∧
  order "(module (@custom \"a\" (before first) \"x\") (type (func)))" = some ([.custom "a", .known .type], []) ∧
  order "(module (@name (@b $) \"M\"))" = some ([.names { module := some (nm "M") }], [])

#guard annotations_in_annotations_are_white_space

/-! ## Branch hints in bytes -/

/-- A module with one function of type `(func (param i32))` and this declaration, and in front of its code a section of hints with these contents. -/
def withHints (hints declaration : List Byte) : ByteArray :=
  let sized (bs : List Byte) : List Byte := UInt8.ofNat bs.length :: bs
  ⟨([0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++ [0x01, 0x05, 0x01, 0x60, 0x01, 0x7F, 0x00] ++ [0x03, 0x02, 0x01, 0x00] ++
    0x00 :: sized (sized (letters "metadata.code.branch_hint") ++ hints) ++ 0x0A :: sized (0x01 :: sized declaration)).toArray⟩

/-- What came of them. -/
inductive Came where
  | each (bs : List (Nat × Nat × Option BranchHint))
  | malformed (why : Malformed)
  | noBranch (x offset : Nat)
  | noModule
deriving DecidableEq

def said (bytes : ByteArray) : Came := match Binary.decode bytes with
  | .error _ => .noModule
  | .ok m => match likelihoods m bytes with
    | .ok bs => .each (bs.map fun ((x, offset), h) => (x.toNat, offset.toNat, h))
    | .error (.malformed why _) => .malformed why
    | .error (.noBranch x offset) => .noBranch x.toNat offset.toNat

/-- A group of locals, and blocks in one another with a branch in each: `if` in `loop` in `block`, both parts of an `if`, and a `br_if` at the end. -/
def nested : List Byte := [0x01, 0x01, 0x7E] ++ [0x02, 0x40, 0x03, 0x40, 0x20, 0x00, 0x04, 0x40, 0x20, 0x00, 0x0D, 0x00, 0x05, 0x20, 0x00, 0x0D, 0x01, 0x0B, 0x0B, 0x0B] ++ [0x20, 0x00, 0x0D, 0x00] ++ [0x0B]

/-- spec 016 FR17: a hint is found at the offset of its instruction, from the locals on, and a branch without one has none. -/
def hints_are_found_in_blocks : Bool :=
  said (withHints [0x01, 0x00, 0x03, 0x09, 0x01, 0x01, 0x12, 0x01, 0x00, 0x19, 0x01, 0x01] nested) =
    .each [(0, 9, some .likely), (0, 13, none), (0, 18, some .unlikely), (0, 25, some .likely)] ∧
  said (withHints [0x00] nested) = .each [(0, 9, none), (0, 13, none), (0, 18, none), (0, 25, none)]

#guard hints_are_found_in_blocks

/-- spec 016 FR12, FR17: what is no section of hints, and a hint for what is no branch. The module is there nevertheless. -/
def hints_are_refused_for_a_reason : Bool :=
  let one (offset : Byte) (payload : List Byte) : List Byte := [0x01, 0x00, 0x01, offset, UInt8.ofNat payload.length] ++ payload
  said (withHints (one 0x09 [0x02]) nested) = .malformed .hintPayload ∧ said (withHints (one 0x09 []) nested) = .malformed .sectionEnd ∧ said (withHints (one 0x09 [0x01, 0x01]) nested) = .malformed .sectionSize ∧
  said (withHints [0x01, 0x00, 0x02, 0x12, 0x01, 0x01, 0x09, 0x01, 0x01] nested) = .malformed .hintOrder ∧ said (withHints [0x01, 0x00, 0x02, 0x09, 0x01, 0x01, 0x09, 0x01, 0x01] nested) = .malformed .hintOrder ∧
  said (withHints [0x02, 0x00, 0x00, 0x00, 0x00] nested) = .malformed .hintOrder ∧ said (withHints [0x01] nested) = .malformed .unexpectedEnd ∧
  -- Another instruction, a place inside of one, and a function that is not there.
  said (withHints (one 0x03 [0x01]) nested) = .noBranch 0 3 ∧ said (withHints (one 0x0A [0x01]) nested) = .noBranch 0 10 ∧ said (withHints [0x01, 0x01, 0x01, 0x09, 0x01, 0x01] nested) = .noBranch 1 9

#guard hints_are_refused_for_a_reason

end Wasm.Test.Sections
