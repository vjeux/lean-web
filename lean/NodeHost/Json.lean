import EcmaParse.Json.Grammar
import NodeHost.Gen.Stops

/-!
# simdjson for Node's C++

Node reads `package.json` and its own configuration with simdjson's "On-Demand" interface (`simdjson.h`): a document, and in it values that C++ goes through one after the other. What a JSON text is, and what
parts it has, ECMA-404 says; `EcmaParse.Json.lexer` is the parser of its productions, which `JSON.parse` has too (`EcmaParse.Json.valid_iff`).

A text is read whole when a parser gets it, and is refused when it is none. simdjson looks at a value only when somebody asks for it, and takes a text with a fault in one that nobody looks at (`DIFFERENCES.md`).

What is found stands in a table, in memory that belongs to the parser: a row for each value, in the order of the text, and behind it room for the texts of strings. A `document`, `object`, `array` or `value` is where
the text begins, the place of its row, and the parser. An iterator has the row that it is at in the place of that, and behind it the one where it ends. A `simdjson_result` has an error behind what it is of.
-/

namespace NodeHost.Json

open Ecma
open EcmaParse (Raw Ch)
open Node.Cpp (M Ptr Surroundings load store undefined)
open Node.Cpp.Library (bytesFrom)
open NodeProgram.Gen

/-! ## Texts and their parts -/

/-- The code points of UTF-8 (the Unicode Standard, table 3-7), each with the places of its bytes; nothing when the bytes are none. -/
def points (at_ : Nat) : List UInt8 → Option (List Ch)
  | [] => some []
  | a :: rest =>
    let a := a.toNat
    if a < 0x80 then (points (at_ + 1) rest).map (⟨at_, at_ + 1, a, []⟩ :: ·)
    else if a < 0xC2 then none
    else if a < 0xE0 then match rest with
      | b :: rest => if b.toNat / 64 ≠ 2 then none else (points (at_ + 2) rest).map (⟨at_, at_ + 2, a % 32 * 64 + b.toNat % 64, []⟩ :: ·)
      | _ => none
    else if a < 0xF0 then match rest with
      | b :: c :: rest =>
        let n := a % 16 * 4096 + b.toNat % 64 * 64 + c.toNat % 64
        if b.toNat / 64 ≠ 2 ∨ c.toNat / 64 ≠ 2 ∨ n < 0x800 ∨ (0xD800 ≤ n ∧ n < 0xE000) then none else (points (at_ + 3) rest).map (⟨at_, at_ + 3, n, []⟩ :: ·)
      | _ => none
    else if a < 0xF5 then match rest with
      | b :: c :: d :: rest =>
        let n := a % 8 * 262144 + b.toNat % 64 * 4096 + c.toNat % 64 * 64 + d.toNat % 64
        if b.toNat / 64 ≠ 2 ∨ c.toNat / 64 ≠ 2 ∨ d.toNat / 64 ≠ 2 ∨ n < 0x10000 ∨ 0x10FFFF < n then none else (points (at_ + 4) rest).map (⟨at_, at_ + 4, n, []⟩ :: ·)
      | _ => none
    else none

/-- A value of a text: what it is, as `simdjson::ondemand::json_type` numbers it, from which byte up to which one it stands, where the name stands that it has in an object, with its quotes, and how many values it is with all that are in it. -/
structure Row where
  kind : Nat
  start : Nat
  stop : Nat
  name : Option (Nat × Nat)
  size : Nat
deriving DecidableEq, Repr

/-- What the alternatives of |JSONValue| are. -/
def kindOf (alternative : Nat) : Option Nat :=
  if alternative = n%"JSONValue.1" then some 2
  else if alternative = n%"JSONValue.2" then some 1
  else if alternative = n%"JSONValue.3" then some 3
  else if alternative = n%"JSONValue.4" then some 4
  else if alternative = n%"JSONValue.5" ∨ alternative = n%"JSONValue.6" then some 5
  else if alternative = n%"JSONValue.7" then some 6
  else none

mutual
/-- Where a part of a text begins. -/
def first : Raw → Option Nat
  | .absent => none
  | .leaf start _ _ => some start
  | .node _ _ kids => firstOf kids
def firstOf : List Raw → Option Nat
  | [] => none
  | kid :: kids => (first kid).or (firstOf kids)
end

mutual
/-- And where it ends. -/
def last : Raw → Option Nat
  | .absent => none
  | .leaf _ stop _ => some stop
  | .node _ _ kids => lastOf kids
def lastOf : List Raw → Option Nat
  | [] => none
  | kid :: kids => (lastOf kids).or (last kid)
end

def spanOf (t : Raw) : Option (Nat × Nat) := do return (← first t, ← last t)

mutual
/-- The values of a part of a text, in front of those behind it, with how many there are. `name` is for a value that stands in a |JSONMember|. -/
def rows (name : Option (Nat × Nat)) : Raw → Nat × List Row → Nat × List Row
  | .absent, all | .leaf .., all => all
  | .node alternative _ kids, all =>
    match kindOf alternative with
    | some kind =>
      let (count, inner) := rowsOf none kids all
      (count + 1, ⟨kind, (firstOf kids).getD 0, (lastOf kids).getD 0, name, count + 1 - all.1⟩ :: inner)
    | none => rowsOf (if alternative = n%"JSONMember.1" then kids.head?.bind spanOf else name) kids all
def rowsOf (name : Option (Nat × Nat)) : List Raw → Nat × List Row → Nat × List Row
  | [], all => all
  | kid :: kids, all => rows name kid (rowsOf name kids all)
end

/-- Why a text is refused: `simdjson::UTF8_ERROR`, `EMPTY`, and `TAPE_ERROR`, "a generic error". -/
inductive Fault where
  | encoding | empty | text
deriving DecidableEq, Repr

def Fault.code : Fault → UInt32
  | .encoding => 11 | .empty => 13 | .text => 3

/-- All values of a JSON text in UTF-8, the whole one first. A byte order mark in front of it counts for nothing, as RFC 8259, 8.1 allows. -/
def read (bytes : List UInt8) : Except Fault (List Row) :=
  let (at_, bytes) := match bytes with
    | 0xEF :: 0xBB :: 0xBF :: rest => (3, rest)
    | bytes => (0, bytes)
  match points at_ bytes with
  | none => .error .encoding
  | some text =>
    if text.all fun c => [0x09, 0x0A, 0x0D, 0x20].contains c.cp then .error .empty else
    match EcmaParse.Json.lexer.whole n%"JSONText" 0 text with
    | some (.ok (some tree)) => .ok (rows none tree (0, [])).2
    | _ => .error .text

/-! ## Strings and numbers -/

/-- The bytes of UTF-8 of a code point (table 3-6). -/
def encoded (n : Nat) : List UInt8 :=
  if n < 0x80 then [n.toUInt8]
  else if n < 0x800 then [(0xC0 + n / 64).toUInt8, (0x80 + n % 64).toUInt8]
  else if n < 0x10000 then [(0xE0 + n / 4096).toUInt8, (0x80 + n / 64 % 64).toUInt8, (0x80 + n % 64).toUInt8]
  else [(0xF0 + n / 262144).toUInt8, (0x80 + n / 4096 % 64).toUInt8, (0x80 + n / 64 % 64).toUInt8, (0x80 + n % 64).toUInt8]

def digit (b : UInt8) : Nat := let n := b.toNat; if n < 58 then n - 48 else if n < 71 then n - 55 else n - 87
def unit (a b c d : UInt8) : Nat := ((digit a * 16 + digit b) * 16 + digit c) * 16 + digit d

/-- What a string is between its quotes (ECMA-404, 9), for a text that is one: an escape is the character that it stands for, and two of `\u` that are a surrogate pair are one. Of a surrogate that stands alone there is no UTF-8:
then it is U+FFFD where `replaces` says so, and else nothing comes of the string. -/
def unescaped (replaces : Bool) : List UInt8 → Option (List UInt8)
  | 0x5C :: 0x75 :: a :: b :: c :: d :: rest =>
    let n := unit a b c d
    let alone := if replaces then (unescaped replaces rest).map (encoded 0xFFFD ++ ·) else none
    if n < 0xD800 ∨ 0xE000 ≤ n then (unescaped replaces rest).map (encoded n ++ ·)
    else match rest with
      | 0x5C :: 0x75 :: a :: b :: c :: d :: behind =>
        let m := unit a b c d
        if n < 0xDC00 ∧ 0xDC00 ≤ m ∧ m < 0xE000 then (unescaped replaces behind).map (encoded (0x10000 + (n - 0xD800) * 1024 + (m - 0xDC00)) ++ ·) else alone
      | _ => alone
  | 0x5C :: c :: rest =>
    let c := if c = 0x62 then 0x08 else if c = 0x66 then 0x0C else if c = 0x6E then 0x0A else if c = 0x72 then 0x0D else if c = 0x74 then 0x09 else c
    (unescaped replaces rest).map (c :: ·)
  | b :: rest => (unescaped replaces rest).map (b :: ·)
  | [] => some []

/-- The whole number that a |JSONNumber| is when it has no fraction and no exponent. -/
def whole (text : List UInt8) : Option Int :=
  let (isBelow, digits) := match text with
    | 0x2D :: rest => (true, rest)
    | text => (false, text)
  if digits.isEmpty || !digits.all (fun b => 48 ≤ b && b ≤ 57) then none else
    let n := digits.foldl (fun n b => n * 10 + digit b) 0
    some (if isBelow then -n else n)

/-! ## In memory -/

variable [Surroundings]

/-- `simdjson::error_code`: `SUCCESS`, `STRING_ERROR`, `INCORRECT_TYPE`, `NO_SUCH_FIELD`, `INSUFFICIENT_PADDING`. -/
def success : UInt32 := 0
def badString : UInt32 := 5
def otherType : UInt32 := 17
def noField : UInt32 := 20
def noPadding : UInt32 := 27

/-- How many bytes a row has in the table, each of its numbers 8. -/
def rowSize : Nat := 56

/-- A table in some memory. -/
def putRows (to_ : Ptr) (all : List Row) : M Unit := do
  for (row, i) in all.zipIdx do
    let (from_, upTo) := row.name.getD (0, 0)
    for (n, k) in [row.kind, row.start, row.stop, row.size, from_, upTo].zipIdx do store (to_ +ₚ (rowSize * i + 8 * k)) (UInt64.ofNat n)

/-- A number of the row at a place. -/
def cell (row : Ptr) (k : Nat) : M Nat := return (← load UInt64 (row +ₚ 8 * k)).toNat

/-- A `document`, an `object`, an `array`, a `value`, or the first three words of an iterator. -/
structure Value where
  text : Ptr
  row : Ptr
  parser : Ptr

def Value.get (place : Ptr) : M Value := return ⟨← load Ptr place, ← load Ptr (place +ₚ 8), ← load Ptr (place +ₚ 16)⟩
def Value.put (place : Ptr) (v : Value) : M Unit := do
  store place v.text
  store (place +ₚ 8) v.row
  store (place +ₚ 16) v.parser

/-- The row behind a value and all that is in it. -/
def behind (row : Ptr) : M Ptr := return row +ₚ rowSize * (← cell row 3)

/-- The bytes of a value. -/
def Value.bytes (v : Value) : M (List UInt8) := do
  let start ← cell v.row 1
  bytesFrom (v.text +ₚ start) ((← cell v.row 2) - start)

/-- The bytes of the name of a field between its quotes. -/
def Value.name (v : Value) : M (List UInt8) := do
  let start ← cell v.row 4
  bytesFrom (v.text +ₚ (start + 1)) ((← cell v.row 5) - start - 2)

/-- A result: what it is of is written by `put`, and the error stands at `at_`. Of an error there is nothing else. -/
def result (place : Ptr) (at_ : Nat) (error : UInt32) (put : M Unit) : M Unit := do
  Node.Cpp.zero at_ place
  if error == success then put
  store (place +ₚ at_) error

/-- `simdjson_result::get(T &)`: the error, and when there is none what it is of, which has so many bytes. -/
def take (size at_ : Nat) (this value : Ptr) : M UInt32 := do
  let error ← load UInt32 (this +ₚ at_)
  if error == success then Node.Cpp.copy size value this
  return error

/-! ### A parser

Its `string_buf` has the table and the texts of strings. `_capacity` is how many bytes of it the table has, and `_document_len` how many of those behind that are taken. -/

/-- `parser::iterate`: a text with `room` bytes behind it that can be read. Spaces at its end count for these. -/
def iterate (place parser text : Ptr) (length room : Nat) : M Unit := do
  let bytes ← bytesFrom text length
  let spaces := (bytes.reverse.takeWhile fun b => [0x09, 0x0A, 0x0D, 0x20].contains b.toNat).length
  let error := fun code => result place size_of_simdjson_fallback_ondemand_document code (pure ())
  if room + spaces < 64 then return ← error noPadding
  match read bytes with
  | .error why => error why.code
  | .ok all =>
    let old ← load Ptr (parser +ₚ at_ondemand_parser_string_buf)
    if old != .null then Node.Cpp.free old
    -- No string is longer without its escapes, and each is asked for once.
    let (table, strings) := (rowSize * all.length, length + 64)
    let buffer ← Node.Cpp.alloc (table + strings)
    putRows buffer all
    store (parser +ₚ at_ondemand_parser_string_buf) buffer
    store (parser +ₚ (at_ondemand_parser_string_buf + 8)) (UInt64.ofNat (table + strings))
    store (parser +ₚ at_ondemand_parser__capacity) (UInt64.ofNat table)
    store (parser +ₚ at_ondemand_parser__document_len) (0 : UInt64)
    result place size_of_simdjson_fallback_ondemand_document success (Value.put place ⟨text, buffer, parser⟩)

/-- Puts the text of a string into the room that the parser has for these. -/
def keep (parser : Ptr) (all : List UInt8) : M Ptr := do
  let table := (← load UInt64 (parser +ₚ at_ondemand_parser__capacity)).toNat
  let used := (← load UInt64 (parser +ₚ at_ondemand_parser__document_len)).toNat
  let room := (← load UInt64 (parser +ₚ (at_ondemand_parser_string_buf + 8))).toNat
  if table + used + all.length > room then undefined "a string of simdjson that is asked for more than once"
  let place := (← load Ptr (parser +ₚ at_ondemand_parser_string_buf)) +ₚ (table + used)
  Node.Cpp.writeBytes place (all.map .number)
  store (parser +ₚ at_ondemand_parser__document_len) (UInt64.ofNat (used + all.length))
  return place

/-! ### Values -/

/-- A `document` or a `value` as an object or an array, which `kind` says. -/
def asKind (kind : Nat) (place this : Ptr) : M Unit := do
  let v ← Value.get this
  result place 24 (if (← cell v.row 0) == kind then success else otherType) (v.put place)

/-- The text of a string, or the error. -/
def Value.string (v : Value) (replaces : Bool) : M (Except UInt32 (List UInt8)) := do
  if (← cell v.row 0) != 4 then return .error otherType
  let all ← v.bytes
  return match unescaped replaces ((all.drop 1).dropLast) with
    | some text => .ok text
    | none => .error badString

/-- A view of some bytes, in the room of the parser. -/
def putView (place parser : Ptr) (all : List UInt8) : M Unit := do
  store place (← keep parser all)
  store (place +ₚ 8) (UInt64.ofNat all.length)

/-- `value::get_string()`: a view. -/
def getString (place this : Ptr) (replaces : Bool) : M Unit := do
  let v ← Value.get this
  match ← v.string replaces with
  | .ok text => result place 16 success (putView place v.parser text)
  | .error why => result place 16 why (pure ())

/-- `value::get_string(receiver)`, where `put` gives the receiver the text. -/
def giveString (put : Ptr → Nat → M Unit) (this : Ptr) (replaces : Bool) : M UInt32 := do
  match ← (← Value.get this).string replaces with
  | .error why => return why
  | .ok text =>
    let p ← Node.Cpp.allocWith (text.map Node.Cpp.Byte.number).toArray
    put p text.length
    Node.Cpp.free p
    return success

/-- The receiver is a `std::string`. -/
def toString_ (this receiver : Ptr) (replaces : Bool) : M UInt32 := giveString (fun p n => Node.Cpp.Std.Text.assign 1 receiver ⟨p, n⟩) this replaces
/-- It is a `std::optional<std::string>`, whose flag stands behind the string. -/
def toOptional (this receiver : Ptr) (replaces : Bool) : M UInt32 :=
  giveString (fun p n => do
    if ← load Bool (receiver +ₚ 32) then Node.Cpp.Std.Text.assign 1 receiver ⟨p, n⟩
    else
      Node.Cpp.Std.StringOf.part 1 receiver p (UInt64.ofNat n)
      store (receiver +ₚ 32) true) this replaces

/-- `get_uint64()`, `get_int64()`: a whole number from `least` up to `most`. -/
def getWhole (least most : Int) (place this : Ptr) : M Unit := do
  let v ← Value.get this
  let (kind, bytes) := (← cell v.row 0, ← v.bytes)
  let n? := if kind == 3 then whole bytes else none
  match n? with
  | some n => result place 8 (if least ≤ n ∧ n ≤ most then success else otherType) (store place (UInt64.ofInt n))
  | none => result place 8 otherType (pure ())

/-- `get_bool()` -/
def getBool (place this : Ptr) : M Unit := do
  let v ← Value.get this
  let isOne := (← cell v.row 0) == 5
  let isTrue := (← v.bytes).head? == some 0x74
  result place 4 (if isOne then success else otherType) (store place isTrue)

/-- `type()` -/
def type (place this : Ptr) : M Unit := do
  let kind ← cell (← Value.get this).row 0
  result place 4 success (store place (Int32.ofNat kind))

/-- `raw_json()`: the text of a value. -/
def rawJson (place this : Ptr) : M Unit := do
  let v ← Value.get this
  let start ← cell v.row 1
  let stop ← cell v.row 2
  result place 16 success (do
    store place (v.text +ₚ start)
    store (place +ₚ 8) (UInt64.ofNat (stop - start)))

/-! ### Objects and arrays -/

/-- `begin()`, or `end()`: the first row inside, or the one behind all of them; and where it ends. -/
def iterator (isEnd : Bool) (place this : Ptr) : M Unit := do
  let v ← Value.get this
  let stop ← behind v.row
  result place 32 success (do
    Value.put place { v with row := if isEnd then stop else v.row +ₚ rowSize }
    store (place +ₚ 24) stop)

/-- `operator!=` of two iterators of the same one. -/
def differ (this other : Ptr) : M Bool := return (← Value.get this).row != (← Value.get other).row

/-- `operator++` -/
def next (this : Ptr) : M Ptr := do
  let v ← Value.get this
  if v.row == (← load Ptr (this +ₚ 24)) then undefined "an iterator of simdjson behind its end"
  Value.put this { v with row := ← behind v.row }
  return this

/-- `operator*` of an iterator of an array. -/
def element (place this : Ptr) : M Unit := do
  let v ← Value.get this
  result place 24 (← load UInt32 (this +ₚ 32)) (v.put place)
/-- And of one of an object: a field is its name, by the place behind the first quote, and its value. -/
def field (place this : Ptr) : M Unit := do
  let v ← Value.get this
  let start ← cell v.row 4
  result place 32 (← load UInt32 (this +ₚ 32)) (do
    store place (v.text +ₚ (start + 1))
    v.put (place +ₚ 8))

/-- `field::key()`, `field::value()`, `field::unescaped_key()`, of a result. -/
def key (place this : Ptr) : M Unit := do result place 8 (← load UInt32 (this +ₚ 32)) (Node.Cpp.copy 8 place this)
def valueOf (place this : Ptr) : M Unit := do result place 24 (← load UInt32 (this +ₚ 32)) (Node.Cpp.copy 24 place (this +ₚ 8))
def unescapedKey (place this : Ptr) (replaces : Bool) : M Unit := do
  let error ← load UInt32 (this +ₚ 32)
  if error != success then return ← result place 16 error (pure ())
  let v ← Value.get (this +ₚ 8)
  match unescaped replaces (← v.name) with
  | some text => result place 16 success (putView place v.parser text)
  | none => result place 16 badString (pure ())

/-- The bytes that a `std::string_view` has. -/
def viewed (view : Ptr) : M (List UInt8) := do bytesFrom (← load Ptr view) (← load UInt64 (view +ₚ 8)).toNat

/-- `object::operator[]`, `object::find_field_unordered`: the value of the first field whose name stands so in the text. "The lookup will be done against the *raw* key, and will not unescape keys." -/
def find (place this view : Ptr) : M Unit := do
  let v ← Value.get this
  let (wanted, count) := (← viewed view, ← cell v.row 3)
  let stop ← behind v.row
  let rec go : Nat → Ptr → M (Option Value)
    | 0, _ => return none
    | n + 1, row => do
      if row == stop then return none
      let one : Value := { v with row }
      if (← one.name) == wanted then return some one else go n (← behind row)
  match ← go count (v.row +ₚ rowSize) with
  | some one => result place 24 success (one.put place)
  | none => result place 24 noField (pure ())

/-- `object::reset()`: whether it has a field. -/
def reset (place this : Ptr) : M Unit := do
  let v ← Value.get this
  let hasOne := Nat.blt 1 (← cell v.row 3)
  result place 4 success (store place hasOne)

/-- `raw_json_string == std::string_view`: whether the name that begins at a place is that one, as it stands in the text. Its end is the first quote that no escape has. -/
def isNamed (this view : Ptr) : M Bool := do
  let wanted ← viewed view
  let p ← load Ptr this
  let all ← bytesFrom p (wanted.length + 1)
  let rec closes : List UInt8 → Bool
    | [0x22] => true
    | 0x22 :: _ => false
    | 0x5C :: _ :: rest => closes rest
    | _ :: rest => closes rest
    | [] => false
  return all.take wanted.length == wanted && closes all

/-- `simdjson::pad`: spaces behind a text, until there are 64 with those that it has; and a view of the text, which ends where it ended, with how many bytes there are. -/
def pad (place string : Ptr) : M Unit := do
  let v ← Node.Cpp.Std.Text.view string
  let spaces := ((← bytesFrom v.data v.size).reverse.takeWhile fun b => [0x09, 0x0A, 0x0D, 0x20].contains b.toNat).length
  if spaces < 64 then
    let more ← Node.Cpp.allocWith (List.replicate (64 - spaces) (Node.Cpp.Byte.number 0x20)).toArray
    Node.Cpp.Std.Text.insert 1 string v.size ⟨more, 64 - spaces⟩
    Node.Cpp.free more
  let now ← Node.Cpp.Std.Text.view string
  store place now.data
  store (place +ₚ 8) (UInt64.ofNat v.size)
  store (place +ₚ 16) (UInt64.ofNat now.size)

/-- The same of a result of a `value`: its error goes on. -/
def onValue (at_ : Nat) (place this : Ptr) (f : M Unit) : M Unit := do
  let error ← load UInt32 (this +ₚ 24)
  if error == success then f else result place at_ error (pure ())

def api : OutsideSimdjson :=
  Gen.simdjson {
    simdjson_fallback_implementation_simdjson_result_base_get := take 4 4
    simdjson_fallback_implementation_simdjson_result_base_get_2 := take 8 8
    simdjson_fallback_ondemand_array_array := Node.Cpp.zero 24
    simdjson_fallback_ondemand_array_begin := iterator false
    simdjson_fallback_ondemand_array_end_ := iterator true
    simdjson_fallback_ondemand_document_document := Node.Cpp.zero size_of_simdjson_fallback_ondemand_document
    simdjson_fallback_ondemand_document_get_object := asKind 2
    simdjson_fallback_ondemand_document_rewind := fun _ => return ()
    simdjson_fallback_ondemand_object_begin := iterator false
    simdjson_fallback_ondemand_object_end_ := iterator true
    simdjson_fallback_ondemand_object_find_field_unordered := find
    simdjson_fallback_ondemand_object_object := Node.Cpp.zero 24
    simdjson_fallback_ondemand_object_operatorAt := find
    simdjson_fallback_ondemand_object_raw_json := rawJson
    simdjson_fallback_ondemand_object_reset := reset
    simdjson_fallback_ondemand_operatorIsIs := isNamed
    simdjson_fallback_ondemand_parser_iterate := fun place this text length capacity => iterate place this text length.toNat (capacity - length).toNat
    simdjson_fallback_ondemand_parser_iterate_2 := fun place this string => do
      -- A string without room behind it gets some, which nobody sees.
      let v ← Node.Cpp.Std.Text.view string
      iterate place this v.data v.size 64
    simdjson_fallback_ondemand_parser_iterate_3 := fun place this view => do
      let length := (← load UInt64 (view +ₚ 8)).toNat
      iterate place this (← load Ptr view) length ((← load UInt64 (view +ₚ 16)).toNat - length)
    simdjson_fallback_ondemand_parser_parser := fun this _ => Node.Cpp.zero size_of_simdjson_fallback_ondemand_parser this
    simdjson_fallback_ondemand_raw_json_string_raw := fun this => load Ptr this
    simdjson_fallback_ondemand_raw_json_string_raw_json_string := Node.Cpp.zero 8
    simdjson_fallback_ondemand_value_get_array := asKind 1
    simdjson_fallback_ondemand_value_get_bool := getBool
    simdjson_fallback_ondemand_value_get_int64 := getWhole (-2 ^ 63) (2 ^ 63 - 1)
    simdjson_fallback_ondemand_value_get_object := asKind 2
    simdjson_fallback_ondemand_value_get_string := toString_
    simdjson_fallback_ondemand_value_get_string_2 := toOptional
    simdjson_fallback_ondemand_value_get_string_2_2 := getString
    simdjson_fallback_ondemand_value_get_uint64 := getWhole 0 (2 ^ 64 - 1)
    simdjson_fallback_ondemand_value_iterator_operatorIs := fun this other => do Node.Cpp.copy 24 this other; return this
    simdjson_fallback_ondemand_value_raw_json := rawJson
    simdjson_fallback_ondemand_value_type := type
    simdjson_fallback_ondemand_value_value := Node.Cpp.zero 24
    -- The only such array is the parser's `string_buf`.
    simdjson_internal_allocated_array_end_allocated_array := fun this => do
      let p ← load Ptr this
      if p != .null then Node.Cpp.free p
    simdjson_pad := pad
    simdjson_simdjson_result_get := take size_of_simdjson_fallback_ondemand_document size_of_simdjson_fallback_ondemand_document
    simdjson_simdjson_result_get_2 := take 24 24
    simdjson_simdjson_result_get_3 := take 8 8
    simdjson_simdjson_result_get_4 := take 16 16
    simdjson_simdjson_result_get_4_2 := take 24 24
    simdjson_simdjson_result_get_5 := take 24 24
    simdjson_simdjson_result_get_6 := take 8 8
    simdjson_simdjson_result_get_7 := take 1 4
    simdjson_simdjson_result_get_array := fun place this => onValue 24 place this (asKind 1 place this)
    simdjson_simdjson_result_get_object := fun place this => onValue 24 place this (asKind 2 place this)
    simdjson_simdjson_result_get_string := fun this view replaces => do
      let own ← Node.Cpp.alloc 24
      onValue 16 own this (getString own this replaces)
      let error ← take 16 16 own view
      Node.Cpp.free own
      return error
    simdjson_simdjson_result_get_string_2 := fun place this replaces => onValue 16 place this (getString place this replaces)
    simdjson_simdjson_result_get_uint64 := fun place this => onValue 8 place this (getWhole 0 (2 ^ 64 - 1) place this)
    simdjson_simdjson_result_key := key
    simdjson_simdjson_result_operatorNotIs := differ
    simdjson_simdjson_result_operatorNotIs_2 := differ
    simdjson_simdjson_result_operatorPlusPlus := next
    simdjson_simdjson_result_operatorPlusPlus_2 := next
    simdjson_simdjson_result_operatorStar := field
    simdjson_simdjson_result_operatorStar_2 := element
    simdjson_simdjson_result_unescaped_key := unescapedKey
    simdjson_simdjson_result_value := valueOf }

end NodeHost.Json
