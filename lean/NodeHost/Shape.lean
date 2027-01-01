import NodeHost.Call
import Node.Cpp.Std.Shared
import NodeProgram.Gen.Numbers

/-!
# What C++ gives V8 and gets from it

Each type that a function of V8's API has in its declaration, as a value of the algorithm behind it. A program writes the piece between the two for each function, from the declaration
(`crates/node-host`), and these are its words.
-/

namespace NodeHost

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Byte Stop State Answer Whole Double load store alloc toInt ofInt digits writeBytes readBytes missing undefined broken limit)
open NodeProgram.Gen

/-- The isolate: each thread that runs JavaScript has one, and no algorithm asks which. -/
def isolate : Val := .enum n%"isolate"

def nullptr : Val := .enum n%"nullptr"
def empty : Val := .enum n%"empty"
def unused : Val := .enum n%"unused"

/-- Whether a value is this word. -/
def isWord (v : Val) (word : Name) : Bool := match v with | .enum e => Nat.beq e word | _ => false

/-! ## What is given -/

/-- An object of V8 that C++ points to: its slot has the number of a value, like that of a `v8::Local`. -/
def atObject (p : Ptr) : M Val := if p == .null then return nullptr else inSlot p

/-- `std::shared_ptr<T>`, `std::unique_ptr<T>` with an object of V8: the pointer is the first word of it. -/
def atOwner (place : Ptr) : M Val := do atObject (← load Ptr place)

/-- A function that C++ gives V8 to call: an algorithm that calls it. -/
def callback (kind : AlgId) (p : Ptr) : Val := if p == .null then nullptr else .closure kind [ofPtr p]

/-- A new Record of V8 for an object of C++ that begins: what `this` is from here on. -/
def begins (kind : Name) (this : Ptr) : M Val := do
  let w ← inner
  let (r, σ) := Js.alloc w.store kind []
  modify fun w => { w with store := σ }
  store this (← handleOf (.record r))
  return .record r

/-! ### Structures that C++ fills itself. The places of their fields are V8's headers', as the program has them (`NodeProgram.Gen.Numbers`). -/

/-- A Record with these fields. -/
def newRecord (kind : Name) (fields : List (Name × Val)) : M Val := do
  let w ← inner
  let (r, σ) := Js.alloc w.store kind fields
  modify fun w => { w with store := σ }
  return .record r

/-- The value of a `v8::Local` in a structure. -/
def localIn (p : Ptr) (k : Nat) : M Val := atLocal (p +ₚ k)

/-- Where a text is from, by the places of the name, the line, the column, the flags, the number of the script when there is one, the address of its source map, and what the host keeps (`v8::ScriptOrigin`,
and the same fields in `v8::ScriptCompiler::Source`). The flag 8 is that of a module. -/
def originFrom (p : Ptr) (name line column flags : Nat) (id : Option Nat) (map options : Nat) : M Val := do
  let flags ← load Int32 (p +ₚ flags)
  let id ← match id with | some id => load Int32 (p +ₚ id) | none => pure (-1)
  newRecord n%"v8::ScriptOrigin Record" [(n%"Name", ← localIn p name), (n%"Line", .math (.int (← load Int32 (p +ₚ line)).toInt)),
    (n%"Column", .math (.int (← load Int32 (p +ₚ column)).toInt)), (n%"Id", .math (.int id.toInt)), (n%"SourceMap", ← localIn p map),
    (n%"IsModule", .bool (flags.toInt.toNat.testBit 3)), (n%"Options", ← localIn p options)]

/-- `v8::ScriptOrigin` by a pointer. -/
def originAt (p : Ptr) : M Val :=
  if p == .null then return nullptr
  else originFrom p at_v8_ScriptOrigin_resource_name at_v8_ScriptOrigin_resource_line_offset at_v8_ScriptOrigin_resource_column_offset at_v8_ScriptOrigin_options (some at_v8_ScriptOrigin_script_id)
    at_v8_ScriptOrigin_source_map_url at_v8_ScriptOrigin_host_defined_options

/-- `v8::ScriptCompiler::Source`: the text, where it is from, and what was kept of it before. -/
def sourceAt (p : Ptr) : M Val := do
  let origin ← originFrom p at_ScriptCompiler_Source_resource_name at_ScriptCompiler_Source_resource_line_offset at_ScriptCompiler_Source_resource_column_offset at_ScriptCompiler_Source_resource_options
    none at_ScriptCompiler_Source_source_map_url at_ScriptCompiler_Source_host_defined_options
  newRecord n%"v8::ScriptCompiler::Source Record" [(n%"Text", ← localIn p at_ScriptCompiler_Source_source_string), (n%"Origin", origin),
    (n%"Cached", ofPtr (← load Ptr (p +ₚ at_ScriptCompiler_Source_cached_data)))]

/-- `v8::NamedPropertyHandlerConfiguration`, `v8::IndexedPropertyHandlerConfiguration`: seven functions, a value and flags, in both at the same places. -/
def handlersAt (p : Ptr) : M Val := do
  let f (kind : AlgId) (k : Nat) : M Val := return callback kind (← load Ptr (p +ₚ k))
  let data ← localIn p at_v8_NamedPropertyHandlerConfiguration_data
  newRecord n%"v8::PropertyHandlerConfiguration Record" [(n%"Getter", ← f n%"cpp::getter" at_v8_NamedPropertyHandlerConfiguration_getter),
    (n%"Setter", ← f n%"cpp::setter" at_v8_NamedPropertyHandlerConfiguration_setter), (n%"Query", ← f n%"cpp::getter" at_v8_NamedPropertyHandlerConfiguration_query),
    (n%"Deleter", ← f n%"cpp::getter" at_v8_NamedPropertyHandlerConfiguration_deleter), (n%"Enumerator", ← f n%"cpp::enumerator" at_v8_NamedPropertyHandlerConfiguration_enumerator),
    (n%"Definer", ← f n%"cpp::definer" at_v8_NamedPropertyHandlerConfiguration_definer), (n%"Descriptor", ← f n%"cpp::getter" at_v8_NamedPropertyHandlerConfiguration_descriptor),
    (n%"Data", if isWord data n%"empty" then .undefined else data), (n%"Flags", .math (.int (← load UInt32 (p +ₚ at_v8_NamedPropertyHandlerConfiguration_flags)).toNat))]

example : [at_v8_IndexedPropertyHandlerConfiguration_getter, at_v8_IndexedPropertyHandlerConfiguration_setter, at_v8_IndexedPropertyHandlerConfiguration_query, at_v8_IndexedPropertyHandlerConfiguration_deleter,
      at_v8_IndexedPropertyHandlerConfiguration_enumerator, at_v8_IndexedPropertyHandlerConfiguration_definer, at_v8_IndexedPropertyHandlerConfiguration_descriptor,
      at_v8_IndexedPropertyHandlerConfiguration_data, at_v8_IndexedPropertyHandlerConfiguration_flags] =
    [at_v8_NamedPropertyHandlerConfiguration_getter, at_v8_NamedPropertyHandlerConfiguration_setter, at_v8_NamedPropertyHandlerConfiguration_query, at_v8_NamedPropertyHandlerConfiguration_deleter,
      at_v8_NamedPropertyHandlerConfiguration_enumerator, at_v8_NamedPropertyHandlerConfiguration_definer, at_v8_NamedPropertyHandlerConfiguration_descriptor,
      at_v8_NamedPropertyHandlerConfiguration_data, at_v8_NamedPropertyHandlerConfiguration_flags] := rfl

/-! ## What comes back -/

/-- A value that the algorithm should have given, and hasn't. -/
def notSo {α : Type} (v : Val) (what : String) : M α :=
  broken s!"{what} from {match v with | .enum e => s!"~{Name.toString e}~" | .record _ => "a Record" | .list _ => "a List" | .math _ => "a number" | .str _ => "a String" | .obj _ => "an Object" | .undefined => "undefined" | .completion .. => "a completion" | _ => "another value"}"

def whole {α : Type} [Whole α] (v : Val) : M α := match v with
  | .math (.int n) => return ofInt n
  | .num x => match Js.numMath x with
    | some (.int n) => return ofInt n
    | _ => notSo v "a whole number"
  | .bool b => return ofInt (if b then 1 else 0)
  | v => notSo v "a whole number"

def truth (v : Val) : M Bool := match v with
  | .bool b => return b
  | v => notSo v "a truth value"

def real (v : Val) : M Double := match v with
  | .num x => return x
  | .math m => return Js.numOf m
  | v => notSo v "a number"

/-- A pointer to an object of V8. -/
def toObject (v : Val) : M Ptr := if isWord v n%"nullptr" || isWord v n%"empty" then return .null else slotOf v

/-- A text that V8 has: its characters, with a zero behind them. -/
def toText (v : Val) : M Ptr := match v with
  | .str s => Node.Cpp.allocWith ((Js.strUnits s).map (fun (u : Nat) => Byte.number u.toUInt8) ++ [Byte.number 0]).toArray
  | v => if isWord v n%"nullptr" then return .null else notSo v "a text"

/-- `v8::Maybe<T>`: whether there is a value, and behind that the value, at the place that its size asks for. -/
def putMaybe {α : Type} [Node.Cpp.Scalar α] (place : Ptr) (read : Val → M α) (v : Val) : M Unit := do
  let size := Node.Cpp.Scalar.size α
  if isWord v n%"empty" then
    store place false
    store (place +ₚ size) (default : α)
  else
    store place true
    store (place +ₚ size) (← read v)

/-- `v8::Maybe<void>` -/
def putMaybeNothing (place : Ptr) (v : Val) : M Unit := store place (!isWord v n%"empty")

/-- `std::unique_ptr<T>` with an object of V8. -/
def putOwner (place : Ptr) (v : Val) : M Unit := do store place (← toObject v)

/-- `std::pair<uint8_t *, size_t>`: bytes and how many they are. -/
def putPair (place : Ptr) (v : Val) : M Unit := do
  let .record r := v | notSo v "a pair"
  let σ := (← inner).store
  store place (← toPtr (Js.field σ r n%"first"))
  store (place +ₚ 8) (← (whole (Js.field σ r n%"second") : M UInt64))

/-- `std::shared_ptr<T>` with an object of V8: nobody ends it, for a value of the machine goes by itself. -/
def putShared (place : Ptr) (v : Val) : M Unit := do
  store place (← toObject v)
  store (place +ₚ 8) Ptr.null

end NodeHost
