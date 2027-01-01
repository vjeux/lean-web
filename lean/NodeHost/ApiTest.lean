import EcmaEngine.Everywhere
import NodeHost.Gen.Pieces
import NodeHost.Program

/-!
# V8's API, as the pinned Node has it

`crates/node-host/tests/api.cc` calls V8 in an addon, and here are the same calls: each line is what the addon prints (`the_release_gives_these_lines` of that crate runs it).
-/

namespace NodeHost.ApiTest

open Ecma Ecma.Machine
open Node.Cpp

/-- A process that has done nothing yet. -/
def nothing (P : Machine.Program) : State :=
  let (agent, σ) := createAgent P Js 0 none Js.empty
  ⟨#[], { inner := { store := σ, agent, contexts := [], handles := #[.enum n%"empty"], blocks := [], weak := [], kernel := {} } }⟩

section
variable [Runner]

/-- V8, as C++ calls it. -/
abbrev v8 : NodeProgram.Gen.OutsideV8 := NodeHost.Gen.v8Api

/-- The isolate: V8 alone looks at it. -/
def theIsolate : Ptr := .address isolatePage

/-- An object of C++ that a function gives: where it's put. -/
def made (size : Nat) (f : Ptr → M Unit) : M Ptr := do
  let place ← alloc size
  f place
  return place

/-- A `v8::Local` of what a function gives, and the object that it has: what `->` of C++ goes to. -/
def handle (f : Ptr → M Unit) : M Ptr := made 8 f
def object (handle : Ptr) : M Ptr := load Ptr handle

/-- `v8::Local<T>()` -/
def none_ : M Ptr := handle fun place => store place Ptr.null

/-- `FromJust()` -/
def just (f : Ptr → M Unit) : M Bool := do load Bool ((← made 2 f) +ₚ 1)

/-- `true` as `%d` of C prints it. -/
def digit (b : Bool) : String := if b then "1" else "0"

def string (text : String) : M Ptr := do
  let bytes ← allocWith (text.toUTF8.toList.map Byte.number ++ [Byte.number 0]).toArray
  handle fun r => v8.v8_String_NewFromUtf8 r theIsolate bytes 0 (-1)

def number (n : Int32) : M Ptr := handle fun r => v8.v8_Integer_New r theIsolate n

/-- The lines of the addon, in the context `c`. -/
def lines (c : Ptr) : M (List String) := do
  let text (value : Ptr) : M String := do
    if (← object value) == .null then return "empty"
    let string ← handle fun r => do v8.v8_Value_ToString r (← object value) c
    if (← object string) == .null then return "throws"
    let length ← v8.v8_String_Utf8LengthV2 (← object string) theIsolate
    let bytes ← alloc length.toNat
    let _ ← v8.v8_String_WriteUtf8V2 (← object string) theIsolate bytes length 0 .null
    return (String.fromUTF8? ⟨(← Library.bytesFrom bytes length.toNat).toArray⟩).getD "no UTF-8"
  let get (o key : Ptr) : M Ptr := handle fun r => do v8.v8_Object_Get r (← object o) c key

  let integer := s!"integer {← v8.v8_Integer_Value (← object (← number (-7)))}"
  let half ← handle fun r => v8.v8_Number_New r theIsolate (.ofFraction 3 2)
  let half := s!"number {((← v8.v8_Number_Value (← object half)).mul (.ofWhole (2 : Int32))).whole?.getD 0}"
  let word ← string "héllo€"
  let words := s!"string {← v8.v8_String_Length (← object word)} {← v8.v8_String_Utf8LengthV2 (← object word) theIsolate} \
    {digit (← v8.v8_String_ContainsOnlyOneByte (← object word))} {← text word}"

  let o ← handle fun r => v8.v8_Object_New_2 r theIsolate
  let (a, b) := (← string "a", ← string "b")
  let has (key : Ptr) : M String := return digit (← just fun r => do v8.v8_Object_Has r (← object o) c key)
  let set := s!"set {digit (← just fun r => do v8.v8_Object_Set r (← object o) c a (← number 3))}"
  let got := s!"get {← text (← get o a)} {← text (← get o b)}"
  let had := s!"has {← has a} {← has b}"
  let deleted := digit (← just fun r => do v8.v8_Object_Delete r (← object o) c a)
  let deleted := s!"delete {deleted} {← has a}"

  let (one, null) := (← number 1, ← handle fun r => v8.v8_Null r theIsolate)
  let items ← alloc 24
  for (item, i) in [one, a, null].zipIdx do store (items +ₚ 8 * i) (← object item)
  let array ← handle fun r => v8.v8_Array_New_2 r theIsolate items 3
  let arrays := s!"array {← v8.v8_Array_Length (← object array)} {← text array}"
  let map ← handle fun r => v8.v8_Map_New r theIsolate
  let _ ← handle fun r => do v8.v8_Map_Set r (← object map) c a one
  let inMap (key : Ptr) : M String := do text (← handle fun r => do v8.v8_Map_Get r (← object map) c key)
  let maps := s!"map {← inMap a} {← inMap one}"

  let secret ← handle fun r => v8.v8_Private_ForApi r theIsolate a
  let _ ← just fun r => do v8.v8_Object_SetPrivate r (← object o) c secret one
  let names ← handle fun r => do v8.v8_Object_GetOwnPropertyNames r (← object o) c
  let secrets := digit (← just fun r => do v8.v8_Object_HasPrivate r (← object o) c secret)
  let secrets := s!"private {secrets} {← has a} {← v8.v8_Array_Length (← object names)}"

  let error ← handle fun r => do v8.v8_Exception_TypeError r (← string "broken") (← none_)
  let errors := s!"error {← text error} {digit (← v8.v8_Value_IsNativeError (← object error))} {digit (← v8.v8_Value_IsNativeError (← object array))}"

  let buffer ← handle fun r => v8.v8_ArrayBuffer_New r theIsolate 8 0
  let view ← handle fun r => v8.v8_Uint8Array_New r buffer 2 5
  store ((← v8.v8_ArrayBuffer_Data (← object buffer)) +ₚ 3) (200 : UInt8)
  let bytes := s!"bytes {← v8.v8_ArrayBufferView_ByteOffset (← object view)} {← v8.v8_ArrayBufferView_ByteLength (← object view)} {← text view}"

  let isSame (x y : Ptr) : M String := return digit (← v8.v8_Value_StrictEquals (← object x) y)
  let isNothing := digit (← just fun r => do v8.v8_Value_Equals r (← object null) c (← handle fun r => v8.v8_Undefined r theIsolate))
  let equal := s!"equal {← isSame (← string "a") a} {isNothing} {← isSame (← number 1) (← string "1")}"
  let json := s!"json {← text (← handle fun r => do v8.v8_JSON_Stringify r c array (← none_))}"
  let symbol ← handle fun r => v8.v8_Symbol_For r theIsolate a
  let about ← text (← handle fun r => do v8.v8_Symbol_Description r (← object symbol) theIsolate)
  let symbols := s!"symbol {about} {← isSame symbol (← handle fun r => do v8.v8_Symbol_For r theIsolate (← string "a"))}"
  let large ← handle fun r => v8.v8_BigInt_NewFromUnsigned r theIsolate (2 ^ 63)
  let isWhole ← alloc 1
  let large ← v8.v8_BigInt_Int64Value (← object large) isWhole
  let large := s!"bigint {large} {digit (← load Bool isWhole)}"

  let resolver ← handle fun r => v8.v8_Promise_Resolver_New r c
  let promise ← handle fun r => do v8.v8_Promise_Resolver_GetPromise r (← object resolver)
  let before ← v8.v8_Promise_State (← object promise)
  let _ ← just fun r => do v8.v8_Promise_Resolver_Resolve r (← object resolver) c a
  let result ← text (← handle fun r => do v8.v8_Promise_Result r (← object promise))
  let promises := s!"promise {before} {← v8.v8_Promise_State (← object promise)} {result}"

  let tries ← made 64 fun place => v8.v8_TryCatch_TryCatch place theIsolate
  let early := digit (← v8.v8_TryCatch_HasCaught tries)
  let isEmpty := digit ((← object (← handle fun r => do v8.v8_Value_ToObject r (← object null) c)) == .null)
  let caught ← handle fun r => v8.v8_TryCatch_Exception r tries
  let kind ← text (← handle fun r => do v8.v8_Value_TypeOf r (← object caught) theIsolate)
  let caught := s!"caught {early} {isEmpty} {digit (← v8.v8_TryCatch_HasCaught tries)} {kind}"
  v8.v8_TryCatch_end_TryCatch tries

  let madeFrom ← handle fun r => do v8.v8_FunctionTemplate_New r theIsolate .null (← none_) (← none_) 0 1 0 .null 0 0 0
  v8.v8_FunctionTemplate_SetClassName (← object madeFrom) (← string "Thing")
  v8.v8_ObjectTemplate_SetInternalFieldCount (← object (← handle fun r => do v8.v8_FunctionTemplate_InstanceTemplate r (← object madeFrom))) 2
  v8.v8_Template_Set (← object (← handle fun r => do v8.v8_FunctionTemplate_PrototypeTemplate r (← object madeFrom))) a (← number 5) 0
  let thing ← handle fun r => do v8.v8_FunctionTemplate_GetFunction r (← object madeFrom) c
  let one ← handle fun r => do v8.v8_Function_NewInstance r (← object thing) c 0 .null
  let typeOf (x : Ptr) : M String := do text (← handle fun r => do v8.v8_Value_TypeOf r (← object x) theIsolate)
  let isConstructor (x : Ptr) : M String := return digit (← v8.v8_Object_IsConstructor (← object x))
  let classes := s!"class {← text (← get thing (← string "name"))} {← isConstructor thing} {← isConstructor o}"
  let whose ← text (← handle fun r => do v8.v8_Object_GetConstructorName r (← object one))
  let instances := s!"instance {whose} {← v8.v8_Object_InternalFieldCount (← object one)} {← text (← get one a)}"
  let types := s!"type {← typeOf thing} {← typeOf one}"
  return [integer, half, words, set, got, had, deleted, arrays, maps, secrets, errors, bytes, equal, json, symbols, large, promises, caught, classes, instances, types]

/-- An isolate with a context that the thread is in, as an addon finds it. -/
def inContext {α : Type} (f : Ptr → M α) : M α := do
  v8.v8_Isolate_Initialize theIsolate .null
  let c ← handle fun r => do v8.v8_Context_New r theIsolate .null (← none_) (← none_) .null .null .null .null
  v8.v8_Context_Enter (← object c)
  f c

/-- A function of JavaScript that is C++'s, called: what it's given back. -/
def called (c : Ptr) : M Int64 := do
  let f ← handle fun r => do v8.v8_Function_New r c (.code 7) (← none_) 0 1 0
  let result ← handle fun r => do v8.v8_Function_Call r (← object f) c (← handle fun r => v8.v8_Undefined r theIsolate) 0 .null
  v8.v8_Integer_Value (← object result)

end

/-- What the addon prints. -/
def wanted : List String := [
  "integer -7",
  "number 3",
  "string 6 9 0 héllo€",
  "set 1",
  "get 3 undefined",
  "has 1 0",
  "delete 1 0",
  "array 3 1,a,",
  "map 1 undefined",
  "private 1 0 0",
  "error TypeError: broken 1 0",
  "bytes 2 5 0,200,0,0,0",
  "equal 1 1 0",
  "json [1,\"a\",null]",
  "symbol a 1",
  "bigint -9223372036854775808 0",
  "promise 0 1 a",
  "caught 0 1 1 object",
  "class Thing 1 0",
  "instance Thing 2 5",
  "type function object"]

/-- V8 where every algorithm is tried at once. -/
@[instance_reducible] def whereAllIsTried (P : Machine.Program) : Runner := ⟨P, small, fun _ => false⟩

/-- spec 021 FR26: V8's functions give C++ what they give in the release. -/
def givesTheLines (P : Machine.Program) : Bool :=
  letI := whereAllIsTried P
  match (inContext lines).run (nothing P) with
  | .ok found _ => found == wanted
  | .error .. => false

/-- spec 021 FR26: what comes to C++ itself isn't done at once. It is asked, and with the answer the same calls go on; what was done before the question is done again, and what the attempt did is not there. -/
def asksAndGoesOn (P : Machine.Program) : Bool :=
  letI := whereAllIsTried P
  match (inContext called).run (nothing P) with
  | .error .asks σ =>
    let reply : Reply := ⟨σ.world.calls, .num (Js.numOf (.int 42)), σ.store, σ.world.inner⟩
    let again := { nothing P with world := { (nothing P).world with replies := [reply] } }
    let gives42 : Bool := match (inContext called).run again with
      | .ok n _ => n == 42
      | .error .. => false
    let isTheCall : Call → Bool := fun question =>
      Nat.beq question.alg n%"v8::Function::Call(v8::Local<v8::Context>, v8::Local<v8::Value>, int32_t, v8::Local<v8::Value>[])"
    σ.world.question.any isTheCall && gives42
  | _ => false

#guard match program? with
  | .ok P => givesTheLines P && asksAndGoesOn P
  | .error _ => false

/-- The algorithms that a step calls or hands on. -/
def calls : EcmaEngine.Everywhere.Look Name := { expr := fun | .call f _ => [f] | .lit (.algorithm f) => [f] | _ => [] }

/-- Those that it calls, each with how many arguments it gives. -/
def given : EcmaEngine.Everywhere.Look (Name × Nat) := { expr := fun | .call f all => [(f, all.length)] | _ => [] }

/-- The calls of V8's algorithms that nobody answers, and those with fewer or more arguments than the algorithm takes. Such a one would only stop the program that comes to it. -/
def ofNobody (all : Notation.Program) : List Name :=
  let own : List Notation.Alg := NodeHost.Gen.v8.algs.toList.map fun (one : Name × Notation.Alg) => one.2
  let isThere (f : Name) : Bool := (all.algs.find? f).isSome
  let takes : Name × Nat → Bool := fun (f, given) => match all.algs.find? f with
    | some a => (a.params.countP fun p => p.mode matches .required) ≤ given && (given ≤ a.params.length || a.params.any fun p => p.mode matches .rest)
    | none => false
  (own.flatMap fun a => (EcmaEngine.Everywhere.found calls a).filter fun f => !isThere f) ++
    (own.flatMap fun a => ((EcmaEngine.Everywhere.found given a).filter fun call => !takes call).map fun call => call.1)

/-- The hooks of ECMA-262 that V8 fills with other parameters than the text has. -/
def otherHooks (text : Notation.Program) : List Name :=
  NodeHost.Gen.v8.fills.filterMap fun (own : Notation.Alg) => match text.algs.find? own.id with
    | some of => if of.params.length == own.params.length then none else some own.id
    | none => some own.id

-- spec 021 FR26: each algorithm that one of V8's calls is there, here or in a standard, and takes what it is given; and V8's hooks are those of the text.
#guard match linked with
  | .ok all => ofNobody all == [] && otherHooks Ecma.Gen.Es2026.AnnexB.Next.Later.program == []
  | .error _ => false

end NodeHost.ApiTest
