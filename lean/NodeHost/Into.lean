import NodeHost.Gen.Pieces
import NodeProgram.Gen.All
import NodeHost.Environment

/-!
# JavaScript calls C++

V8 gives a function of C++ a frame: words one behind the other, of which the headers of V8 read some as handles (`v8-function-callback.h`). Here each kind of call gets its frame from the values that the
notation hands on, calls the function by its pointer, and gives back what it gave.
-/

namespace NodeHost

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Byte Stop State Answer load store alloc missing undefined broken limit)
open NodeProgram.Gen (Outside Through)

/-- The isolate that the thread is in, for a call that is given one. -/
def currentIsolate : M Ptr := do match (← inner).isolates with
  | p :: _ => return p
  | [] => undefined "a call from JavaScript in a thread without an isolate"

/-- The `v8::Local` of a value, as an object of its own. -/
def localWith (v : Val) : M Ptr := do
  let place ← alloc 8
  putLocal place v
  return place

/-- The frame of a call of a function (`v8::FunctionCallbackInfo`): its words from the index -1 on. -/
def functionFrame (info : Ref) : M Ptr := do
  let σ := (← inner).store
  let field (name : Name) : Val := Js.field σ info name
  let args := match field n%"Arguments" with
    | .list r => Js.elems σ r
    | _ => []
  let realm := match (← inner).contexts with
    | c :: _ => Js.field σ c n%"Realm"
    | [] => .absent
  let newTarget := field n%"NewTarget"
  let isConstruct := match newTarget with | .undefined => false | _ => true
  let frame ← alloc (8 * (11 + args.length))
  let first := frame +ₚ 8
  let word (i : Nat) := first +ₚ 8 * i
  store frame (← handleOf newTarget)
  store (word 0) (UInt64.ofNat args.length)
  store (word 2) (if isConstruct then 1 else 0 : UInt64)
  store (word 5) (← currentIsolate)
  store (word 6) (← handleOf .undefined)
  store (word 7) (← handleOf realm)
  store (word 8) (← handleOf (field n%"Data"))
  store (word 9) (← handleOf (field n%"This"))
  for (v, i) in args.zipIdx do store (word (10 + i)) (← handleOf v)
  return first

/-- The frame of a call about a property (`v8::PropertyCallbackInfo`). -/
def propertyFrame (key : Val) (info : Ref) : M Ptr := do
  let σ := (← inner).store
  let field (name : Name) : Val := Js.field σ info name
  let frame ← alloc (8 * 11)
  let word (i : Nat) := frame +ₚ 8 * i
  store (word 0) (← handleOf key)
  store (word 5) (← currentIsolate)
  store (word 6) (← handleOf (field n%"ReturnValue"))
  store (word 7) (← handleOf (match field n%"Data" with | .absent => .undefined | .enum _ => .undefined | v => v))
  store (word 8) (← handleOf (field n%"This"))
  store (word 9) (0 : UInt64)
  return frame

/-- The value that a frame has for what is given back. -/
def given (frame : Ptr) : M Val := do valueOf (← load UInt64 (frame +ₚ 48))

/-- A key that is a whole number is an index. -/
def indexOf? : Val → Option UInt32
  | .math (.int n) => some (UInt32.ofInt n)
  | _ => none

section
variable (outside : Outside) (through : Through)

/-- What a `v8::Maybe` has, whose value stands behind its truth value at the place that its size asks for, or ~empty~. -/
def maybe (size : Nat) (place : Ptr) (read : Ptr → M Val) : M Val := do
  if ← load Bool place then read (place +ₚ size) else return .enum n%"empty"

/-- `v8::Intercepted` and the value of the frame, as a List. -/
def intercepted (frame : Ptr) (answer : UInt32) : M Val := do newList [.math (.int answer.toNat), ← given frame]

/-- The Record that a call has as its information. -/
def infoOf : Val → M Ref
  | .record info => return info
  | v => notSo v "the information of a call"

/-- Calls C++ in one of the ways that the notation names (`cpp::call`). The name alone says which way it is, and never what the values are: a context and a module are Records as well. -/
def callInto (main : M Int32) (kind : Name) (args : List Val) : M Val := do
  let is (name : Name) : Bool := Nat.beq kind name
  match args with
  | [] =>
    if is n%"main" then return .math (.int (← main).toInt)
    broken s!"a call of C++ of the kind {Name.toString kind}"
  | f :: args =>
    let f ← toPtr f
    match args with
    | [] =>
      if is n%"nothing" then
        through.byPointer__Unit f
        return unused
      -- The virtual functions of a `v8::ValueSerializer::Delegate` or a `v8::ValueDeserializer::Delegate`: `f` is the object.
      if is n%"HasCustomHostObject" then
        return .bool (← through.virtual_ZN2v815ValueSerializer8Delegate19HasCustomHostObjectEPNS_7IsolateE f (← currentIsolate))
      if is n%"ReadHostObject" then
        let result ← alloc 8
        through.virtual_ZN2v817ValueDeserializer8Delegate14ReadHostObjectEPNS_7IsolateE result f (← currentIsolate)
        return ← atLocal result
      broken s!"a call of C++ of the kind {Name.toString kind}"
    | [a] =>
      if is n%"IsHostObject" then
        let result ← alloc 2
        through.virtual_ZN2v815ValueSerializer8Delegate12IsHostObjectEPNS_7IsolateENS_5LocalINS_6ObjectEEE result f (← currentIsolate) (← localWith a)
        return ← maybe 1 result fun p => return .bool (← load Bool p)
      if is n%"WriteHostObject" then
        let result ← alloc 2
        through.virtual_ZN2v815ValueSerializer8Delegate15WriteHostObjectEPNS_7IsolateENS_5LocalINS_6ObjectEEE result f (← currentIsolate) (← localWith a)
        return ← maybe 1 result fun p => return .bool (← load Bool p)
      if is n%"GetSharedArrayBufferId" then
        let result ← alloc 8
        through.virtual_ZN2v815ValueSerializer8Delegate22GetSharedArrayBufferIdEPNS_7IsolateENS_5LocalINS_17SharedArrayBufferEEE result f (← currentIsolate) (← localWith a)
        return ← maybe 4 result fun p => return .math (.int (← load UInt32 p).toNat)
      if is n%"ThrowDataCloneError" then
        through.virtual_ZN2v815ValueSerializer8Delegate19ThrowDataCloneErrorENS_5LocalINS_6StringEEE f (← localWith a)
        return unused
      if is n%"GetSharedArrayBufferFromId" then
        let result ← alloc 8
        through.virtual_ZN2v817ValueDeserializer8Delegate26GetSharedArrayBufferFromIdEPNS_7IsolateEj result f (← currentIsolate) (← whole a)
        return ← atLocal result
      if is n%"function" then
        let frame ← functionFrame (← infoOf a)
        -- The object is one word: where the words of the frame are.
        through.byPointer_Ptr_Unit f frame
        return ← given frame
      if is n%"enumerator" then
        let frame ← propertyFrame .undefined (← infoOf a)
        through.byPointer_Ptr_Unit f frame
        return ← given frame
      if is n%"rejected" then
        -- `v8::PromiseRejectMessage`: the promise, what has happened, and the value.
        let info ← infoOf a
        let σ := (← inner).store
        let message ← alloc 24
        putLocal message (Js.field σ info n%"Promise")
        store (message +ₚ 8) (← (whole (Js.field σ info n%"Event") : M Int32))
        putLocal (message +ₚ 16) (Js.field σ info n%"Value")
        through.byPointer_Ptr_Unit f message
        return unused
      if is n%"next" then
        let result ← alloc 8
        through.byPointer_Ptr_Ptr_Unit f result (← toPtr a)
        return ← atLocal result
      if is n%"thread" then
        -- libuv gives `pthread_create` a function that gives nothing (`uv_thread_cb`), and takes its type through a union: nobody asks for what it gives.
        through.byPointer_Ptr_Unit f (← toPtr a)
        return unused
      if is n%"microtask" then
        through.byPointer_Ptr_Unit f (← toPtr a)
        return unused
      if is n%"interrupt" then
        through.byPointer_Ptr_Ptr_Unit f (← currentIsolate) (← toPtr a)
        return unused
      broken s!"a call of C++ of the kind {Name.toString kind}"
    | [key, b] =>
      if is n%"getter" then
        let frame ← propertyFrame key (← infoOf b)
        match indexOf? key with
        | some i => return ← intercepted frame (← through.byPointer_UInt32_Ptr_UInt32 f i frame)
        | none => return ← intercepted frame (← through.byPointer_Ptr_Ptr_UInt32 f (← localWith key) frame)
      if is n%"native getter" then
        let frame ← propertyFrame key (← infoOf b)
        through.byPointer_Ptr_Ptr_Unit f (← localWith key) frame
        return ← given frame
      if is n%"message" then
        through.byPointer_Ptr_Ptr_Unit f (← localWith key) (← localWith b)
        return unused
      if is n%"evaluation" then
        let result ← alloc 8
        through.byPointer_Ptr_Ptr_Ptr_Unit f result (← localWith key) (← localWith b)
        return ← atLocal result
      broken s!"a call of C++ of the kind {Name.toString kind}"
    | [key, value, c] =>
      if is n%"setter" then
        let frame ← propertyFrame key (← infoOf c)
        let v ← localWith value
        match indexOf? key with
        | some i => return ← intercepted frame (← through.byPointer_UInt32_Ptr_Ptr_UInt32 f i v frame)
        | none => return ← intercepted frame (← through.byPointer_Ptr_Ptr_Ptr_UInt32 f (← localWith key) v frame)
      if is n%"definer" then
        let frame ← propertyFrame key (← infoOf c)
        -- A `v8::PropertyDescriptor`: its first word is the number of its Record.
        let place ← alloc 8
        store place (← handleOf value)
        match indexOf? key with
        | some i => return ← intercepted frame (← through.byPointer_UInt32_Ptr_Ptr_UInt32 f i place frame)
        | none => return ← intercepted frame (← through.byPointer_Ptr_Ptr_Ptr_UInt32 f (← localWith key) place frame)
      if is n%"native setter" then
        let frame ← propertyFrame key (← infoOf c)
        through.byPointer_Ptr_Ptr_Ptr_Unit f (← localWith key) (← localWith value) frame
        return ← given frame
      if is n%"stackTrace" then
        let result ← alloc 8
        through.byPointer_Ptr_Ptr_Ptr_Ptr_Unit f result (← localWith key) (← localWith value) (← localWith c)
        return ← atLocal result
      if is n%"importMeta" then
        through.byPointer_Ptr_Ptr_Ptr_Unit f (← localWith key) (← localWith value) (← localWith c)
        return unused
      if is n%"modifyCode" then
        -- `v8::ModifyCodeGenerationFromStringsResult`: whether it's allowed, and another text.
        let result ← alloc 16
        through.byPointer_Ptr_Ptr_Ptr_Bool_Unit f result (← localWith key) (← localWith value) (← truth c)
        return ← newList [.bool (← load Bool result), ← atLocal (result +ₚ 8)]
      if is n%"iteration" then
        return .math (.int (← through.byPointer_UInt32_Ptr_Ptr_Int32 f (← whole key) (← localWith value) (← toPtr c)).toInt)
      if is n%"resolveByIndex" then
        let result ← alloc 8
        through.byPointer_Ptr_Ptr_UInt64_Ptr_Unit f result (← localWith key) (← whole value) (← localWith c)
        return ← atLocal result
      broken s!"a call of C++ of the kind {Name.toString kind}"
    | [a, b, c, d] =>
      if is n%"resolve" then
        let result ← alloc 8
        through.byPointer_Ptr_Ptr_Ptr_Ptr_Ptr_Unit f result (← localWith a) (← localWith b) (← localWith c) (← localWith d)
        return ← atLocal result
      broken s!"a call of C++ of the kind {Name.toString kind}"
    | [a, b, c, d, e] =>
      if is n%"import" then
        let result ← alloc 8
        through.byPointer_Ptr_Ptr_Ptr_Ptr_Ptr_Ptr_Unit f result (← localWith a) (← localWith b) (← localWith c) (← localWith d) (← localWith e)
        return ← atLocal result
      broken s!"a call of C++ of the kind {Name.toString kind}"
    | [a, b, c, d, phase, e] =>
      if is n%"importPhase" then
        let result ← alloc 8
        through.byPointer_Ptr_Ptr_Ptr_Ptr_Ptr_Int32_Ptr_Unit f result (← localWith a) (← localWith b) (← localWith c) (← localWith d) (← whole phase) (← localWith e)
        return ← atLocal result
      broken s!"a call of C++ of the kind {Name.toString kind}"
    | _ => broken s!"a call of C++ of the kind {Name.toString kind}"

end

end NodeHost
