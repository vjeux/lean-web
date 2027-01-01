import NodeHost.Memory
import Node.Cpp.Std.Text

/-!
# Handles, and what V8 keeps in the memory of C++

The functions of V8's API that read or write memory of C++ themselves, as its headers say how: handles, the places of a call's frame, and objects that stand in a variable of C++. The comment on each
names the functions that it is, by their names in C++.
-/

namespace NodeHost.Hand

open Ecma Ecma.Machine
open Node.Cpp

variable [Runner]

/-! ## Handles: `v8-local-handle.h`, `v8-persistent-handle.h`, `v8-internal.h` -/

/-- A new slot with what is in another one. -/
def copied (slot : Ptr) : M Ptr := do
  if slot == .null then return .null
  let new ← alloc 8
  store new (← load UInt64 slot)
  return new

/-- `v8::Local::New`: a `v8::Local` of what another handle has. -/
def localOf (result _isolate that : Ptr) : M Unit := do store result (← copied (← load Ptr that))

/-- `v8::PersistentBase::Get`, `v8::BasicTracedReference::Get` -/
def localOfThis (result this _isolate : Ptr) : M Unit := localOf result _isolate this

/-- Whether two handles have the same value: neither has one, or both have the same number, or `===` of ECMA-262 without its rule for numbers, for V8 compares the addresses. -/
def areSame (a b : Ptr) : M Bool := do
  let (x, y) := (← load Ptr a, ← load Ptr b)
  if x == .null || y == .null then return x == y
  let (n, m) := (← load UInt64 x, ← load UInt64 y)
  if n == m then return true
  return Val.beq (← valueOf n) (← valueOf m)

/-- `v8::Local::operator==`, `v8::PersistentBase::operator==` -/
def isSame (this that : Ptr) : M Bool := areSame this that
/-- `v8::Local::operator!=` -/
def isOther (this that : Ptr) : M Bool := return !(← areSame this that)

/-- `v8::api_internal::GlobalizeReference` -/
def globalize (_isolate : Ptr) (value : UInt64) : M Ptr := do
  let slot ← alloc 8
  store slot value
  return slot
/-- `v8::api_internal::Eternalize` -/
def eternalize (_isolate handle : Ptr) : M Ptr := copied handle
/-- `v8::api_internal::DisposeGlobal` -/
def disposeGlobal (slot : Ptr) : M Unit := do
  modify fun w => { w with weak := w.weak.filter (·.1 != slot) }
  free slot
/-- `v8::api_internal::MoveGlobalReference`, `v8::internal::MoveTracedReference` -/
def moveGlobal (from_ to_ : Ptr) : M Unit := do
  store to_ (← load Ptr from_)
  store from_ Ptr.null
/-- `v8::api_internal::MakeWeak` -/
def makeWeak (slot parameter _callback : Ptr) (_type : Int32) : M Unit :=
  modify fun w => { w with weak := (slot, parameter) :: w.weak.filter (·.1 != slot) }
/-- `v8::api_internal::MakeWeak` -/
def makeWeakAlone (place : Ptr) : M Unit := do
  let slot ← load Ptr place
  modify fun w => { w with weak := (slot, .null) :: w.weak.filter (·.1 != slot) }
/-- `v8::api_internal::ClearWeak` -/
def clearWeak (slot : Ptr) : M Ptr := do
  let parameter := ((← inner).weak.find? (·.1 == slot)).map (·.2)
  modify fun w => { w with weak := w.weak.filter (·.1 != slot) }
  return parameter.getD .null
/-- `v8::PersistentBase::IsWeak` -/
def isWeak (this : Ptr) : M Bool := do
  let slot ← load Ptr this
  return (← inner).weak.any (·.1 == slot)

/-- `v8::Global::Global` -/
def emptyGlobal (this : Ptr) : M Unit := store this Ptr.null
/-- `v8::Global::Global` -/
def movedGlobal (this other : Ptr) : M Unit := do
  store this (← load Ptr other)
  store other Ptr.null
/-- `v8::internal::LocalUnchecked::LocalUnchecked` -/
def emptyUnchecked (this : Ptr) : M Unit := store this Ptr.null

/-- `v8::internal::GlobalizeTracedReference` -/
def globalizeTraced (_isolate : Ptr) (value : UInt64) (_slot : Ptr) (_mode _handling : Int32) : M Ptr := globalize _isolate value
/-- `v8::internal::DisposeTracedReference` -/
def disposeTraced (slot : Ptr) : M Unit := free slot

/-- `v8::ValueSerializer::Delegate::ReallocateBufferMemory` -/
def reallocate (_this old : Ptr) (size : UInt64) (actual : Ptr) : M Ptr := do
  store actual size
  Node.Cpp.Library.realloc old size
/-- `v8::ValueSerializer::Delegate::FreeBufferMemory` -/
def freeBuffer (_this buffer : Ptr) : M Unit := Node.Cpp.Library.free buffer

/-- `v8::api_internal::FromJustIsNothing` -/
def fromNothing : M Unit := Node.Cpp.stop (.check "v8::FromJust of what is Nothing")
/-- `v8::api_internal::ToLocalEmpty` -/
def fromEmpty : M Unit := Node.Cpp.stop (.check "v8::ToLocalChecked of an empty MaybeLocal")

/-! ### Scopes. A handle here lives as long as the program, so a scope has nothing to do. -/

/-- `v8::HandleScope::HandleScope`, `v8::SealHandleScope::SealHandleScope`, `v8::Isolate::AllowJavascriptExecutionScope::AllowJavascriptExecutionScope`, `v8::Locker::Initialize`, `v8::ExternalMemoryAccounter::ExternalMemoryAccounter` -/
def scope (_this _isolate : Ptr) : M Unit := return ()
/-- `v8::HandleScope::~HandleScope`, `v8::SealHandleScope::~SealHandleScope`, `v8::Isolate::AllowJavascriptExecutionScope::~AllowJavascriptExecutionScope`, `v8::Isolate::DisallowJavascriptExecutionScope::~DisallowJavascriptExecutionScope`, `v8::Locker::~Locker`, `v8::IsolateGroup::~IsolateGroup`, `v8::PropertyDescriptor::~PropertyDescriptor`, `v8::String::ValueView::~ValueView`, `v8::Isolate::CreateParams::~CreateParams`, `v8::ExternalMemoryAccounter::~ExternalMemoryAccounter`, `v8::BackingStore::~BackingStore`, `v8::ScriptCompiler::CachedData::~CachedData`, `v8::ScriptOrigin::VerifyHostDefinedOptions`, `v8::ArrayBuffer::Allocator::~Allocator`, `v8::MicrotaskQueue::~MicrotaskQueue` -/
def ends (_this : Ptr) : M Unit := return ()
/-- `v8::Isolate::DisallowJavascriptExecutionScope::DisallowJavascriptExecutionScope` -/
def disallow (_this _isolate : Ptr) (_onFailure : UInt32) : M Unit := return ()

/-- `v8::EscapableHandleScopeBase::EscapableHandleScopeBase` -/
def escapable (_this _isolate : Ptr) : M Unit := return ()
/-- `v8::EscapableHandleScopeBase::EscapeSlot` -/
def escape (_this slot : Ptr) : M Ptr := copied slot

/-! ### `v8::LocalVector`: a vector of handles and nothing else, so its bytes are the vector's -/

/-- `v8::LocalVector::LocalVector` -/
def copiedVector (this other : Ptr) : M Unit := do
  let (first, last) := (← load Ptr other, ← load Ptr (other +ₚ 8))
  let n ← distance last first 1
  let new ← alloc n.toNat
  copy n.toNat new first
  store this new
  store (this +ₚ 8) (new +ₚ n.toNat)
  store (this +ₚ 16) (new +ₚ n.toNat)

/-! ## The isolate: `v8-isolate.h` -/

/-- `v8::Isolate::GetCurrent` -/
def current : M Ptr := do match (← inner).isolates with
  | p :: _ => return p
  | [] => undefined "the current isolate of a thread that is in none"
/-- `v8::Isolate::TryGetCurrent` -/
def currentOrNone : M Ptr := return ((← inner).isolates.head?).getD .null
/-- `v8::Isolate::Enter` -/
def enterIsolate (this : Ptr) : M Unit := modify fun w => { w with isolates := this :: w.isolates }
/-- `v8::Isolate::Exit` -/
def exitIsolate (_this : Ptr) : M Unit := modify fun w => { w with isolates := w.isolates.tail }
/-- `v8::Isolate::Allocate` -/
def allocateIsolate (_group : Ptr) : M Ptr := do
  let n := (← inner).isolateCount + 1
  modify fun w => { w with isolateCount := n }
  return .address (isolatePage * n)
/-- `v8::IsolateGroup::GetDefault`, `v8::IsolateGroup::Create` -/
def isolateGroup (result : Ptr) : M Unit := store result (1 : UInt64)

/-! ## Contexts: `v8-context.h` -/

/-- `v8::Context::Enter` -/
def enterContext (this : Ptr) : M Unit := do
  let realm ← atObject this
  let w ← inner
  let (r, σ) := Js.alloc w.store n%"execution context" [(n%"Function", .null), (n%"Realm", realm), (n%"ScriptOrModule", .null)]
  modify fun w => { w with store := σ, contexts := r :: w.contexts }
/-- `v8::Context::Exit` -/
def exitContext (_this : Ptr) : M Unit := modify fun w => { w with contexts := w.contexts.tail }

/-! ## The frame of a call: `v8-function-callback.h`. `values_` and `args_` have a word for each index. -/

/-- A word of a frame. -/
def word (frame : Ptr) (index : Nat) : Ptr := frame +ₚ 8 * index

/-- `v8::FunctionCallbackInfo::IsConstructCall` -/
def isConstruct (this : Ptr) : M Bool := return (← load UInt64 (word this 2)) == 1
/-- `v8::FunctionCallbackInfo::operator[]` -/
def argument (result this : Ptr) (i : Int32) : M Unit := do
  let count := cast Int32 (← load UInt64 this)
  if i < 0 || count ≤ i then putLocal result .undefined
  else store result (word this (10 + i.toInt.toNat))

/-- What a `v8::ReturnValue` writes to is the word of the frame for the value that is given back. -/
def give (this : Ptr) (v : Val) : M Unit := do store (← load Ptr this) (← handleOf v)

/-- `v8::ReturnValue::Set`: with an empty handle it is *undefined*. -/
def giveLocal (this handle : Ptr) : M Unit := do
  let v ← atLocal handle
  give this (if isWord v n%"empty" then .undefined else v)
/-- `v8::ReturnValue::Set` -/
def giveTruth (this : Ptr) (b : Bool) : M Unit := give this (.bool b)
/-- `v8::ReturnValue::Set` -/
def giveInt32 (this : Ptr) (n : Int32) : M Unit := give this (.num (Js.numOf (.int (toInt n))))
/-- `v8::ReturnValue::Set` -/
def giveUInt32 (this : Ptr) (n : UInt32) : M Unit := give this (.num (Js.numOf (.int (toInt n))))
/-- `v8::ReturnValue::Set` -/
def giveInt64 (this : Ptr) (n : Int64) : M Unit := give this (.num (Js.numOf (.int (toInt n))))
/-- `v8::ReturnValue::Set` -/
def giveUInt64 (this : Ptr) (n : UInt64) : M Unit := give this (.num (Js.numOf (.int (toInt n))))
/-- `v8::ReturnValue::SetNull` -/
def giveNull (this : Ptr) : M Unit := give this .null
/-- `v8::ReturnValue::SetUndefined` -/
def giveUndefined (this : Ptr) : M Unit := give this .undefined
/-- `v8::ReturnValue::SetFalse` -/
def giveFalse (this : Ptr) : M Unit := give this (.bool false)
/-- `v8::ReturnValue::SetEmptyString` -/
def giveEmptyString (this : Ptr) : M Unit := give this (.str (Js.strOfUnits []))

/-- `v8::PropertyCallbackInfo::Data` -/
def propertyData (result this : Ptr) : M Unit := store result (word this 7)
/-- `v8::PropertyCallbackInfo::ShouldThrowOnError` -/
def throwsOnError (this : Ptr) : M Bool := return (← load UInt64 (word this 9)) == 1

/-! ## Objects of V8 that stand in C++'s memory -/

/-- `v8::Isolate::CreateParams::CreateParams`: all zeros, but for `allow_atomics_wait`. -/
def params (this : Ptr) : M Unit := do
  zero 160 this
  store (this +ₚ 128) true

/-- `v8::CFunctionInfo::CFunctionInfo`: the type of what is given back (two bytes), how whole numbers of 64 bits are shown, how many parameters there are, and their types. -/
def functionInfo (this returned : Ptr) (count : UInt32) (types : Ptr) (shown : UInt8) : M Unit := do
  zero 16 this
  copy 2 this returned
  store (this +ₚ 2) shown
  store (this +ₚ 4) count
  store (this +ₚ 8) types
/-- `v8::CFunction::CFunction`: where the function is, and its type. V8 would call it from compiled code, and nothing is compiled here. -/
def fastFunction (this address type : Ptr) : M Unit := do
  store this address
  store (this +ₚ 8) type

/-- `v8::ScriptCompiler::CachedData::CachedData` -/
def cachedData (this data : Ptr) (length : Int32) (policy : UInt32) : M Unit := do
  zero 24 this
  store this data
  store (this +ₚ 8) length
  store (this +ₚ 16) policy

/-! Nobody traces a run here (spec 021 DEC-7). Node has a class of its own on top of V8's controller, so the first word of the object is its table, and the others are V8's, who keeps nothing. -/

/-- `v8::platform::tracing::TracingController::TracingController`, `v8::platform::tracing::TracingController::StopTracing`, `v8::platform::tracing::TracingController::~TracingController` -/
def tracing (_this : Ptr) : M Unit := return ()
/-- `v8::platform::tracing::TracingController::Initialize`, `v8::platform::tracing::TracingController::AddTraceStateObserver`, `v8::platform::tracing::TracingController::RemoveTraceStateObserver`, `v8::TracingController::RemoveTraceStateObserver` -/
def tracingWith (_this _what : Ptr) : M Unit := return ()
/-- `v8::platform::tracing::TracingController::GetCategoryGroupEnabled`, `v8::TracingController::GetCategoryGroupEnabled`: a byte that says that nobody traces the category, the same one for all. -/
def category (_this _name : Ptr) : M Ptr := return (← kernel).anyAddress

/-- `v8::ScriptCompiler::CreateCodeCacheForFunction`, `v8::ScriptCompiler::CreateCodeCache`: no code is kept here, and a cache of nothing is refused when somebody brings it back. -/
def codeCache (_script : Ptr) : M Ptr := do
  let cache ← alloc 24
  cachedData cache (← alloc 0) 0 0
  return cache

/-- `v8::ResourceConstraints::ConfigureDefaults`: how much memory V8 takes is its own affair, and here it has no limit. -/
def constraints (_this : Ptr) (_memory _address : UInt64) : M Unit := return ()

/-! ### How much memory V8 has -/

section
open NodeProgram.Gen

/-- `v8::HeapStatistics::HeapStatistics`: zeros. -/
def noHeapStatistics (this : Ptr) : M Unit := zero size_of_v8_HeapStatistics this
/-- `v8::HeapSpaceStatistics::HeapSpaceStatistics`: no name of a space, and zeros. -/
def noSpaceStatistics (this : Ptr) : M Unit := do
  zero size_of_v8_HeapSpaceStatistics this
  store this Ptr.null
/-- `v8::HeapCodeStatistics::HeapCodeStatistics`: zeros. -/
def noCodeStatistics (this : Ptr) : M Unit := zero size_of_v8_HeapCodeStatistics this

/-- The numbers of a List, each in a word of its own. -/
private def putNumbers (place : Ptr) (numbers : List Val) : M Unit := do
  for (v, i) in numbers.zipIdx do store (word place i) (← (whole v : M UInt64))

/-- The elements of a List. -/
private def elementsOf (v : Val) : M (List Val) := do match v with
  | .list r => return Js.elems (← inner).store r
  | v => notSo v "a List"

/-- `v8::Isolate::GetHeapStatistics` -/
def heapStatistics (_isolate statistics : Ptr) : M Unit := do putNumbers statistics (← elementsOf (← call n%"v8::Isolate::GetHeapStatistics" [isolate]))

/-- `v8::Isolate::GetHeapCodeAndMetadataStatistics` -/
def codeStatistics (_isolate statistics : Ptr) : M Bool := do
  putNumbers statistics (← elementsOf (← call n%"v8::Isolate::GetHeapCodeAndMetadataStatistics" [isolate]))
  return true

/-- `v8::Isolate::GetHeapSpaceStatistics` -/
def spaceStatistics (_isolate statistics : Ptr) (index : UInt64) : M Bool := do
  let v ← call n%"v8::Isolate::GetHeapSpaceStatistics" [isolate, .math (.int index.toNat)]
  if isWord v n%"empty" then return false
  let name :: sizes ← elementsOf v | notSo v "a space"
  store statistics (← toText name)
  putNumbers (word statistics 1) sizes
  return true

-- The fields stand in `v8-statistics.h` in the order in which the algorithms give them.
example : [at_v8_HeapStatistics_total_heap_size, at_v8_HeapStatistics_total_heap_size_executable, at_v8_HeapStatistics_total_physical_size, at_v8_HeapStatistics_total_available_size,
    at_v8_HeapStatistics_used_heap_size, at_v8_HeapStatistics_heap_size_limit, at_v8_HeapStatistics_malloced_memory, at_v8_HeapStatistics_external_memory, at_v8_HeapStatistics_peak_malloced_memory,
    at_v8_HeapStatistics_does_zap_garbage, at_v8_HeapStatistics_number_of_native_contexts, at_v8_HeapStatistics_number_of_detached_contexts, at_v8_HeapStatistics_total_global_handles_size,
    at_v8_HeapStatistics_used_global_handles_size, at_v8_HeapStatistics_total_allocated_bytes] = (List.range 15).map (8 * ·) := rfl
example : [at_v8_HeapSpaceStatistics_space_name, at_v8_HeapSpaceStatistics_space_size, at_v8_HeapSpaceStatistics_space_used_size, at_v8_HeapSpaceStatistics_space_available_size,
    at_v8_HeapSpaceStatistics_physical_space_size] = (List.range 5).map (8 * ·) := rfl
example : [at_v8_HeapCodeStatistics_code_and_metadata_size, at_v8_HeapCodeStatistics_bytecode_and_metadata_size, at_v8_HeapCodeStatistics_external_script_source_size,
    at_v8_HeapCodeStatistics_cpu_profiler_metadata_size] = (List.range 4).map (8 * ·) := rfl

end

/-- `v8::String::ValueView::ValueView`: the units of a String as an array of bytes, or of numbers of 16 bits when one is above 255. The word at 8 says where they are. -/
def valueView (this _isolate string : Ptr) : M Unit := do
  let .str s := ← atLocal string | undefined "the units of no String"
  let units := Js.strUnits s
  let isOneByte := units.all (· < 256)
  let at_ ← allocWith (units.flatMap fun u => digits u (if isOneByte then 1 else 2)).toArray
  store this (← load Ptr string)
  store (this +ₚ 8) at_
  store (this +ₚ 16) (UInt32.ofNat units.length)
  store (this +ₚ 20) isOneByte

/-- `v8::String::GetExternalOneByteStringResource`, `v8::String::GetExternalStringResource`: a String has its own units here. -/
def noResource (_this : Ptr) : M Ptr := return .null

/-- A `v8::ScriptOrigin` with what a Record says. -/
def putOrigin (result : Ptr) (v : Val) : M Unit := do
  zero 40 result
  let .record r := v | notSo v "where a text is from"
  let σ := (← inner).store
  let of (name : Name) : Val := Js.field σ r name
  let n (name : Name) : M Int32 := match of name with | .math (.int n) => return Int32.ofInt n | _ => return 0
  putLocal result (of n%"Name")
  store (result +ₚ 8) (← n n%"Line")
  store (result +ₚ 12) (← n n%"Column")
  store (result +ₚ 16) (if of n%"IsModule" matches .bool true then 8 else 0 : Int32)
  store (result +ₚ 20) (← n n%"Id")
  putLocal (result +ₚ 24) (of n%"SourceMap")
  putLocal (result +ₚ 32) (of n%"Options")
/-- `v8::Function::GetScriptOrigin` -/
def originOfFunction (result this : Ptr) : M Unit := do putOrigin result (← call n%"v8::Function::GetScriptOrigin" [← atObject this])
/-- `v8::Message::GetScriptOrigin` -/
def originOfMessage (result this : Ptr) : M Unit := do putOrigin result (← call n%"v8::Message::GetScriptOrigin" [← atObject this])

/-- The `v8::Local`s of a `v8::MemorySpan`: where they are, and how many. -/
def localsIn (span : Ptr) : M Val := do newList (← go (← load Ptr span) (← load UInt64 (span +ₚ 8)).toNat)
where
  go (p : Ptr) : Nat → M (List Val)
    | 0 => return []
    | n + 1 => do return (← atLocal p) :: (← go (p +ₚ 8) n)
/-- The `std::string_view`s of a `v8::MemorySpan`, each the number of its characters after where they are. -/
def textsIn (span : Ptr) : M Val := do newList (← go (← load Ptr span) (← load UInt64 (span +ₚ 8)).toNat)
where
  go (p : Ptr) : Nat → M (List Val)
    | 0 => return []
    | n + 1 => do return strOf ((← Library.bytesFrom (← load Ptr p) (← load UInt64 (p +ₚ 8)).toNat).map (·.toNat)) :: (← go (p +ₚ 16) n)
/-- `v8::DictionaryTemplate::New` -/
def dictionary (result _isolate names : Ptr) : M Unit := do putLocal result (← call n%"v8::DictionaryTemplate::New" [isolate, ← textsIn names])
/-- `v8::DictionaryTemplate::NewInstance` -/
def dictionaryInstance (result this context values : Ptr) : M Unit := do
  putLocal result (← call n%"v8::DictionaryTemplate::NewInstance" [← atObject this, ← atLocal context, ← localsIn values])
/-- `v8::Module::CreateSyntheticModule` -/
def syntheticModule (result _isolate name exports steps : Ptr) : M Unit := do
  putLocal result (← call n%"v8::Module::CreateSyntheticModule" [isolate, ← atLocal name, ← localsIn exports, callback n%"cpp::evaluation" steps])

/-- `v8::Array::New`: the values come from a `std::function` one after the other. Its object is C++'s, so C++ keeps a copy until the array is there. -/
def arrayFrom (result context : Ptr) (length : UInt64) (next : Ptr) : M Unit := do
  putLocal result (← call n%"v8::Array::New(v8::Local<v8::Context>, uint64_t, std::function<v8::MaybeLocal<v8::Value>()>)"
    [← atLocal context, .math (.int length.toNat), .closure n%"cpp::next" [ofPtr (← load Ptr (next +ₚ 24)), ofPtr (← load Ptr next)]])

/-- `v8::V8::Initialize` -/
def initializeV8 (_hash : Int32) : M Bool := return true
/-- `v8::V8::SetEntropySource`: V8's own random numbers are a choice of the run. -/
def entropy (_source : Ptr) : M Unit := return ()
/-- `v8::Platform::GetPageAllocator`: an object of V8's platform, and nobody here calls a function of it. -/
def pageAllocator (_this : Ptr) : M Ptr := return .address 4096

/-! ## The heap for objects of C++: `cppgc`

Its headers read and write its memory themselves, so here it is as they know it. A heap is an `AllocationHandle` and behind it, at 8, the region of its weak handles: `nodes_`, `free_list_head_` at 24,
`nodes_in_use_` at 32, and two references. An object has 16 bytes in front of it: the heap, and a header whose half word at 12 has the number of its class and the bit that says that it is made.
Nothing is collected here, so an object ends with its heap (`endHeap`). -/

/-- Changes what is kept of a heap. -/
def changeHeap (place : Ptr) (f : CppHeap → CppHeap) : M Unit :=
  modifyKernel fun k => { k with heaps := k.heaps.map fun h => if h.place == place then f h else h }

/-- `v8::CppHeap::Create` -/
def createHeap (result _platform _parameters : Ptr) : M Unit := do
  let place ← alloc 64
  zero 64 place
  modifyKernel fun k => { k with heaps := { place } :: k.heaps }
  store result place
/-- `v8::CppHeap::GetAllocationHandle` -/
def allocationHandle (this : Ptr) : M Ptr := return this
/-- `v8::Isolate::GetCppHeap` -/
def heapOf (this : Ptr) : M Ptr := return (((← kernel).heaps.find? (·.isolate == this)).map (·.place)).getD .null

/-- `cppgc::internal::EnsureGCInfoIndexTrait::EnsureGCInfoIndex`: the number of a class, which has its own place in the program. 0 is none. -/
def classNumber (registered _trace finish _name : Ptr) : M UInt16 := do
  let n ← load UInt16 registered
  if n != 0 then return n
  let all := (← kernel).classes
  let n := UInt16.ofNat (all.length + 1)
  modifyKernel fun k => { k with classes := all ++ [finish] }
  store registered n
  return n

/-- `cppgc::internal::MakeGarbageCollectedTraitInternal::Allocate` -/
def allocateObject (heap : Ptr) (size : UInt64) (number : UInt16) : M Ptr := do
  let front ← alloc (16 + size.toNat)
  zero 16 front
  store front heap
  store (front +ₚ 12) number
  let object := front +ₚ 16
  changeHeap heap fun h => { h with objects := (object, number.toNat) :: h.objects }
  return object

/-- `cppgc::internal::WeakPersistentPolicy::GetPersistentRegion`: of any address in an object, for a base of a class can stand behind its beginning. -/
def regionOf (inner : Ptr) : M Ptr := do match inner with
  | .to object _ => return (← load Ptr (.to object 0)) +ₚ 8
  | _ => undefined "the heap of what is no object"
/-- `cppgc::internal::PersistentRegion::IsCreationThread`: a heap is its isolate's, which one thread at a time is in. -/
def isCreationThread (_this : Ptr) : M Bool := return true
/-- `cppgc::internal::PersistentRegionBase::RefillFreeListAndAllocateNode`: V8 makes 256 nodes at once and gives one of them; here comes the one. -/
def newNode (this owner trace : Ptr) : M Ptr := do
  let node ← alloc 16
  store node owner
  store (node +ₚ 8) trace
  store (this +ₚ 32) ((← load UInt64 (this +ₚ 32)) + 1)
  changeHeap (this -ₚ 8) fun h => { h with nodes := node :: h.nodes }
  return node

/-- The end of a heap, as `HeapBase::Terminate` has it: no weak handle leads to an object any more, and each object ends. A node is in use as long as it has a function. -/
def endHeap (finish : Ptr → Ptr → M Unit) (place : Ptr) : M Unit := do
  let k ← kernel
  let some h := k.heaps.find? (·.place == place) | undefined "the end of no heap"
  for node in h.nodes do
    if (← load Ptr (node +ₚ 8)) != .null then
      let owner ← load Ptr node
      store owner Ptr.null
      store (owner +ₚ 8) Ptr.null
    free node
  for (object, number) in h.objects.reverse do
    let f := (k.classes[number - 1]?).getD .null
    if f != .null then finish f object
    free (object -ₚ 16)
  free place
  modifyKernel fun k => { k with heaps := k.heaps.filter (·.place != place) }

/-- `v8::Object::Wrap`: what of C++ an object has is for a collection, and for `v8::Object::Unwrap`, which Node doesn't call. -/
def wrap (_isolate : Ptr) (_object : UInt64) (_tag : UInt16) (_what : Ptr) : M Unit := return ()

/-! ## V8's own allocator for the bytes of an `ArrayBuffer`: C's memory (`ArrayBufferAllocator`, `api.cc`). Node hands it on with its own, and nobody else asks it: the bytes of an `ArrayBuffer` are a Data Block. -/

/-- `v8::ArrayBuffer::Allocator::NewDefaultAllocator`: an object without a table of the program. -/
def newAllocator : M Ptr := do
  let this ← alloc 8
  zero 8 this
  return this
/-- `v8::ArrayBuffer::Allocator::AllocateUninitialized` -/
def allocateBlank (_this : Ptr) (length : UInt64) : M Ptr := alloc length.toNat
/-- `v8::ArrayBuffer::Allocator::Allocate` -/
def allocateZeros (_this : Ptr) (length : UInt64) : M Ptr := do
  let p ← alloc length.toNat
  zero length.toNat p
  return p
/-- `v8::ArrayBuffer::Allocator::Free` -/
def freeBytes (_this data : Ptr) (_length : UInt64) : M Unit := free data

/-! ## Texts that stand in C++'s memory -/

/-- A `std::string` with a text. -/
def newString (result : Ptr) (text : String) : M Unit := do
  let at_ ← allocWith (text.toUTF8.toList.map Byte.number).toArray
  Std.StringOf.part 1 result at_ (UInt64.ofNat text.utf8ByteSize)

/-- `v8::Isolate::GetDefaultLocale` -/
def defaultLocale (result _this : Ptr) : M Unit := newString result "en-US"

end NodeHost.Hand
