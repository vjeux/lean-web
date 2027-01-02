import Web.Assembly.Limits
import Web.Assembly.Values

/-!
# The embedding interface for the steps of the JavaScript API

The operations that the steps of the WebAssembly JavaScript Interface call by the names of the core's appendix (`module_decode`, `mem_grow`), and what they ask of the store in words. Each is one step of the machine
(spec 011 FR12), on what the agent has (`Web.Assembly`). `func_invoke` and `module_instantiate` run code of the language in between, so they are steps themselves (`spec-data/wasm-js-api/`) that go from one call
of the host to the next with the operations here.
-/

namespace Web

open Ecma

variable {M : Model}

/-- An operation on what an agent has of WebAssembly: its result, or why there is none. -/
abbrev AssemblyOp (M : Model) := M.Store → Assembly M → Except Stop (Value M × M.Store × Assembly M)

namespace Assembly

/-- The store, which the steps hand on. -/
def theStore : Value M := .enum n%"associated store"

def error : Value M := .enum n%"error"

def unused : Value M := .enum n%"unused"

/-- Arguments without a meaning are a mistake of who calls the operation. `named` says which one it was. -/
def lacking {α : Type} : Option α → Except Stop α
  | some a => .ok a
  | none => .error (.stuck 0 0 n%"argument types")

/-- A value that is made of what the agent has, and the agent with something changed. -/
def give (a : Assembly M) (σ : M.Store) (v : Making M (Value M)) : Except Stop (Value M × M.Store × Assembly M) :=
  let (v, σ, types) := v (σ, a.types)
  .ok (v, σ, { a with types })

/-! ## The bytes of a memory in two places -/

/-- The bytes that a Data Block has. -/
def bytesIn (σ : M.Store) (block : Ref) : ByteArray :=
  (M.elems σ block).foldl (init := ByteArray.emptyWithCapacity (M.length σ block)) fun bytes v => bytes.push (UInt8.ofNat ((toNat v).getD 0))

/-- Every byte as the value of an element. -/
def elementsOf (bytes : ByteArray) : List (Value M) := bytes.data.toList.map fun b => nat b.toNat

/-- As many elements that are no bytes, for a block that is not shown. -/
def hidden (size : Nat) : List (Value M) := List.replicate size (.enum n%"a byte that only WebAssembly has")

/-- The store with the bytes that the language has written since it had them. -/
def withBytes (σ : M.Store) (a : Assembly M) : Assembly M := a.blocks.foldl (init := a) fun a (m, block) => match a.shown.contains m with
  | true => { a with store := (Wasm.Embedding.mem_replace a.store m (bytesIn σ block)).getD a.store }
  | false => a

/-- Whether a memory is shared. -/
def isShared (a : Assembly M) (m : Nat) : Bool := ((Wasm.Embedding.mem_type a.store m).bind (·.share?)).isSome

/-- A new Shared Data Block with these bytes. It keeps the events that wrote each byte last (`Ecma.Machine.Memory`), and there are none yet: what WebAssembly does is no event there, since a page has one agent. -/
def newShared (bytes : ByteArray) (σ : M.Store) : Ref × M.Store :=
  let (block, σ) := M.alloc σ n%"Shared Data Block" []
  let (writes, σ) := M.alloc σ n%"List" []
  let σ := M.setElems (M.setElems σ block (elementsOf bytes)) writes (List.replicate bytes.size (.rest []))
  (block, M.setField σ block n%"Writes" (.list writes))

/-- How many bytes a memory has, as a number of 8 bytes, the lowest first. -/
def lengthOf (n : Nat) : ByteArray := ⟨((List.range 8).map fun i => UInt8.ofNat (n / 256 ^ i)).toArray⟩

/-- The block of a shared memory with the bytes that it has now, which can be more than it had. -/
def extended (σ : M.Store) (block : Ref) (bytes : ByteArray) : Except Stop M.Store := do
  if bytes.size > Machine.Prim.blockCapacity then throw (.limit n%"Data Block size")
  let σ := M.setElems σ block (elementsOf bytes)
  match M.field σ block n%"Writes" with
  | .list writes => .ok (M.setElems σ writes (M.elems σ writes ++ List.replicate (bytes.size - M.length σ writes) (.rest [])))
  | _ => .error (.stuck 0 0 n%"Writes")

/-- The Data Blocks with the bytes that WebAssembly has written. A memory that has grown has another block from then on, and a shared one more bytes in the same block. -/
def handBytes (σ : M.Store) (a : Assembly M) : Except Stop (M.Store × Assembly M) := do
  let (σ, a) ← a.blocks.foldrM (init := (σ, { a with blocks := [] })) fun (m, block) (σ, a) => do
    let bytes ← lacking (Wasm.Embedding.mem_bytes a.store m)
    let there := { a with blocks := (m, block) :: a.blocks }
    if bytes.size = M.length σ block then return (if a.shown.contains m then M.setElems σ block (elementsOf bytes) else σ, there)
    else if isShared a m then return (← extended σ block bytes, there)
    else return (σ, a)
  let σ ← a.lengths.foldlM (init := σ) fun σ (m, block) => return M.setElems σ block (elementsOf (lengthOf (← lacking (Wasm.Embedding.mem_bytes a.store m)).size))
  return (σ, a)

/-- `TheDataBlockIdentifiedWithTheMemory ( memaddr )`: “a Data Block which is identified with the underlying memory of _memaddr_”, and a Shared Data Block for a shared memory. -/
def dataBlock (m : Nat) : AssemblyOp M := fun σ a => do
  let bytes ← lacking (Wasm.Embedding.mem_bytes a.store m)
  match a.blocks.lookup m with
  | some block => .ok (.record block, σ, a)
  | none =>
    if bytes.size > Machine.Prim.blockCapacity then throw (.limit n%"Data Block size")
    let a := if isShared a m then { a with shown := m :: a.shown } else a
    let (block, σ) := if isShared a m then newShared bytes σ else
      let (block, σ) := M.alloc σ n%"Data Block" []
      (block, M.setElems σ block (if a.shown.contains m then elementsOf bytes else hidden bytes.size))
    .ok (.record block, σ, { a with blocks := (m, block) :: a.blocks })

/-- `ShowTheMemory ( memaddr )`: a program gets a buffer over the memory's Data Block, and can look into it from now on, and into every other one that the memory has later. -/
def showMemory (m : Nat) : AssemblyOp M := fun σ a => do
  if a.shown.contains m then return (unused, σ, a)
  let bytes ← lacking (Wasm.Embedding.mem_bytes a.store m)
  let σ := match a.blocks.lookup m with
    | some block => M.setElems σ block (elementsOf bytes)
    | none => σ
  return (unused, σ, { a with shown := m :: a.shown })

/-- `TheLengthBlockOfTheMemory ( memaddr )`: what [[ArrayBufferByteLengthData]] is of every growable buffer over a shared memory. -/
def lengthBlock (m : Nat) : AssemblyOp M := fun σ a => do
  let bytes ← lacking (Wasm.Embedding.mem_bytes a.store m)
  match a.lengths.lookup m with
  | some block => .ok (.record block, σ, a)
  | none =>
    let (block, σ) := newShared (lengthOf bytes.size) σ
    .ok (.record block, σ, { a with lengths := (m, block) :: a.lengths })

/-- `TheMemoryIdentifiedWithTheDataBlock ( block )`: its address, or ~empty~ for a block that is no memory's. -/
def memoryOf (block : Value M) : AssemblyOp M := fun σ a => match block with
  | .record r => .ok (match a.blocks.find? fun (_, other) => Nat.beq other r with
    | some (m, _) => nat m
    | none => .enum n%"empty", σ, a)
  | _ => .error (.stuck 0 0 n%"argument types")

/-! ## Runs -/

/-- Steps in one stretch of a run. -/
def mostSteps : Nat := 1000000000000

/-- On to the next place where the host has something to do, or to the end. The answer begins with what it is: `« ~ends~, values »`, `« ~throws~, exnaddr »`, `« ~fails~ »`, `« ~calls~, run, function, arguments »`,
`« ~grows~, run, memidx »`, `« ~waits~, run, memaddr, place, bits, the number that has to be there, nanoseconds or ~empty~ »`, `« ~notifies~, run, memaddr, place, the most »`. -/
def goOn (c : Wasm.Embedding.Config) : AssemblyOp M := fun σ a => do
  let a := withBytes σ a
  let waits (a : Assembly M) (σ : M.Store) (c : Wasm.Embedding.Config) (word : Name) (rest : Making M (List (Value M))) := do
    let (σ, a) ← handBytes σ { a with store := c.store }
    give { a with runs := (a.made, { c with store := {} }) :: a.runs, made := a.made + 1 } σ do form word (nat a.made :: (← rest))
  match Wasm.Embedding.run (profile M.limits.callDepth) mostSteps { c with store := a.store } with
  | .ends s o =>
    let (σ, a) ← handBytes σ { a with store := s }
    match o with
    | .values vs => give a σ do form n%"ends" [← ofVals vs]
    | .exception e => give { a with failure := .exception e } σ (form n%"throws" [nat e])
    | .trap _ => give { a with failure := .trap } σ (form n%"fails" [])
    | .exhausted _ _ => give { a with failure := .exhausted } σ (form n%"fails" [])
  | .grown x c => waits a σ c n%"grows" (pure [nat x.toNat])
  | .waits m place width expected time c =>
    waits a σ c n%"waits" (pure [nat m, nat place, nat width, nat expected, match time with | some n => nat n | none => .enum n%"empty"])
  | .notifies m place most c => waits a σ c n%"notifies" (pure [nat m, nat place, nat most])
  | .calls name arguments c => do
    let host ← lacking (do a.hosts[← name.toNat?]?)
    waits a σ c n%"calls" do pure [host, ← ofVals arguments]
  | .stuck _ => .error (.stuck 0 0 n%"no rule applies")
  | .tooLong => .error (.limit n%"steps of WebAssembly")

/-- `BeginACall ( funcaddr, arguments )` -/
def beginACall (f : Nat) (arguments : Value M) : AssemblyOp M := fun σ a => do
  match Wasm.Embedding.func_invoke a.store f (← lacking (toVals σ arguments)) with
  | some c => goOn { c with store := {} } σ a
  | none => give { a with failure := .trap } σ (form n%"fails" [])

/-- `BeginAnInstance ( module, imports )`: the instance, and how its run goes; or ~error~. -/
def beginAnInstance (m : Nat) (imports : Value M) : AssemblyOp M := fun σ a => do
  let (module_, _, _) ← lacking a.modules[m]?
  let xs ← lacking (do (← items σ imports).mapM (toExternAddr σ))
  let a := withBytes σ a
  match Wasm.Embedding.module_instantiate (profile M.limits.callDepth) a.store module_ xs with
  | .error (.link (.noRoom _)) | .error (.link (.over _ _)) => .ok (error, σ, { a with failure := .limit })
  | .error _ => .ok (error, σ, { a with failure := .link })
  | .ok (i, c) => do
    -- The active segments come first, and the call of the start function is the last instruction. The error of a segment is no trap for whoever could catch it.
    let segments := c.frame.code.length - (if module_.start?.isSome then 1 else 0)
    let of (code : List Wasm.Instr) : Wasm.Embedding.Config := { store := {}, frame := { c.frame with code } }
    let (began, rest) := (of (c.frame.code.take segments), of (c.frame.code.drop segments))
    let (at_, σ, a) ← goOn began σ { a with store := c.store }
    match items σ at_, a.failure with
    | some [_], .trap => give { a with failure := .segment } σ (list [nat i, at_])
    | some [_], _ => give a σ (list [nat i, at_])
    | _, _ =>
      let (at_, σ, a) ← goOn rest σ a
      give a σ (list [nat i, at_])

/-- `ResumeTheRun ( run, answer )`: the host has done what the run asked for. Its answer is a List of values, `« ~exception~, exnaddr »`, `« ~uncatchable~, error »`, ~trap~ from a builtin that throws (§6.1, create a builtin function), or ~unused~ after a memory has grown. Several runs can wait, for a function
that waits for a promise lets others begin and end (`promise-integration.notation`), so it is any of them. -/
def resumeTheRun (run : Nat) (answer : Value M) : AssemblyOp M := fun σ a => match a.runs.lookup run with
  | none => .error (.stuck 0 0 n%"no such run waits")
  | some c =>
    let a := { a with runs := a.runs.filter fun (other, _) => !Nat.beq other run }
    let results : Except Stop (Value M × M.Store × Assembly M) := do goOn (Wasm.Embedding.answered c (← lacking (toVals σ answer))) σ a
    if isWord n%"trap" answer then give { a with failure := .trap } σ (form n%"fails" [])
    else if isWord n%"unused" answer then goOn c σ a
    else match items σ answer with
      | some [word, e] =>
        if isWord n%"exception" word then do goOn (Wasm.Embedding.thrown c (← lacking (toNat e))) σ a
        else if isWord n%"uncatchable" word then give { a with failure := .uncatchable e } σ (form n%"fails" [])
        else results
      | _ => results

/-- `TheTopOfTheStack ( )` of the run that waits. -/
def topOfTheStack : AssemblyOp M := fun σ a => do give a σ (ofVal (← lacking (do Wasm.Embedding.top (← a.runs.head?).2)))

/-- `TheCurrentFrame ( )` of the run that waits: a Record whose [[module]] has the [[mems]]. -/
def currentFrame : AssemblyOp M := fun σ a => do
  let (_, c) ← lacking a.runs.head?
  let (mems, σ) := newList (c.frame.home.mems.toList.map nat) σ
  let (module_, σ) := M.alloc σ n%"Record" [(n%"mems", mems)]
  let (frame, σ) := M.alloc σ n%"Record" [(n%"module", .record module_)]
  .ok (.record frame, σ, a)

/-- `TheFailure ( )`: why the last instantiation or call gave an error, `« ~link~ »`, `« ~limit~ »` where a memory or a table of the module is larger than §8 allows “during runtime”, `« ~segment~ »`, `« ~trap~ »`,
`« ~exception~, exnaddr »`, `« ~uncatchable~, error »` with the error that a function of the host threw, or `« ~exhausted~, error »` with the error that the language has when its own calls are too many. -/
def theFailure : AssemblyOp M := fun σ a => match a.failure with
  | .link => give a σ (form n%"link" [])
  | .limit => give a σ (form n%"limit" [])
  | .segment => give a σ (form n%"segment" [])
  | .uncatchable e => give a σ (form n%"uncatchable" [e])
  | .trap => give a σ (form n%"trap" [])
  | .exception e => give a σ (form n%"exception" [nat e])
  | .exhausted => match M.limits.error? n%"call depth" n%"func_invoke" with
    | some name => give a σ (form n%"exhausted" [.enum name])
    | none => .error (.limit n%"call depth")

/-! ## Modules -/

def moduleDecode (bytes : Value M) : AssemblyOp M := fun σ a => do
  let bs : ByteArray := ⟨((← lacking (bytesOf bytes)).map UInt8.ofNat).toArray⟩
  match Wasm.Embedding.module_decode bs a.features with
  | some m => .ok (nat a.modules.size, σ, { a with modules := a.modules.push (m, bs, none) })
  | none => .ok (error, σ, a)

/-- A module that exceeds a limit is rejected like one that is not valid: both are a `CompileError`. -/
def moduleValidate (m : Nat) : AssemblyOp M := fun σ a => do
  let (module_, bytes, _) ← lacking a.modules[m]?
  match Wasm.Embedding.module_validate module_ a.features, isWithinTheLimits bytes module_ with
  | some mt, true => .ok (unused, σ, { a with modules := a.modules.set! m (module_, bytes, some mt) })
  | _, _ => .ok (error, σ, a)

def moduleImports (m : Nat) : AssemblyOp M := fun σ a => do
  let (module_, _, mt) ← lacking a.modules[m]?
  let mt ← lacking mt
  give a σ do list (← (Wasm.Embedding.module_imports module_ mt).mapM fun (x, y, xt) => do list [ofName x, ofName y, ← ofExternType xt])

def moduleExports (m : Nat) : AssemblyOp M := fun σ a => do
  let (module_, _, mt) ← lacking a.modules[m]?
  let mt ← lacking mt
  give a σ do list (← (Wasm.Embedding.module_exports module_ mt).mapM fun (x, xt) => do list [ofName x, ← ofExternType xt])

/-- `CustomSectionsOf ( bytes )`: “each custom section _customSection_ of _bytes_, interpreted according to the module grammar”, a Record with its [[section]], “the range matched by this customsec production”, the bytes of its
[[name]], and the [[bytes]] behind that. -/
def customSections (bytes : Value M) : AssemblyOp M := fun σ a => do
  let bs ← lacking (bytesOf bytes)
  let (vs, σ) := (Wasm.Embedding.custom_sections ⟨(bs.map UInt8.ofNat).toArray⟩).foldl (init := (([] : List (Value M)), σ)) fun (vs, σ) s =>
    let (r, σ) := M.alloc σ n%"Record" [(n%"section", Web.bytes s.section_), (n%"name", Web.bytes s.name), (n%"bytes", Web.bytes s.contents)]
    (.record r :: vs, σ)
  let (v, σ) := newList vs.reverse σ
  .ok (v, σ, a)

/-! ## What the store has -/

/-- What an operation looks up; none is a mistake of who asks. -/
def found (v : Option (Making M (Value M))) : AssemblyOp M := fun σ a => do give a σ (← lacking v)

/-- The same where the text goes on with ~error~. -/
def orError (v : Option (Making M (Value M))) : AssemblyOp M := fun σ a => match v with
  | some v => give a σ v
  | none => .ok (error, σ, a)

/-- A store that something was changed in, or ~error~. -/
def changed (s : Option Wasm.Embedding.Store) : AssemblyOp M := fun σ a => match s with
  | some store => .ok (theStore, σ, { a with store })
  | none => .ok (error, σ, a)

/-- `(store, address)` with something new in the store; or ~error~ where there is no room. -/
def added (made : Option (Wasm.Embedding.Store × Nat)) : AssemblyOp M := fun σ a => match made with
  | some (store, address) => give { a with store } σ (list [theStore, nat address])
  | none => .ok (error, σ, a)

def funcAlloc (type host : Value M) : AssemblyOp M := fun σ a => do
  let dt ← lacking (toDefined a.types type)
  let made ← lacking (Wasm.Embedding.func_alloc a.store dt (toString a.hosts.size))
  added (some made) σ { a with hosts := a.hosts.push host }

/-- `TheFunctionInstance ( store, funcaddr )`: a Record with its [[code]], which is ~host function~ or something else, and its [[module]] with the [[funcs]]. -/
def functionInstance (f : Nat) : AssemblyOp M := fun σ a => do
  match ← lacking (Wasm.Embedding.func_module a.store f) with
  | none =>
    let (r, σ) := M.alloc σ n%"Record" [(n%"code", .enum n%"host function")]
    .ok (.record r, σ, a)
  | some funcs =>
    let (funcs, σ) := newList (funcs.toList.map nat) σ
    let (module_, σ) := M.alloc σ n%"Record" [(n%"funcs", funcs)]
    let (r, σ) := M.alloc σ n%"Record" [(n%"code", .enum n%"function"), (n%"module", .record module_)]
    .ok (.record r, σ, a)

/-- `TheExpansionOf ( functype )`: its parameters and results. -/
def expansion (type : Value M) : AssemblyOp M := fun σ a => found (do match ← Wasm.Types.expand (← toDefined a.types type) with
  | .FUNC ts us => some do list [← ofValTypes ts, ← ofValTypes us]
  | _ => none) σ a

/-- `TheDefinedTypeWithTheExpansion ( parameters, results )` -/
def functionType (parameters results : Value M) : AssemblyOp M := fun σ a => found (do
  let ts ← toValTypes σ a.types parameters
  let us ← toValTypes σ a.types results
  some (ofDefined (Wasm.Embedding.defined (.FUNC ts us)))) σ a

/-- `TheArrayTypeOfCharCodes ( )`: `(rec (type (array (mut i16)))).0` -/
def charCodes : AssemblyOp M := fun σ a => give a σ (ofDefined (Wasm.Embedding.defined (.ARRAY (.mk (some .MUT) .I16))))

/-- `TheFieldOfTheArray ( store, arrayaddr, index )`, the number that a packed field is. Only builtins ask for one, and theirs are of the type `(array (mut i16))`. -/
def arrayField (r i : Nat) : AssemblyOp M := fun σ a => found (do match (← Wasm.Embedding.array_read a.store r)[i]? with
  | some (.PACK _ n) => some (pure (nat n.toNat))
  | _ => none) σ a

/-- The type of a memory or a table, for whether it is valid. -/
def isOk {α : Type} (type : Option α) (ok : α → Bool) : AssemblyOp M := fun σ a => .ok (.bool ((type.map ok).getD false), σ, a)

def compared {α : Type} (x y : Option α) (is : α → α → Bool) : AssemblyOp M := fun σ a => do .ok (.bool (is (← lacking x) (← lacking y)), σ, a)

/-! ## By name -/

/-- The operation with a name. What stops it is said of that name. -/
def named (alg : AlgId) : List (Name × AssemblyOp M) → Option (AssemblyOp M)
  | [] => none
  | (n, f) :: fs => if Nat.beq alg n then some fun σ a => (f σ a).mapError fun
      | .stuck _ step why => .stuck alg step why
      | why => why
    else named alg fs

def noArgs : List (Name × AssemblyOp M) :=
  [(n%"TheAssociatedStore", fun σ a => .ok (theStore, σ, a)), (n%"TheTopOfTheStack", topOfTheStack), (n%"TheCurrentFrame", currentFrame), (n%"TheFailure", theFailure),
   (n%"TheArrayTypeOfCharCodes", charCodes)]

/-- An operation on something with an address or a number. -/
def of (x : Value M) (f : Nat → AssemblyOp M) : AssemblyOp M := fun σ a => do f (← lacking (toNat x)) σ a

def oneArg (x : Value M) : List (Name × AssemblyOp M) :=
  [(n%"SetTheAssociatedStore", fun σ a => if isWord n%"associated store" x then .ok (unused, σ, a) else .error (.stuck 0 0 n%"no store")),
   (n%"module_decode", moduleDecode x), (n%"module_validate", of x moduleValidate), (n%"module_imports", of x moduleImports), (n%"module_exports", of x moduleExports),
   (n%"CustomSectionsOf", customSections x), (n%"TheExpansionOf", expansion x), (n%"TheDataBlockIdentifiedWithTheMemory", of x dataBlock), (n%"ShowTheMemory", of x showMemory), (n%"TheLengthBlockOfTheMemory", of x lengthBlock),
   (n%"TheMemoryIdentifiedWithTheDataBlock", memoryOf x),
   (n%"IsAValidMemoryType", fun σ a => isOk (toMemType σ x) Wasm.Embedding.memtype_ok σ a),
   (n%"IsAValidTableType", fun σ a => isOk (toTableType σ a.types x) Wasm.Embedding.tabletype_ok σ a),
   (n%"val_default", fun σ a => do orError ((Wasm.Embedding.val_default (← lacking (toValType σ a.types x))).map ofVal) σ a)]

/-- What something in the store has, by its address. -/
def at_ {α : Type} (y : Value M) (get : Wasm.Embedding.Store → Nat → Option α) (show_ : α → Making M (Value M)) : AssemblyOp M := of y fun i σ a => found ((get a.store i).map show_) σ a

def twoArgs (x y : Value M) : List (Name × AssemblyOp M) :=
  let size (n : Nat) : Making M (Value M) := pure (nat n)
  [(n%"BeginACall", of x fun f => beginACall f y), (n%"BeginAnInstance", of x fun m => beginAnInstance m y), (n%"ResumeTheRun", of x fun run => resumeTheRun run y),
   (n%"instance_export", of x fun i σ a => orError ((toName y >>= Wasm.Embedding.instance_export a.store i).map ofExternAddr) σ a),
   (n%"TheDefinedTypeWithTheExpansion", functionType x y), (n%"TheFunctionInstance", of y functionInstance),
   (n%"func_type", at_ y Wasm.Embedding.func_type ofDefined), (n%"table_type", at_ y Wasm.Embedding.table_type ofTableType), (n%"table_size", at_ y Wasm.Embedding.table_size size),
   (n%"mem_type", at_ y Wasm.Embedding.mem_type ofMemType), (n%"mem_size", at_ y Wasm.Embedding.mem_size size), (n%"tag_type", at_ y Wasm.Embedding.tag_type ofDefined),
   (n%"exn_tag", at_ y Wasm.Embedding.exn_tag size), (n%"exn_read", at_ y Wasm.Embedding.exn_read ofVals), (n%"global_type", at_ y Wasm.Embedding.global_type ofGlobalType),
   (n%"global_read", at_ y Wasm.Embedding.global_read ofVal), (n%"TheNumberOfFieldsOfTheArray", at_ y Wasm.Embedding.array_read fun fields => size fields.size),
   (n%"ref_type", fun σ a => do found ((Wasm.Embedding.ref_type a.store (← lacking (toReference σ 3 y))).map ofRefType) σ a),
   (n%"tag_alloc", fun σ a => do added (some (Wasm.Embedding.tag_alloc a.store (← lacking (toDefined a.types y)))) σ a),
   (n%"mem_alloc", fun σ a => do added (Wasm.Embedding.mem_alloc (profile M.limits.callDepth) a.store (← lacking (toMemType σ y))) σ a),
   (n%"match_valtype", fun σ a => compared (toValType σ a.types x) (toValType σ a.types y) Wasm.Embedding.match_valtype σ a),
   (n%"match_externtype", fun σ a => compared (toExternType σ a.types x) (toExternType σ a.types y) Wasm.Embedding.match_externtype σ a)]

def threeArgs (y z : Value M) : List (Name × AssemblyOp M) :=
  [(n%"func_alloc", funcAlloc y z),
   (n%"table_alloc", fun σ a => do
      added (Wasm.Embedding.table_alloc (profile M.limits.callDepth) a.store (← lacking (toTableType σ a.types y)) (← lacking (toReference σ 3 z))) σ a),
   (n%"table_read", of y fun t => of z fun i σ a => orError ((Wasm.Embedding.table_read a.store t i).map ofReference) σ a),
   (n%"mem_grow", of y fun m => of z fun n σ a => do
      let a := withBytes σ a
      match Wasm.Embedding.mem_grow (profile M.limits.callDepth) a.store m n with
      | some store => do let (σ, a) ← handBytes σ { a with store }; .ok (theStore, σ, a)
      | none => .ok (error, σ, a)),
   (n%"global_alloc", fun σ a => do added (some (Wasm.Embedding.global_alloc a.store (← lacking (toGlobalType σ a.types y)) (← lacking (toVal σ z)))) σ a),
   (n%"global_write", of y fun g σ a => do changed (Wasm.Embedding.global_write a.store g (← lacking (toVal σ z))) σ a),
   (n%"exn_alloc", of y fun t σ a => do added (some (Wasm.Embedding.exn_alloc a.store t (← lacking (toVals σ z)))) σ a),
   (n%"TheFieldOfTheArray", of y fun r => of z fun i => arrayField r i)]

def fourArgs (y z w : Value M) : List (Name × AssemblyOp M) :=
  [(n%"table_write", of y fun t => of z fun i σ a => do changed (Wasm.Embedding.table_write a.store t i (← lacking (toReference σ 3 w))) σ a),
   (n%"table_grow", of y fun t => of z fun n σ a => do changed (Wasm.Embedding.table_grow (profile M.limits.callDepth) a.store t n (← lacking (toReference σ 3 w))) σ a),
   (n%"WithTheFieldOfTheArray", of y fun r => of z fun i => of w fun n σ a => do
      changed (some (← lacking (Wasm.Embedding.array_write a.store r i (.PACK .I16 (BitVec.ofNat 16 n))))) σ a)]

/-- The operations by their names and arguments. The first argument of many is the store, which there is one of. -/
def own (alg : AlgId) : List (Value M) → Option (AssemblyOp M)
  | [] => named alg noArgs
  | [x] => named alg (oneArg x)
  | [x, y] => named alg (twoArgs x y)
  | [_, y, z] => named alg (threeArgs y z)
  | [_, y, z, w] => named alg (fourArgs y z w)
  | _ => none

end Assembly
end Web
