import Shaders.Wgsl.Run.Interpret
import Shaders.Wgsl.Run.Texture

/-!
# Invocations that run together

The memory that invocations share, with the accesses that nothing orders (WGSL §14.5), and what they do together: barriers, derivatives, and the functions of
subgroups and quads (§15.6). Which invocation goes on when several can is a choice; every order of the requests is allowed.
-/

namespace Shaders.Wgsl

open Raster.Real

/-! ## Accesses to shared memory -/

/-- Who accessed something: an invocation of a workgroup, after so many barriers for this kind of memory. -/
structure Touch where
  invocation : Nat
  group : Nat
  barriers : Nat
deriving Repr, Inhabited

/-- Whether something is ordered before an access of another invocation. §17.11: “the affected memory and atomic operations program-ordered before the synchronization
function must be visible to all other threads in the workgroup before any affected memory or atomic operation program-ordered after the synchronization function is
executed by a member of the workgroup.” Nothing orders the accesses of different workgroups of one dispatch. -/
def Touch.isBefore (a b : Touch) : Bool := a.invocation = b.invocation || (a.group = b.group && a.barriers < b.barriers)

/-- The accesses to two bytes that something later could race with. -/
structure Trace where
  write : Option Touch := none
  /-- The last read of each invocation since that write. -/
  reads : List Touch := []
deriving Inhabited

/-- The memory of one variable. -/
structure Region where
  buffer : Buffer
  traces : Array Trace := #[]
deriving Inhabited

/-- Which barriers order the accesses to a variable (§17.11.1 to §17.11.3). -/
inductive Kind where
  | storage
  | workgroup
  /-- Memory that no shader writes to, where nothing can race. -/
  | constant
deriving DecidableEq, Repr

/-- A variable that invocations share: the memory of each workgroup is its own. -/
structure SharedVariable where
  kind : Kind
  bytes : Nat
deriving Repr

/-! ## The state of all invocations -/

inductive Status where
  | running (task : Task (Option Item × Private))
  /-- It waits for others: what it asks for, and how it goes on. -/
  | waiting (request : Request) (next : Item → Task (Option Item × Private))
  | finished (result : Option Item) (own : Private)
  | stopped (what : String)

/-- An invocation, with its number and that of its workgroup, its place in there and its place in the subgroup. -/
structure Invocation where
  group : Nat
  «local» : Nat
  subgroup : Nat
  inSubgroup : Nat
  status : Status

instance : Inhabited Invocation := ⟨{ group := 0, «local» := 0, subgroup := 0, inSubgroup := 0, status := .stopped "" }⟩

structure Shared where
  world : World
  variables : Std.HashMap String SharedVariable
  /-- The memory of each variable; that of a workgroup by the number of the workgroup too. -/
  memory : Std.HashMap (String × Option Nat) Region := {}
  /-- What the resource variables of the address space `handle` hold. -/
  handles : Std.HashMap String Handle := {}
  /-- The accesses to the texels of each texture that invocations write to. -/
  texels : Std.HashMap (String × Address) Trace := {}
  /-- How many barriers each workgroup had for the memory of workgroups, for storage and for textures. -/
  barriers : Std.HashMap Nat (Nat × Nat × Nat) := {}
  errors : List DynamicError := []
  /-- Whether something was written that could have gone to another place. -/
  isUnsure : Bool := false

namespace Shared

private def key (s : Shared) (name : String) (group : Nat) : String × Option Nat := match s.variables[name]? with
  | some { kind := .workgroup, .. } => (name, some group)
  | _ => (name, none)

/-- The memory of a variable. §7.3: “For variables in the workgroup address space: When the store type is constructible, the zero value for the store type.” -/
def region (s : Shared) (name : String) (group : Nat) : Region :=
  (s.memory[s.key name group]?).getD { buffer := Buffer.zero (((s.variables[name]?).map (·.bytes)).getD 0) }

/-- The memory of a variable, and everything else without it, until `note` puts it back: nobody else has it in between, so an access changes it where it is and copies nothing. -/
private def take (s : Shared) (name : String) (group : Nat) : Region × Shared := (s.region name group, { s with memory := s.memory.erase (s.key name group) })

def error (s : Shared) (e : DynamicError) : Shared := if s.errors.contains e then s else { s with errors := e :: s.errors }

/-- Note an access to some bytes, and whether it races with another one. “it is a dynamic error” to have two of which one writes and which nothing orders. -/
def trace (s : Shared) (name : String) (who : Touch) (isWrite : Bool) (bytes : List (Nat × Nat)) (r : Region) : Region × Bool :=
  match s.variables[name]? with
  | some { kind := .constant, .. } | none => (r, false)
  | some _ =>
    let traces := if r.traces.size < r.buffer.size then r.traces ++ Array.replicate (r.buffer.size - r.traces.size) {} else r.traces
    let cells := bytes.flatMap fun (first, count) => (List.range ((count + 1) / 2)).map (first / 2 + ·)
    let (traces, hasRace) := cells.foldl (init := (traces, false)) fun (traces, hasRace) i =>
      let t := traces.getD i {}
      let afterWrite := t.write.all (·.isBefore who)
      if isWrite then (traces.setIfInBounds i { write := some who }, hasRace || !(afterWrite && t.reads.all (·.isBefore who)))
      else (traces.setIfInBounds i { t with reads := who :: t.reads.filter (·.invocation ≠ who.invocation) }, hasRace || !afterWrite)
    ({ r with traces }, hasRace)

/-- Who an invocation is for an access to a variable. -/
def accessOf (s : Shared) (name : String) (invocation : Nat) (m : Invocation) : Touch :=
  let (workgroup, storage, _) := (s.barriers[m.group]?).getD (0, 0, 0)
  { invocation, group := m.group, barriers := match s.variables[name]? with
    | some { kind := .workgroup, .. } => workgroup
    | _ => storage }

private def note (s : Shared) (name : String) (group : Nat) (r : Region) (hasRace : Bool) : Shared :=
  let s := { s with memory := s.memory.insert (s.key name group) r }
  if hasRace then s.error (.dataRace name) else s

def load (s : Shared) (invocation : Nat) (m : Invocation) (name : String) (r : Reference) (t : Ty) : Shared × Value :=
  let Γ := s.world.types
  let of (region : Region) : Value := Γ.read region.buffer (Γ.depthOf t) t r.offset
  match s.variables[name]? with
  -- Nothing races with a read of what nobody writes, so there is nothing to note.
  | some { kind := .constant, .. } => (s, of (s.region name m.group))
  | _ =>
    let who := s.accessOf name invocation m
    let (region, s) := s.take name m.group
    let (region, hasRace) := s.trace name who false (Γ.accessible (Γ.depthOf t) t r.offset) region
    let v := of region
    (s.note name m.group region hasRace, v)

/-- Write a value. Where it is a component of a vector, only that is written, but it races as if the whole vector were. -/
def store (s : Shared) (invocation : Nat) (m : Invocation) (name : String) (r : Reference) (t : Ty) (v : Value) : Shared :=
  let Γ := s.world.types
  let bytes := match r.vector with
    | some vector => [vector]
    | none => Γ.accessible (Γ.depthOf t) t r.offset
  let who := s.accessOf name invocation m
  let (region, s) := s.take name m.group
  let (region, hasRace) := s.trace name who true bytes region
  let v := if r.isSure then v else v.unsure
  s.note name m.group { region with buffer := Γ.write (Γ.depthOf t) t r.offset v region.buffer } hasRace

/-- What an atomic function makes of the value that is there (§17.8): the new one, if it writes one, and what it returns. -/
def atomicOperation (name : String) (t : Ty) (old : Value) (arguments : List Value) : Evaluated (Option Value × Value) := do
  let apply_ (operator : String) (v : Value) : Evaluated (Option Value × Value) := do
    return (some (← evaluate { isEarly := false } operator [old, v]), old)
  let wide (v : Value) : Nat := match v with
    -- “old64 = 2^32 × old[1] + old[0]”
    | .vec _ [.int a _ _, .int b _ _] => b.toNat * 2 ^ 32 + a.toNat
    | _ => 0
  match name, arguments with
  | "atomicLoad", _ => return (none, old)
  | "atomicStore", [v] => return (some v, v)
  | "atomicAdd", [v] => apply_ "+" v
  | "atomicSub", [v] => apply_ "-" v
  | "atomicMax", [v] => apply_ "max" v
  | "atomicMin", [v] => apply_ "min" v
  | "atomicAnd", [v] => apply_ "&" v
  | "atomicOr", [v] => apply_ "|" v
  | "atomicXor", [v] => apply_ "^" v
  -- “Atomically stores the value v in the atomic object pointed to atomic_ptr and returns the original value stored in the atomic object before the operation.”
  | "atomicExchange", [v] => return (some v, old)
  -- “Load the original value pointed to by atomic_ptr. Compare the original value to the value cmp using an equality operation. Store the value v only if the result of the
  -- equality comparison was true.” “The equality comparison may spuriously fail on some implementations.” So where it holds, the other result is allowed too.
  | "atomicCompareExchangeWeak", [expected, v] => match ← evaluate { isEarly := false } "==" [old, expected] with
    | .scalar _ (.bool isEqual isSure) =>
      let result : Value := .struct [("old_value", old), ("exchanged", .scalar .bool (.bool isEqual (isSure && !isEqual)))]
      return (if isEqual then some (v.join old) else if isSure then none else some (old.join v), result)
    | _ => throw (.unsupported name)
  -- “Compute value new64 as the minimum of old64 and v64.” “Compute value new64 as the maximum of old64 and v64.”
  | "atomicStoreMin", [v] => return (some (if wide v < wide old then v else old), old)
  | "atomicStoreMax", [v] => return (some (if wide old < wide v then v else old), old)
  | _, _ => let _ := t; throw (.unsupported s!"the function {name}")

/-- “All atomic built-in functions use a relaxed memory ordering.” Of accesses that are atomic none races with another one. -/
def atomic (s : Shared) (m : Invocation) (name : String) (at_ : Reference) (t : Ty) (arguments : List Value) (variable_ : String) : Evaluated (Shared × Value) := do
  let Γ := s.world.types
  let old := Γ.read (s.region variable_ m.group).buffer (Γ.depthOf t) t at_.offset
  let (new, result) ← atomicOperation name t old arguments
  match new with
  | none => return (s, result)
  | some v =>
    let v := if at_.isSure then v else v.unsure
    let (region, s) := s.take variable_ m.group
    return (s.note variable_ m.group { region with buffer := Γ.write (Γ.depthOf t) t at_.offset v region.buffer } false, result)

/-! ## Textures -/

/-- Whether shaders can write to the texture in a variable: “A read-write storage texture supports reading and writing individual texels”, “A write-only storage texture supports writing individual texels”. -/
def isWritten (types : List (Option Ty)) : Bool := types.any fun
  | some (.texture (.storage _ _ _ (.is mode))) => mode ≠ .read
  | _ => false

/-- Note an access to a texel. “All non-atomic read accesses in the handle address space are considered non-private”, “All non-atomic write accesses in the handle address space are considered non-private”,
with “the Workgroup scope” (§14.5.5): what orders them is a barrier for textures in the same workgroup. -/
def traceTexel (s : Shared) (invocation : Nat) (m : Invocation) (name : String) (a : Address) (isWrite : Bool) : Shared :=
  let who : Touch := { invocation, group := m.group, barriers := ((s.barriers[m.group]?).getD (0, 0, 0)).2.2 }
  let t := (s.texels[(name, a)]?).getD {}
  let afterWrite := t.write.all (·.isBefore who)
  let hasRace := if isWrite then !(afterWrite && t.reads.all (·.isBefore who)) else !afterWrite
  let t : Trace := if isWrite then { write := some who } else { t with reads := who :: t.reads.filter (·.invocation ≠ who.invocation) }
  let s := { s with texels := s.texels.insert (name, a) t }
  if hasRace then s.error (.dataRace name) else s

/-- What a function of a texture gives to an invocation that calls it alone, and what it does to the texture. §14.5.1: “A read access occurs when an invocation executes” “Any texture builtin function except:
textureDimensions, textureStore, textureNumLayers, textureNumLevels, textureNumSamples”, and “A write access occurs when an invocation executes” “A textureStore built-in function”. -/
def texture (s : Shared) (invocation : Nat) (m : Invocation) (name : String) (types : List (Option Ty)) (all : List Item) (gradients : Option (List Dyadic × List Dyadic) := none) :
    Evaluated (Shared × Item) := do
  let variable_ := (all.findSome? fun
    | .handle n => match s.handles[n]? with
      | some (.texture _) | some (.external _) => some n
      | _ => none
    | _ => none).getD ""
  let values := all.filterMap fun | .value v => some v | _ => none
  match name, s.handles[variable_]? with
  | "textureStore", some (.texture t) =>
    -- The texture is taken out until it has its new texel, so that it is changed where it is.
    let s := { s with handles := s.handles.erase variable_ }
    let (new, address, isSure) := TextureCall.store t types values
    let s := if (new.place? address).isSome then s.traceTexel invocation m variable_ address true else s
    let s := { s with handles := s.handles.insert variable_ (.texture new) }
    return (if isSure then s else { s with isUnsure := true }, .value (.array []))
  | _, held =>
    let v ← TextureCall.read name (s.handles[·]?) types all gradients
    let s := match name, held with
      | "textureLoad", some (.texture t) =>
        if isWritten types then
          let address := (TextureCall.loadArguments t types values).1
          if (t.place? address).isSome then s.traceTexel invocation m variable_ address false else s
        else s
      | _, _ => s
    return (s, .value v)

end Shared

/-! ## What invocations do together -/

/-- The sum of some values and so on: “Returns the sum of e among all active invocations in the subgroup.” The order is not said; the bounds are those of every order. -/
def reduce (operator : String) (values : List Value) (empty : Value) : Evaluated Value := match values with
  | [] => .ok empty
  | first :: rest => (rest.foldlM (fun sum v => evaluate { isEarly := false } operator [sum, v]) first).map Value.settled

/-- The value of one invocation, or an indeterminate one if it is not there. -/
private def valueOf (all : List (Nat × List Value)) (id : Int) : Option Value :=
  if id < 0 then none else (all.lookup id.toNat).bind (·.head?)

private def integer : Option Value → Int
  | some (.scalar _ (.int n _ _)) => n
  | _ => 0

private def constantOf (n : Int) : Value → Value
  | .scalar s _ => .scalar s (if s.isInteger then .ofInt n else .ofFloat (n : Dyadic))
  | .vec s all => .vec s (all.map fun _ => if s.isInteger then .ofInt n else .ofFloat (n : Dyadic))
  | v => v

/-- What a function of a subgroup or of a quad gives an invocation, from the arguments of all that are active, by their numbers in the subgroup or the quad. -/
def together (name : String) (all : List (Nat × List Value)) (me : Nat) : Evaluated (Value × Bool) := do
  let own := ((all.lookup me).bind (·.head?)).getD (.array [])
  let second := integer ((all.lookup me).bind fun v => v[1]?)
  let values := all.filterMap (·.2.head?)
  let before := (all.filter (·.1 < me)).filterMap (·.2.head?)
  let upTo := (all.filter (·.1 ≤ me)).filterMap (·.2.head?)
  let least := (all.map (·.1)).foldl min me
  let sure (v : Evaluated Value) : Evaluated (Value × Bool) := v.map (·, true)
  -- “An indeterminate value is returned if id does not select an active invocation.”
  let of (id : Int) : Evaluated (Value × Bool) := match valueOf all id with
    | some v => .ok (v, true)
    | none => .ok (own.unsure, name ≠ "subgroupBroadcast")
  match name with
  | "subgroupAdd" => sure (reduce "+" values own)
  | "subgroupExclusiveAdd" => sure (reduce "+" before (constantOf 0 own))
  | "subgroupInclusiveAdd" => sure (reduce "+" upTo own)
  | "subgroupMul" => sure (reduce "*" values own)
  | "subgroupExclusiveMul" => sure (reduce "*" before (constantOf 1 own))
  | "subgroupInclusiveMul" => sure (reduce "*" upTo own)
  | "subgroupMax" => sure (reduce "max" values own)
  | "subgroupMin" => sure (reduce "min" values own)
  | "subgroupAnd" => sure (reduce "&" values own)
  | "subgroupOr" => sure (reduce "|" values own)
  | "subgroupXor" => sure (reduce "^" values own)
  -- “Returns true if e is true for all active invocations in the subgroup.” “Returns true if e is true for any active invocations in the subgroup.”
  | "subgroupAll" => sure (reduce "&" values own)
  | "subgroupAny" => sure (reduce "|" values own)
  -- “Returns a bitmask of the active invocations in the subgroup for whom pred is true. The x component of the return value contains invocations 0 through 31.”
  | "subgroupBallot" =>
    let isTrue : Value → Bool := fun | .scalar _ (.bool b _) => b | _ => false
    let bits := all.foldl (fun n (id, v) => if v.head?.any isTrue then n ||| 1 <<< id else n) 0
    return (.vec .u32 ((List.range 4).map fun i => .ofInt (bits >>> (32 * i) % 2 ^ 32)), true)
  | "subgroupBroadcast" | "quadBroadcast" | "subgroupShuffle" => of second
  | "subgroupBroadcastFirst" => of least
  | "subgroupElect" => return (.scalar .bool (.ofBool (least = me)), true)
  | "subgroupShuffleDown" => of (me + second)
  | "subgroupShuffleUp" => of (me - second)
  | "subgroupShuffleXor" => of (Nat.xor me second.toNat)
  -- “IDs 0 and 3 swap. IDs 1 and 2 swap.” “IDs 0 and 1 swap. IDs 2 and 3 swap.” “IDs 0 and 2 swap. IDs 1 and 3 swap.”
  | "quadSwapDiagonal" => of (Nat.xor me 3)
  | "quadSwapX" => of (Nat.xor me 1)
  | "quadSwapY" => of (Nat.xor me 2)
  | _ => throw (.unsupported s!"the function {name}")

/-- A derivative (§17.6), from the values of the quad. “Let e_i be the value of e provided by the invocation in the same quad as the current invocation, and which has quad invocation
ID i.” Its accuracy is not bounded (§15.7.4.1), so any other value is allowed; the one that is taken is the difference that the text gives. -/
def derivative (name : String) (all : List (Nat × List Value)) (me : Nat) : Evaluated Value := do
  let at_ (i : Nat) : Value := ((all.lookup i).bind (·.head?)).getD (.scalar .f32 (.zero .f32))
  let minus (a b : Nat) : Evaluated Value := evaluate { isEarly := false } "-" [at_ a, at_ b]
  -- “e1 − e0, if the current invocation’s quad ID is 0 or 1. e3 − e2, otherwise.”
  let x : Evaluated Value := if me < 2 ∨ name.endsWith "Coarse" then minus 1 0 else minus 3 2
  -- “e2 − e0, if the current invocation’s quad ID is 0 or 2. e3 − e1, otherwise.”
  let y : Evaluated Value := if me % 2 = 0 ∨ name.endsWith "Coarse" then minus 2 0 else minus 3 1
  if name.startsWith "dpdx" then return (← x).unsure
  else if name.startsWith "dpdy" then return (← y).unsure
  -- “Returns abs(dpdx(e)) + abs(dpdy(e)).”
  else return (← evaluate { isEarly := false } "+" [← evaluate { isEarly := false } "abs" [← x], ← evaluate { isEarly := false } "abs" [← y]]).unsure

/-! ## The order of all requests -/

structure Machine where
  shared : Shared
  members : Array Invocation

namespace Machine

def set (s : Machine) (i : Nat) (status : Status) : Machine := { s with members := s.members.modify i fun m => { m with status } }

private def isRunning (m : Invocation) : Bool := match m.status with
  | .running _ => true
  | _ => false

/-- One request of an invocation, or its end. -/
def step (s : Machine) (i : Nat) : Machine := match s.members[i]? with
  | none => s
  | some m => match m.status with
    | .running (.done (result, own)) =>
      let shared := own.errors.foldl Shared.error s.shared
      { s with shared }.set i (.finished result own)
    | .running (.stopped what) => s.set i (.stopped what)
    | .running (.ask request next) => match request with
      | .load r t => match r.base with
        | .shared name => let (shared, v) := s.shared.load i m name r t; { s with shared }.set i (.running (next (.value v)))
        | _ => s.set i (.stopped "a load")
      | .store r t v => match r.base with
        | .shared name => { s with shared := s.shared.store i m name r t v }.set i (.running (next (.value v)))
        | _ => s.set i (.stopped "a store")
      | .atomic name r t arguments => match r.base with
        | .shared variable_ => match s.shared.atomic m name r t arguments variable_ with
          | .ok (shared, v) => { s with shared }.set i (.running (next (.value v)))
          | .error f => s.set i (.stopped (reprStr f))
        | _ => s.set i (.stopped name)
      | .texture name types arguments =>
        if TextureCall.needsQuad name then s.set i (.waiting request next)
        else match s.shared.texture i m name types arguments with
          | .ok (shared, item) => { s with shared }.set i (.running (next item))
          | .error f => s.set i (.stopped (reprStr f))
      | request => s.set i (.waiting request next)
    | _ => s

/-- What the invocations of a workgroup do when none of them can go on alone: those that wait for the same thing get it. A barrier is for all of them, so it is only met when none waits for the others of its
subgroup or of its quad. -/
def meet (s : Machine) (group : List Nat) : Machine :=
  let waiting := group.filterMap fun i => match s.members[i]? with
    | some ({ status := .waiting request next, .. } : Invocation) => some (i, request, next)
    | _ => none
  let isForAll : Request → Bool := fun
    | .barrier _ | .uniformLoad _ _ => true
    | _ => false
  match (waiting.find? fun (_, request, _) => !isForAll request).or waiting.head? with
  | none => s
  | some (first, request, _) => match request with
    | .barrier _ | .uniformLoad _ _ =>
      -- “A control barrier is executed by all invocations in the same workgroup as if it were executed concurrently.”
      let isSame : Request → Bool := fun other => match request, other with
        | .barrier a, .barrier b => a = b
        | .uniformLoad a _, .uniformLoad b _ => a.base = b.base ∧ a.offset = b.offset
        | _, _ => false
      let all := waiting.filter fun (_, other, _) => isSame other
      let shared := if all.length = group.length then s.shared else s.shared.error .notUniform
      let number := ((s.members[first]?).map (·.group)).getD 0
      let (workgroup, storage, textures) := (shared.barriers[number]?).getD (0, 0, 0)
      let after := match request with
        | .barrier "storageBarrier" => (workgroup, storage + 1, textures)
        -- “Executes a control barrier synchronization function that affects memory operations in the handle address space.”
        | .barrier "textureBarrier" => (workgroup, storage, textures + 1)
        | _ => (workgroup + 1, storage, textures)
      let shared := { shared with barriers := shared.barriers.insert number after }
      -- “Returns the value pointed to by p to all invocations in the workgroup.” The barrier is before the load and behind it.
      let (shared, answer) : Shared × Item := match request, s.members[first]? with
        | .uniformLoad r t, some m => match r.base with
          | .shared name =>
            let (shared, v) := shared.load first m name r t
            ({ shared with barriers := shared.barriers.insert number (after.1 + 1, after.2) }, .value v)
          | _ => (shared, .value (.array []))
        | _, _ => (shared, .value (.array []))
      all.foldl (fun s (i, _, next) => s.set i (.running (next answer))) { s with shared }
    | _ =>
      -- Those of the same subgroup, or of the same quad, that are at the same function are active for it.
      let name := match request with
        | .collective name _ | .derivative name _ | .texture name _ _ => name
        | _ => ""
      let isQuad : Bool := name.startsWith "quad" || match request with | .derivative .. | .texture .. => true | _ => false
      let place (i : Nat) : (Nat × Nat) × Nat := match s.members[i]? with
        | some m => if isQuad then ((m.subgroup, m.inSubgroup / 4), m.inSubgroup % 4) else ((m.subgroup, 0), m.inSubgroup)
        | none => ((0, 0), 0)
      let all := waiting.filterMap fun (i, other, next) => match other with
        | .collective own arguments => if own = name ∧ (place i).1 = (place first).1 then some (i, arguments, next) else none
        | .derivative own v => if own = name ∧ (place i).1 = (place first).1 then some (i, [v], next) else none
        -- Of a function that samples, the coordinates are what the derivatives are of.
        | .texture own _ arguments => if own = name ∧ (place i).1 = (place first).1 then some (i, (arguments.filterMap fun | .value v => some v | _ => none).take 1, next) else none
        | _ => none
      let values := all.map fun (i, arguments, _) => ((place i).2, arguments)
      all.foldl (init := s) fun s (i, _, next) => match request with
        | .derivative .. => match derivative name values (place i).2 with
          -- “If one of these functions is called in non-uniform control flow, then the result is an indeterminate value.”
          | .ok v => s.set i (.running (next (.value v)))
          | .error f => s.set i (.stopped (reprStr f))
        | .texture _ types _ =>
          -- “Implicit and explicit derivatives have an implicit quad execution scope.”
          let numbersOf (v : Evaluated Value) : List Dyadic := match v with
            | .ok v => (Sampling.coordinatesOf v).map (·.1)
            | .error _ => []
          let own := (waiting.find? (·.1 = i)).bind fun | (_, .texture _ _ arguments, _) => some arguments | _ => none
          match s.members[i]?, own with
          | some m, some arguments =>
            let gradients := (numbersOf (derivative "dpdx" values (place i).2), numbersOf (derivative "dpdy" values (place i).2))
            match s.shared.texture i m name types arguments (some gradients) with
            -- “An indeterminate value results if called in non-uniform control flow.”
            | .ok (shared, item) => { s with shared }.set i (.running (next (if all.length = 4 then item else match item with | .value v => .value v.unsure | item => item)))
            | .error f => s.set i (.stopped (reprStr f))
          | _, _ => s
        | _ => match together name values (place i).2 with
          | .ok (v, isDefined) =>
            let s := if isDefined then s else { s with shared := s.shared.error .noInvocation }
            s.set i (.running (next (.value v)))
          | .error f => s.set i (.stopped (reprStr f))

/-- Run all invocations until none can go on. `groups` has the numbers of the invocations of each workgroup that are left, and `pick` can name an invocation that goes on
now, for every number of a request: “WebGPU provides no guarantees about” any order (§15.3). Without one the first that can go on does. -/
def run (pick : Nat → Option Nat) (groups : List (List Nat)) : (fuel k current : Nat) → Machine → Machine
  | 0, _, _, s => s
  | fuel + 1, k, current, s =>
    let isAble (i : Nat) : Bool := (s.members[i]?).any isRunning
    let isStuck (group : List Nat) : Bool := group.any fun i => match s.members[i]? with
      | some { status := .waiting .., .. } => true
      | _ => false
    match (pick k).filter isAble with
    | some i => run pick groups fuel (k + 1) i (s.step i)
    | none =>
      if isAble current then run pick groups fuel (k + 1) current (s.step current)
      else
        -- A workgroup whose invocations are all at their end is over, and is not looked at again.
        let groups := groups.dropWhile fun group => !(group.any isAble || isStuck group)
        match groups with
        | [] => s
        | group :: _ => match group.find? isAble with
          | some i => run pick groups fuel (k + 1) i (s.step i)
          | none => run pick groups fuel (k + 1) current (s.meet group)

end Machine

end Shaders.Wgsl
