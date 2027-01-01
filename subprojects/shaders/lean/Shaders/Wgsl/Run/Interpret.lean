import Shaders.Wgsl.Pure
import Shaders.Wgsl.Run.Task
import Shaders.Wgsl.Term

/-!
# Running a function

WGSL §8, §9 and §11.2: what expressions, statements and calls do, for one invocation. “The order of evaluation for operands of an expression is left-to-right in
WGSL.” (§15.1) What needs memory or invocations that are not its own is asked for (`Request`).
-/

namespace Shaders.Wgsl

/-- What an invocation can read and nobody changes. -/
structure World where
  types : Types
  /-- How many bytes each buffer has, and each variable of a workgroup. -/
  sizes : String → Nat
  /-- §9.4.3: more iterations of one loop than this are taken for “an unbounded number”. -/
  mostIterations : Nat := 1000000
  language : Language := {}

/-- How control flow goes on after a statement. -/
inductive Flow where
  | next
  | «break»
  | «continue»
  | «return» (value : Option Item)
deriving Inhabited

/-- What a call of a user-defined function does. -/
abbrev CallFunction := String → List Item → Run (Option Item)

/-! ## Memory (§6.5) -/

/-- “an indeterminate value of the expression’s static type” (§8.2), whose value that is taken is the zero value. -/
def indeterminate (Γ : Types) (t : Ty) : Value :=
  let members (name : String) : Option (List (String × Ty)) := (Γ.structure? name).map fun s => s.members.map fun m => (m.name, m.type)
  ((Value.zeroWith members (Γ.depthOf t) t).getD (.array [])).unsure

/-- Read the memory that a reference is to. §6.5.7, of an invalid one: “Loads from an invalid reference may return one of: when the originating variable is a uniform
buffer or a storage buffer, the value from any memory location(s) of the WebGPU GPUBuffer bound to the originating variable”. -/
def loadFrom (w : World) (r : Reference) (t : Ty) : Run Value := do
  if !r.isValid then
    Run.error .outOfBounds
    return indeterminate w.types t
  let own ← match r.base with
    | .«local» n => pure (((← get).locals[n]?).bind (Value.follow r.path))
    | .«private» name => pure (((← get).privates[name]?).bind (Value.follow r.path))
    | .shared _ => match ← Run.ask (.load r t) with
      | .value v => pure (some v)
      | _ => pure none
  match own with
  | none => Run.stop "a load from this reference"
  | some v => return if r.isSure then v else v.unsure

/-- Write to the memory that a reference is to. §6.5.7: “Stores to an invalid reference may do one of: when the originating variable is a storage buffer, store the value to
any memory location(s) of the WebGPU GPUBuffer bound to the originating variable; when the originating variable is not a storage buffer, store the value to any
memory locations(s) in the originating variable; not be executed.” It is not executed here, and what the variable has is not sure any more. -/
def storeTo (w : World) (r : Reference) (t : Ty) (v : Value) : Run Unit := do
  let _ := w
  let v := v.settled
  if !r.isValid then Run.error .outOfBounds
  -- What other places could have been written is not marked, so this is no run whose results have bounds.
  if !r.isSure then modify fun s => { s with isUnsure := true }
  let change (old : Value) : Value :=
    if !r.isValid then old.unsure
    else
      let new := (Value.replace r.path v old).getD old
      if r.isSure then new else new.unsure
  match r.base with
  | .«local» n => modify fun s => { s with locals := s.locals.modify n change }
  | .«private» name => modify fun s => { s with privates := s.privates.modify name change }
  | .shared _ =>
    -- “No write accesses (see also § 14.5.1 Memory Operation) will be performed on the storage or handle address spaces.”, of a helper invocation.
    if r.isValid ∧ !(← get).writesNothing then
      let _ ← Run.ask (.store r t v)

/-- A reference to a part of what another one is to. The way and the bytes are both kept, for only one of them is used. -/
def Reference.part (r : Reference) (step : Step) (offset : Nat) (isInside : Bool) : Reference :=
  { r with path := r.path ++ [step], offset := r.offset + offset, bytes := r.bytes - offset, isValid := r.isValid && isInside }

/-- The type that a reference or a pointer is to. -/
def Ty.store? : Ty → Option Ty
  | .ref _ t _ | .ptr _ t _ => some t
  | .swizzle _ s n _ => some (.vec n s)
  | _ => none

/-- How many elements a runtime-sized array has in a number of bytes (§13.3.4): “truncate((EBBS − array_offset) ÷ array_stride)”. -/
def runtimeCount (Γ : Types) (of : Ty) (bytes : Nat) : Nat := match Γ.strideOf of with
  | some stride => bytes / max stride 1
  | none => 0

/-- `e[i]` for memory: “If i is outside the range [0,N-1]: […] Otherwise, the expression evaluates to an invalid memory reference.” -/
def Reference.index (Γ : Types) (r : Reference) (store : Ty) (i low high : Int) : Reference :=
  let isInside (count : Nat) : Bool := 0 ≤ i ∧ i < count
  let r := { r with isSure := r.isSure && low = high }
  let n := i.toNat
  match store with
  | .vec (.is count) (.is s) =>
    -- Of a swizzle view: “If i is in [0, K), the expression is the reference (*p)[ Idx_i ]”.
    match r.indices with
    | some indices =>
      { r.part (.at (indices.getD n 0)) (indices.getD n 0 * s.size) (isInside indices.length) with indices := none, vector := some (r.offset, count * s.size) }
    | none => { r.part (.at n) (n * s.size) (isInside count) with vector := some (r.offset, count * s.size) }
  | .mat (.is count) (.is rows) (.is s) => r.part (.at n) (n * Γ.columnStride rows s) (isInside count)
  | .array of (some (.is count)) => r.part (.at n) (n * (Γ.strideOf of).getD 0) (isInside count)
  | .array of none => r.part (.at n) (n * (Γ.strideOf of).getD 0) (isInside (runtimeCount Γ of r.bytes))
  | _ => { r with isValid := false }

/-- `e.x` for memory. What `frexp`, `modf` and `atomicCompareExchangeWeak` return is a structure too, which only lies in memory that an invocation has for itself. -/
def Reference.member (Γ : Types) (r : Reference) (store : Ty) (name : String) : Reference := match store with
  | .struct struct => match Γ.memberOffset struct name with
    | some (offset, _) => r.part (.member name) offset true
    | none => { r with isValid := false }
  | .parts .. | .exchanged _ => r.part (.member name) 0 true
  | _ => { r with isValid := false }

/-! ## Expressions (§8) -/

/-- The value of an item, where one has to be. -/
def Item.toValue : Item → Run Value
  | .value v => pure v
  | _ => Run.stop "a value"

/-- The integer of a value, with its bounds. -/
def Value.toRange? : Value → Option (Int × Int × Int)
  | .scalar _ (.int n low high) => some (n, low, high)
  | _ => none

/-- The truth value of a condition, and whether it could not have been the other one. -/
def truth (v : Value) : Run (Bool × Bool) := match v with
  | .scalar _ (.bool b isSure) => pure (b, isSure)
  | _ => Run.stop "a condition"

/-- One of two values. -/
def Item.join : Item → Item → Option Item
  | .value a, .value b => some (.value (a.join b))
  | _, _ => none

/-- How control flow goes on after one of two ways, if it is the same. -/
def Flow.join : Flow → Flow → Option Flow
  | .next, .next => some .next
  | .«break», .«break» => some .«break»
  | .«continue», .«continue» => some .«continue»
  | .«return» none, .«return» none => some (.«return» none)
  | .«return» (some a), .«return» (some b) => (a.join b).map fun v => .«return» (some v)
  | _, _ => none

/-- `bufferView` and `bufferArrayView` (§17.14): “the resulting memory locations associated with the result are in the range [offset, bufferLength(p)) with the store type
T.” “A value of offset & ~(RequiredAlignOf(T, AS) - 1) will be used for offset.” “An invalid pointer is returned if MinTypeSize(T) + offset > bufferLength(p).” -/
def viewOf (Γ : Types) (space : AddressSpace) (t : Ty) (p : Reference) (offset : Int) (size : Option Int) : Reference :=
  let align := max ((Γ.requiredAlign space t).getD 1) 1
  let start := offset.toNat / align * align
  let bytes := match size with
    | none => p.bytes - start
    -- “A value of roundDown(StrideOf(array<E>), size - ArrayOffset(T)) + ArrayOffset(T) will be used for size.”
    | some size => match arrayAtEnd Γ t with
      | some (at_, of) => let stride := max ((Γ.strideOf of).getD 1) 1; (size.toNat - at_) / stride * stride + at_
      | none => size.toNat
  -- Of an offset or a size below 0: “Otherwise, an indeterminate value for I may be used.”
  let isSure := p.isSure && 0 ≤ offset && size.all (0 ≤ ·)
  { p with offset := p.offset + start, bytes, isSure, isValid := p.isValid && start + bytes ≤ p.bytes && leastSize Γ t ≤ bytes }

/-- The value of a built-in function for values that an invocation has, or what it asks for. -/
def runBuiltin (w : World) (name : String) (template : List TemplateArgument) (types : List (Option Ty)) (arguments : List Item) (result : Option Ty) :
    Run (Option Item) := do
  let Γ := w.types
  match name, arguments with
  | "arrayLength", [.reference p] => match types with
    | some (.ptr _ (.array of none) _) :: _ =>
      let n : Int := runtimeCount Γ of p.bytes
      return some (.value (.scalar .u32 (.ofInt n)))
    | _ => Run.stop name
  -- “Returns the minimum size of the buffer pointed to by p encountered during the interprocedural analysis, or the size of the WebGPU GPUBuffer if only
  -- runtime-sized buffers were encountered.”
  | "bufferLength", [.reference p] => return some (.value (.scalar .u32 (.ofInt p.bytes)))
  | "bufferView", [.reference p, .value offset] | "bufferArrayView", [.reference p, .value offset, .value _] =>
    let size := match arguments with
      | [_, _, .value size] => size.toRange?.map (·.1)
      | _ => none
    match template, types, offset.toRange? with
    | [.type t], some (.ptr (.is space) _ _) :: _, some (offset, _, _) => return some (.reference (viewOf Γ space t p offset size))
    | _, _, _ => Run.stop name
  | "storageBarrier", _ | "textureBarrier", _ | "workgroupBarrier", _ => do let _ ← Run.ask (.barrier name); return none
  | "workgroupUniformLoad", [.reference p] => match result with
    | some t => return some (← Run.ask (.uniformLoad p t))
    | none => Run.stop name
  | _, .reference p :: rest =>
    if name.startsWith "atomic" then
      let type := match types with
        | some (.ptr _ (.atomic t) _) :: _ => t
        | _ => .scalar .u32
      let values ← rest.mapM Item.toValue
      if !p.isValid then Run.error .outOfBounds
      if !p.isSure then modify fun s => { s with isUnsure := true }
      -- “Atomic built-in functions will return indeterminate results.”, of a helper invocation.
      if !p.isValid ∨ (← get).writesNothing then return result.map fun t => .value (indeterminate Γ t)
      let answer ← Run.ask (.atomic name p type values)
      return result.map fun _ => answer
    else Run.stop s!"the function {name}"
  | _, _ =>
    if name.startsWith "texture" then
      if name = "textureStore" ∧ (← get).writesNothing then return none
      -- “No write accesses (see also § 14.5.1 Memory Operation) will be performed on the storage or handle address spaces.”, of a helper invocation.
      let answer ← Run.ask (.texture name types arguments)
      return result.map fun _ => answer
    else
      let values ← arguments.mapM Item.toValue
      if name.startsWith "dpd" ∨ name.startsWith "fwidth" then match values with
        | [v] => return some (← Run.ask (.derivative name v))
        | _ => Run.stop name
      else if name.startsWith "subgroup" ∨ name.startsWith "quad" then return some (← Run.ask (.collective name values))
      else match result with
        | some t => match w.language.call name t values with
          | some v => return some (.value (← Run.ofEvaluated v))
          | none =>
            -- A texture or a sampler that is known by a number, as those of another language can be.
            if name.startsWith "handle " then match values with
              | [.scalar _ (.int n _ _)] => return some (.handle s!"{name.drop 7} {n}")
              | _ => Run.stop name
            else return some (.value (← Run.ofEvaluated (callBuiltin { isEarly := false, profile := w.types.features.profile } name t values)))
        | none => Run.stop s!"the function {name}"

/-- A call, whose arguments are known. -/
def callOf (w : World) (callee : Callee) (types : List (Option Ty)) (arguments : List Item) (call : CallFunction) (result : Option Ty) :
    Run (Option Item) := do
  match callee, result with
  | .function name, _ => call name arguments
  | .builtin name template, _ => runBuiltin w name template types arguments result
  | .struct name, _ => match w.types.structure? name with
    | some s => return some (.value (.struct ((s.members.map (·.name)).zip (← arguments.mapM Item.toValue))))
    | none => Run.stop name
  | .zero t, _ =>
    let members (name : String) : Option (List (String × Ty)) := (w.types.structure? name).map fun s => s.members.map fun m => (m.name, m.type)
    match Value.zeroWith members (w.types.depthOf t) t with
    | some v => return some (.value v)
    | none => Run.stop "a zero value"

mutual
/-- What an expression is. -/
def eval (w : World) (call : CallFunction) : Term → Run Item
  | .constant _ v => return .value v
  -- They are put in when a pipeline is created.
  | .override name _ => Run.stop s!"the override {name}"
  | .variable (.«local» n) _ => do
    let some instance_ := (← get).instances[n]? | Run.stop "a variable"
    return .reference { base := .«local» instance_ }
  | .variable (.global name) t => match t with
    | .ref (.is .handle) _ _ => return .handle name
    | .ref (.is .«private») _ _ => return .reference { base := .«private» name }
    -- “The size of the originating variable” (§17.14) is that of its type, if this has one, also where more is bound to it.
    | .ref _ (.buffer (some (.is n))) _ => return .reference { base := .shared name, bytes := min (w.sizes name) n }
    | _ => return .reference { base := .shared name, bytes := w.sizes name }
  | .value n _ => do
    let some item := (← get).names[n]? | Run.stop "a name"
    return item
  | .load e t => do
    match ← eval w call e with
    | .reference r => match r.indices with
      | none => return .value (← loadFrom w r t)
      -- “Read vector u from memory referenced by p.”, “v[i] = u[Idx_i]”
      | some indices =>
        let store := (e.type?.bind Ty.store?).getD t
        return .value (swizzleRead indices (← loadFrom w { r with indices := none } store))
    | item => return item
  | .convert e t => do match ← eval w call e with
    -- §6.1.2: “Convert a fixed-size buffer pointer argument to a smaller sized pointer parameter.” §17.14: “The size will be the minimum of: The size of the originating
    -- variable, or The minimum fixed-size buffer encountered as a formal parameter in the call stack.”
    | .reference r => return .reference (match t with
        | .ptr _ (.buffer (some (.is n))) _ => { r with bytes := min r.bytes n }
        | _ => r)
    | item => return .value (← Run.ofEvaluated (Value.convert false t (← item.toValue)))
  | .unary operator e _ => do
    let v ← (← eval w call e).toValue
    return .value (← Run.ofEvaluated (evaluate { isEarly := false } (if operator = "-" then "neg" else operator) [v]))
  | .binary operator a b _ => do
    let first ← (← eval w call a).toValue
    -- “Short-circuiting "or". Yields true if either e1 or e2 are true; evaluates e2 only if e1 is false.” “Short-circuiting "and". Yields true if both e1 and e2 are
    -- true; evaluates e2 only if e1 is true.”
    if operator = "&&" ∨ operator = "||" then
      let (holds, isSure) ← truth first
      -- If the first one could have been otherwise, the result is one of what both ways give.
      Run.either (holds = (operator = "||")) isSure (pure (.value (.scalar .bool (.ofBool (operator = "||"))))) (eval w call b) Item.join
    else
      let second ← (← eval w call b).toValue
      return .value (← Run.ofEvaluated (evaluate { isEarly := false } operator [first, second]))
  | .component e i t => do
    match ← eval w call e with
    | .reference r =>
      let store := (e.type?.bind Ty.store?).getD t
      return .reference (r.index w.types store i i i)
    | .value v => return .value (← Run.ofEvaluated (v.at i))
    | item => return item
  | .swizzle e indices _ => do
    match ← eval w call e with
    -- “Applying a multi-letter swizzle name to a swizzle view.” takes the components that this one has.
    | .reference r => return .reference { r with indices := some (match r.indices with
        | none => indices
        | some own => indices.map fun i => own.getD i 0) }
    | .value v => return .value (← Run.ofEvaluated (v.select indices))
    | item => return item
  | .member e name t => do
    match ← eval w call e with
    | .reference r =>
      let store := (e.type?.bind Ty.store?).getD t
      return .reference (r.member w.types store name)
    | .value v => return .value (← Run.ofEvaluated (v.member name))
    | item => return item
  | .index e i t => do
    let base ← eval w call e
    let some (n, low, high) := (← (← eval w call i).toValue).toRange? | Run.stop "an index"
    match base with
    | .reference r =>
      let store := (e.type?.bind Ty.store?).getD t
      return .reference (r.index w.types store n low high)
    | .value v => match v.elements[n.toNat]? with
      -- “Otherwise an indeterminate value for T may be returned.”
      | some part => return .value (if 0 ≤ n ∧ low = high then part else if n < 0 then indeterminate w.types t else part.unsure)
      | none => return .value (indeterminate w.types t)
    | item => return item
  -- “Result is the pointer value corresponding to the same memory view as the reference value r.” “Result is the reference value corresponding to the same memory view as the
  -- pointer value p.”
  | .address e _ | .content e _ => eval w call e
  | .call _ callee arguments t => do
    match ← callOf w callee (arguments.map (·.type?)) (← evalAll w call arguments) call t with
    | some item => return item
    | none => return .value (.array [])

def evalAll (w : World) (call : CallFunction) : List Term → Run (List Item)
  | [] => return []
  | e :: rest => return (← eval w call e) :: (← evalAll w call rest)
end

/-! ## Statements (§9) -/

/-- Assign to a reference or to a swizzle view (§9.2.1, §9.2.2): “Read the memory referenced by p, yielding vector old_contents with type vecN<S>. Perform
SwizzleViewWrite(p, IndexList, old_contents, update)”. -/
def assignTo (w : World) (left : Term) (target : Item) (v : Value) : Run Unit := do
  let some store := left.type?.bind Ty.store? | Run.stop "an assignment"
  match target with
  | .reference r => match r.indices with
    | none => storeTo w r store v
    | some indices =>
      let whole := { r with indices := none }
      let old ← loadFrom w whole store
      storeTo w whole store (swizzleWrite indices old v)
  | _ => Run.stop "an assignment"

/-- What a reference or a swizzle view has. -/
def readOf (w : World) (left : Term) (target : Item) : Run Value := do
  let some store := left.type?.bind Ty.store? | Run.stop "a load"
  match target with
  | .reference r => match r.indices with
    | none => loadFrom w r store
    | some indices => return swizzleRead indices (← loadFrom w { r with indices := none } store)
  | _ => Run.stop "a load"

/-- A loop: “A loop statement repeatedly executes a loop body”, with the `continuing` at the end of each iteration, and the condition of its `break if`. -/
def iterate (body continuing : Run Flow) (breakIf : Run Bool) : (most : Nat) → Run Flow
  | 0 => do Run.error .tooManyIterations; return .next
  | n + 1 => do
    match ← body with
    | .«break» => return .next
    | .«return» v => return .«return» v
    | .next | .«continue» =>
      let _ ← continuing
      if ← breakIf then return .next
      iterate body continuing breakIf n

mutual
def run (w : World) (call : CallFunction) : Command → Run Flow
  -- “The zero value of the store type, if the variable declaration did not specify an initializer. Otherwise it is the result of evaluating the concretized initializer
  -- expression at that point in program execution.”
  | .declare n t e => do
    let v ← match e with
      | some e => (← eval w call e).toValue
      | none => match ← callOf w (.zero t) [] [] call (some t) with
        | some item => item.toValue
        | none => Run.stop "a zero value"
    modify fun s => { s with locals := s.locals.insert s.next v.settled, instances := s.instances.insert n s.next, next := s.next + 1 }
    return .next
  | .bind n e => do
    let item ← eval w call e
    modify fun s => { s with names := s.names.insert n item.settled }
    return .next
  -- “Evaluates r, then evaluates e, then writes the value computed for e into the memory locations referenced by r.”
  | .assign left right => do
    let target ← eval w call left
    assignTo w left target (← (← eval w call right).toValue)
    return .next
  -- “Evaluate &e1, yielding pointer p. Read the memory referenced by p, yielding value old_contents. […] Evaluate e2. Compute update by performing the specified binary
  -- operation on old_contents and e2. Write update to memory through pointer p.”
  | .update left operator right _ => do
    let target ← eval w call left
    let old ← readOf w left target
    let v ← (← eval w call right).toValue
    assignTo w left target (← Run.ofEvaluated (evaluate { isEarly := false } operator [old, v]))
    return .next
  | .phony e | .call e => do let _ ← eval w call e; return .next
  | .«if» condition yes no => do
    let (holds, isSure) ← truth (← (← eval w call condition).toValue)
    Run.either holds isSure (runAll w call yes) (runAll w call no) Flow.join
  -- “If the selector value equals the value of an expression in a case_selector list, then control is transferred to the body of that case clause. If the selector value does
  -- not equal any of the case selector values, then control is transferred to the body of the default clause.”
  | .switch selector cases => do
    let some (n, low, high) := (← (← eval w call selector).toValue).toRange? | Run.stop "a selector"
    if low ≠ high then modify fun s => { s with isUnsure := true }
    let bodies := runCases w call cases
    let chosen := (bodies.find? fun (selectors, _) => selectors.contains (some n)).or (bodies.find? fun (selectors, _) => selectors.contains none)
    match chosen with
    | none => return .next
    | some (_, body) => match ← body with
      -- “A break statement transfers control to immediately after the body of the nearest-enclosing loop or switch statement”.
      | .«break» => return .next
      | flow => return flow
  | .loop body continuing breakIf =>
    let condition : Run Bool := match breakIf with
      | none => pure false
      | some e => do
        let (holds, isSure) ← truth (← (← eval w call e).toValue)
        if !isSure then modify fun s => { s with isUnsure := true }
        return holds
    iterate (runAll w call body) (runAll w call continuing) condition w.mostIterations
  | .block body => runAll w call body
  | .«break» => return .«break»
  | .«continue» => return .«continue»
  | .«return» none => return .«return» none
  | .«return» (some e) => do return .«return» (some (← eval w call e).settled)
  -- “A discard statement converts the invocation into a helper invocation and throws away the fragment output.”
  | .discard => do modify fun s => { s with isHelper := true }; return .next

def runAll (w : World) (call : CallFunction) : List Command → Run Flow
  | [] => return .next
  | c :: rest => do
    match ← run w call c with
    | .next => runAll w call rest
    | flow => return flow

def runCases (w : World) (call : CallFunction) : List Case → List (List (Option Int) × Run Flow)
  | [] => []
  | .mk selectors body :: rest => (selectors, runAll w call body) :: runCases w call rest
end

/-! ## Functions (§11.2) -/

/-- Call a function: “Values for the formal parameters of the called function are determined by matching the function call argument values by position.” The functions are in
an order in which each comes before those that it calls. -/
def callFunction (w : World) : List Routine → CallFunction
  | [], name, _ => Run.stop s!"the function {name}"
  | f :: rest, name, arguments =>
    if f.name ≠ name then callFunction w rest name arguments
    else do
      -- “Execution of the calling function is suspended. All function scope variables and constants maintain their current values.”
      let caller ← get
      let names := (f.parameters.zip arguments).foldl (fun names (p, item) => names.insert p.number item.settled) ({} : Std.HashMap Nat Item)
      set { caller with names, instances := {} }
      let flow ← runAll w (callFunction w rest) f.body
      modify fun s => { s with names := caller.names, instances := caller.instances }
      return match flow with
        | .«return» v => v
        | _ => none

end Shaders.Wgsl
