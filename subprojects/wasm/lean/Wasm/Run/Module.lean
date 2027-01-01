import Wasm.Limits.Later
import Wasm.Run.Answer

/-!
# Modules, for comparisons with engines

Modules in the binary format are decoded and validated. When they come with calls, they are instantiated one after the other, each with what the one before exports, and exports of the last one are called. The answer has what came
of each call, and what the exported memories and tables have at the end, so that an engine that did the same can be compared with it (spec 016 FR8).
-/

namespace Wasm.Run

open Protocol (Json)
open Script (Said nameOf)

/-! ## What is asked -/

/-- An argument, as `i32:5`. -/
def argument? (text : String) : Option Val := do
  let [type, digits] := text.splitOn ":" | none
  let n ← digits.toNat?
  match type with
  | "i32" => some (.CONST .I32 (BitVec.ofNat 32 n))
  | "i64" => some (.CONST .I64 (BitVec.ofNat 64 n))
  | _ => none

/-- The choices for the relaxed operators, in four ways: `i` says which. An operator with two results takes them by whether `i` is odd, but for the signs of the dot product, which go by the other half of `i`: with a sum it has both
choices. -/
def relaxed (i : Nat) : Choices :=
  let two (i : Nat) : Relaxed2 := if h : i % 2 = 0 ∨ i % 2 = 1 then ⟨i % 2, h⟩ else ⟨0, .inl rfl⟩
  let four : Relaxed4 := if h : ((i = 0 ∨ i = 1) ∨ i = 2) ∨ i = 3 then ⟨i, h⟩ else ⟨0, .inl (.inl (.inl rfl))⟩
  { Machine.Profile.deterministic.choices with
    ND := true, R_fmadd := two i, R_fmax := four, R_fmin := four, R_idot := two (i / 2), R_idot_add := two i, R_iq15mulr := two i, R_laneselect := two i, R_swizzle := two i, R_trunc_s := two i, R_trunc_u := two i }

/-- The most locals of a function in the engines. -/
def mostLocals : Nat := 50000

/-- How a request wants its modules to run. -/
structure Asked where
  features : Features := {}
  profile : Machine.Profile := { Machine.Profile.deterministic with frames := some 10000 }
  /-- Which of several results is taken, by its number, of so many. -/
  pick : (count : Nat) → Nat := Machine.first
  /-- What a module may have. -/
  allowed : Limit.Allowed := {}
  /-- Whether the code of a function is validated when it is called first. -/
  isLater : Bool := false

def Asked.of (request : Json) : Except String Asked := do
  let pages ← match request.field? "pages" with
    | none => pure none
    | some _ => some <$> request.get "pages" Json.nat?
  let choices := match request.field? "relaxed" >>= Json.nat? with
    | some i => relaxed i
    | none => Machine.Profile.deterministic.choices
  let isLast ← request.getD "last" Json.bool? false
  let allowed ← allowedOf request
  let most := match request.field? "limits" >>= (·.field? "execution") with
    | none => none
    | some _ => some allowed.execution
  return {
    features := ← featuresOf request
    profile := { choices := choices, frames := some ((allowed.execution .frames).getD 10000), most := most, pages := pages }
    pick := if isLast then (· - 1) else Machine.first
    -- Without a limit for it, a function can have as many locals as the engines take: a few bytes can ask for billions.
    allowed := { allowed with structure_ := fun d => match allowed.structure_ d with | none => if d = .locals then some mostLocals else none | n => n }
    isLater := ← request.getD "later" Json.bool? false }

/-! ## Runs -/

/-- Steps in one stretch of a call: a module that nobody wrote can go on for ever. -/
def mostStepsOfACall : Nat := 20000000

/-- A run to its end where there is no other thread: nobody is there to be woken, and a wait goes on until its time is over, if it has an end. -/
def toEnd (asked : Asked) : (stops : Nat) → Machine.Config → Machine.Store × Said
  | 0, c => (c.store, .tooLong)
  | n + 1, c => match Machine.run asked.profile asked.pick mostStepsOfACall c with
    | .step c => (c.store, .tooLong)
    | .done s o => (s, .ofOutcome o)
    | .wait a place width expected time c =>
      if (c.store.mems[a]?.map fun m => Machine.natAt m.bytes place (width / 8)) ≠ some expected then toEnd asked n (Machine.answered c [Machine.i32 1])
      else if time.isSome then toEnd asked n (Machine.answered c [Machine.i32 2])
      else (c.store, .tooLong)
    | .notify _ _ _ c => toEnd asked n (Machine.answered c [Machine.i32 0])
    | .host _ _ c => (c.store, .broken "nobody answers for the host")
    | .stuck what => (c.store, .broken s!"the machine has no rule for {what}")
    | .ask _ => (c.store, .broken "nothing to choose from")

/-- Waits and calls of `memory.atomic.notify` in one call. -/
def mostStops : Nat := 10000

/-- The export of this name is called with these values. -/
def callOne (asked : Asked) (i : Nat) (s : Machine.Store) (call : Json) : Except String (Machine.Store × Json) := do
  let name ← call.get "name" Json.str?
  let arguments ← call.get "args" Json.arr?
  let some vs := arguments.mapM fun j => j.str? >>= argument? | throw "an argument is written as `i32:5`"
  let some c := Machine.callExport s i name vs | throw s!"nothing is exported as {name} that takes these arguments"
  let (s, said) := toEnd asked mostStops c
  return (s, answer said)

/-! ## What is left -/

/-- A checksum of a memory: FNV-1a with 32 bits. -/
def checksum (bytes : ByteArray) : UInt32 := bytes.foldl (init := 2166136261) fun h b => (h ^^^ b.toUInt32) * 16777619

/-- An entry of a table, as far as JavaScript sees it. A function is seen by its index in the module that has it. -/
def entry (s : Machine.Store) : Ref → String
  | .REF_NULL_ADDR => "null"
  | .REF_FUNC_ADDR a => match s.funcs[a]? >>= fun f => s.instances[f.home]? >>= fun home => home.funcs.idxOf? a with
    | some x => s!"f{x}"
    | none => "function"
  | .REF_I31_NUM i => s!"i31:{i.toInt}"
  | .REF_EXTERN r => entry s r
  | _ => "object"

/-- What the exports of an instance have at the end: the size and the checksum of each memory, and the entries of each table. -/
def left (s : Machine.Store) (i : Nat) : List (String × Json) :=
  let exports := ((s.instances[i]?).map (·.exports)).getD []
  let memories := exports.filterMap fun e => match e.ADDR with
    | .MEM a => s.mems[a]?.map fun m => Json.arr [.num m.bytes.size, .num (checksum m.bytes).toNat]
    | _ => none
  let tables := exports.filterMap fun e => match e.ADDR with
    | .TABLE a => s.tables[a]?.map fun t => Json.arr (t.refs.toList.map fun r => .str (entry s r))
    | _ => none
  [("memories", .arr memories), ("tables", .arr tables)]

/-! ## Modules -/

/-- Whether nothing behind an instruction is reached, up to the end of its block. -/
def leaves : Instr → Bool
  | .UNREACHABLE | .BR _ | .BR_TABLE _ _ | .RETURN | .RETURN_CALL _ | .RETURN_CALL_REF _ | .RETURN_CALL_INDIRECT _ _ | .THROW _ | .THROW_REF | .RETHROW _ => true
  | _ => false

mutual
/-- Instructions without those that are never reached. -/
def reached : List Instr → List Instr
  | [] => []
  | i :: is => reachedIn i :: (match leaves i with | true => [] | false => reached is)
termination_by structural is => is

def reachedIn : Instr → Instr
  | .BLOCK bt is => .BLOCK bt (reached is)
  | .LOOP bt is => .LOOP bt (reached is)
  | .IF_ELSE bt is_1 is_2 => .IF_ELSE bt (reached is_1) (reached is_2)
  | .TRY_TABLE bt cs is => .TRY_TABLE bt cs (reached is)
  | .TRY bt is cs => .TRY bt (reached is) (reachedOf cs)
  | .TRY_DELEGATE bt is l => .TRY_DELEGATE bt (reached is) l
  | i => i
termination_by structural i => i

def reachedOf : List Clause → List Clause
  | [] => []
  | c :: cs => reachedOfOne c :: reachedOf cs
termination_by structural cs => cs

def reachedOfOne : Clause → Clause
  | .CATCH x is => .CATCH x (reached is)
  | .CATCH_ALL is => .CATCH_ALL (reached is)
termination_by structural c => c
end

/-- Whether a module that is not valid is so only in code that is never reached: without that code it is valid. An engine may not look at the types there (`wasm/unreachable-code-that-is-not-valid` of the disagreements). -/
def isWrongOnlyUnreached (f : Features) (m : Module) : Bool :=
  (validate { m with funcs := m.funcs.map fun one => { one with expr := reached one.expr } } f).toBool

mutual
/-- Whether some instructions have a label that not every engine takes (`wasm/labels-of-legacy-exceptions` of the disagreements): a `delegate` to something else than the body of a `try` or of the function, a `delegate` that is never
reached, or a `rethrow` in a block that is never reached. `bodies` says of each label whether it is that of such a body, and `isIn` whether the block around is reached. -/
def oddLabels (bodies : List Bool) (isIn : Bool) : (isHere : Bool) → List Instr → Bool
  | _, [] => false
  | isHere, i :: is => oddLabel bodies isIn isHere i || oddLabels bodies isIn (isHere && !leaves i) is
termination_by structural _ is => is

def oddLabel (bodies : List Bool) (isIn isHere : Bool) : Instr → Bool
  | .BLOCK _ is | .LOOP _ is | .TRY_TABLE _ _ is => oddLabels (false :: bodies) isHere isHere is
  | .IF_ELSE _ is_1 is_2 => oddLabels (false :: bodies) isHere isHere is_1 || oddLabels (false :: bodies) isHere isHere is_2
  | .TRY _ is cs => oddLabels (true :: bodies) isHere isHere is || oddLabelsOf (false :: bodies) isHere cs
  | .TRY_DELEGATE _ is l => !isHere || !(bodies[l.toNat]?.getD true) || oddLabels (true :: bodies) isHere isHere is
  | .RETHROW _ => !isIn
  | _ => false
termination_by structural i => i

def oddLabelsOf (bodies : List Bool) (isHere : Bool) : List Clause → Bool
  | [] => false
  | c :: cs => oddLabelsOfOne bodies isHere c || oddLabelsOf bodies isHere cs
termination_by structural cs => cs

def oddLabelsOfOne (bodies : List Bool) (isHere : Bool) : Clause → Bool
  | .CATCH _ is | .CATCH_ALL is => oddLabels bodies isHere isHere is
termination_by structural c => c
end

def Module.hasOddLabels (m : Module) : Bool := m.funcs.any fun one => oddLabels [true] true true one.expr

/-- An answer that also says this, if it is so. -/
def also (name : String) (isSo : Bool) (said : Json) : Json := match said, isSo with
  | .obj parts, true => .obj (parts ++ [(name, .bool true)])
  | said, _ => said

/-- The valid module that some bytes are, or what is wrong with them. Where functions are validated later it is the one that runs then. -/
def validModule (asked : Asked) (bytes : ByteArray) : Except Json Module := do
  let f := asked.features
  let m ← (Limit.decode asked.allowed bytes f).mapError (answerRefused answerBytes)
  let wrong (why : Validation.Invalid) : Json := also "unreached" (isWrongOnlyUnreached f m) (answer (.invalid why))
  if asked.isLater then return (← (validateLater m f).mapError wrong).1
  let _ ← (validate m f).mapError wrong
  return m

/-- What the instance `i` has for each import, by its second name. -/
def importsFrom (s : Machine.Store) (i? : Option Nat) (m : Module) : Option (List ExternAddr) := m.imports.mapM fun x => do
  ((← s.instances[← i?]?).exports.find? (·.NAME == x.name_2)).map (·.ADDR)

/-- Each module gets an instance, with what the one before it exports. The last one is the answer, or what there was instead. -/
def instances (asked : Asked) : (s : Machine.Store) → (last : Option Nat) → List Module → Except Json (Machine.Store × Option Nat)
  | s, last, [] => .ok (s, last)
  | s, last, m :: ms => match importsFrom s last m with
    | none => .error (answer (.unlinkable .missing))
    | some imports => match Machine.instantiate asked.profile s m imports with
      | .error (.stuck what) => .error (answer (.broken what))
      | .error why => .error (answer (.unlinkable why))
      | .ok (i, c) => match toEnd asked mostStops c with
        | (s, .values _) => instances asked s (some i) ms
        | (_, said) => .error (.obj [("start", answer said)])

/-- What comes of some modules, and of calls of what the last one exports if there are any. -/
def ofModules (request : Json) : Except String Json := do
  let asked ← Asked.of request
  let some bytes := (← request.get "modules" Json.arr?).mapM Json.hex? | throw "a module is written in hexadecimal digits"
  match bytes.mapM (validModule asked) with
  | .error why => return why
  | .ok ms =>
    let said ← match request.field? "calls" >>= Json.arr? with
      | none => pure (answer .done)
      | some calls => match instances asked {} none ms with
        | .error why => pure why
        | .ok (_, none) => throw "there is no module"
        | .ok (s, some i) =>
          let (s, parts) ← calls.foldlM (init := (s, #[])) fun (s, parts) call => do let (s, j) ← callOne asked i s call; pure (s, parts.push j)
          pure (.obj (("calls", .arr parts.toList) :: left s i))
    return also "labels" (ms.any Module.hasOddLabels) said

end Wasm.Run
