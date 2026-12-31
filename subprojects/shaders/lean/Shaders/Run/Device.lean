import Protocol.Batch
import Shaders.Render.Draw
import Shaders.Wgsl.Check.Program

/-!
# A device for the tests of WebGPU's conformance suite

The tests of the suite are programs that speak to a GPU (spec 067 FR15). What they make on it is kept here by its number: modules, the stages of pipelines, buffers, textures and samplers. Each request
does one thing to them. The interface itself, with its objects, its errors and its limits, is spec 026's; until that is there a script stands for it (`crates/shaders-tests`), which asks for what is below.

Of a number that can be several, a test reads one: that which the run goes on with, or the least or the greatest one that is allowed.
-/

namespace Shaders.Run

open Protocol (Json)
open Shaders.Wgsl Shaders.Render Raster.Real

/-- What a device has. -/
structure Device where
  support : Support := {}
  modules : Std.HashMap Nat Checked := {}
  stages : Std.HashMap Nat ShaderStage := {}
  buffers : Std.HashMap Nat Buffer := {}

/-- Which of the numbers that a result can be is read. -/
inductive Pick where
  | taken
  | least
  | greatest
deriving DecidableEq, Repr

def Pick.of? : String → Option Pick
  | "taken" => some .taken
  | "least" => some .least
  | "greatest" => some .greatest
  | _ => none

/-- A scalar with one of the values that it can have. -/
def Pick.from (p : Pick) : Approx → Approx
  | .int n low high => .ofInt (match p with | .taken => n | .least => low | .greatest => high)
  | .float x (some i) _ => match p with
    | .taken => .float x (some i) none
    | .least => .ofFloat i.low
    | .greatest => .ofFloat i.high
  | x => x

/-- The bytes of a part of a buffer. -/
def bytesOf (p : Pick) (b : Buffer) (offset size : Nat) : ByteArray :=
  let b : Buffer := if p = .taken then b else b.map fun
    | .first s x => .first s (p.from x)
    | .half x => .half (p.from x)
    | cell => cell
  (List.range size).foldl (init := ByteArray.emptyWithCapacity size) fun out i =>
    let n := (b.bitsAt ((offset + i) / 2)).value
    out.push (UInt8.ofNat (if (offset + i) % 2 = 0 then n else n >>> 8))

/-- Write bytes into a buffer. -/
def writeBytes (b : Buffer) (offset : Nat) (bytes : ByteArray) : Buffer :=
  let first := offset / 2
  let last := (offset + bytes.size + 1) / 2
  (List.range (last - first)).foldl (init := b) fun b i =>
    let at_ (place : Nat) : Option Nat := if place < offset then none else (bytes[place - offset]?).map (·.toNat)
    let old := (b.bitsAt (first + i)).value
    let low := (at_ (2 * (first + i))).getD (old % 256)
    let high := (at_ (2 * (first + i) + 1)).getD (old / 256)
    b.setBits (first + i) (low + 256 * high)

/-! ## What is refused -/

/-- Why something is refused, as Lean writes it, and where. `isChoice`: another implementation can take it, for the text allows other numbers there. -/
def refused (what : String) (place : Nat := 0) (isChoice : Bool := false) : Json :=
  .obj ([("refused", .str (what.replace "Shaders.Wgsl." "")), ("place", .num place)] ++ if isChoice then [("isChoice", .bool true)] else [])

def placeOf : SyntaxError → Nat
  | .nullCodePoint n | .openComment n | .noToken n | .unexpected n _ | .reserved n _ | .underscores n _ => n
  | .unfinished | .broken => 0

/-- Create a module, and what is said of it: the diagnostics that are no errors, by their severity, and the places where another implementation can refuse it, for the text allows other numbers there. -/
def makeModule (d : Device) (id : Nat) (code : String) : Json × Device := match createModule code d.support with
  | .ok m =>
    let warnings := m.unknownRules.map fun (_, name) => ("warning", s!"the rule {name} is not known")
    let messages := m.diagnostics.map (fun x => (x.severity.name, reprStr x.trigger.rule)) ++ warnings
    (.obj [("taken", .bool true), ("choices", .arr (m.program.unsure.map fun (place : Nat) => .num place)), ("messages", .arr (messages.map fun (severity, text) => .arr [.str severity, .str text]))], { d with modules := d.modules.insert id m })
  -- This says something of our parser, and nothing of the module.
  | .error (.syntax .broken) => (Protocol.unsupported "the parser has lost its way in the module", d)
  | .error (.syntax e) => (refused (reprStr e) (placeOf e), d)
  | .error (.rejected ⟨_, .unsupported what, _⟩) | .error (.rejected ⟨_, .fault (.unsupported what), _⟩) => (Protocol.unsupported what, d)
  | .error (.rejected ⟨place, why, isChoice⟩) => (refused (reprStr why) place isChoice, d)

/-- WebGPU §3.12: “To convert an IDL value idlValue of type double or float to WGSL type T, possibly throwing a TypeError”. The number is exact. -/
def toWgslType (s : Scalar) (x : Dyadic) : Option Value :=
  let within (low high : Int) : Option Value :=
    -- `[EnforceRange]`: the number without its fraction, which has to be one of the type.
    let n := truncate x
    if low ≤ n ∧ n ≤ high then some (.scalar s (.ofInt n)) else none
  -- “converting v to an IDL value of type float”: the nearest one, and an error beyond them.
  let toFloat : Option Dyadic :=
    let n := binary32.nearest x
    if Raster.Real.abs n ≤ binary32.greatest then some n else none
  match s with
  | .bool => some (.scalar .bool (.ofBool (x ≠ 0)))
  | .i32 | .u32 => within s.range.1 s.range.2
  | .f32 => toFloat.map fun n => .scalar .f32 (.ofFloat n)
  -- “Return f16(wgslF32)”.
  | .f16 => toFloat.bind fun n => (convertScalar false .f32 .f16 (.ofFloat n)).toOption.map (.scalar .f16)
  | _ => none

/-- WebGPU §10.1.2: the constants of a stage. “key must equal the pipeline-overridable constant identifier string of some pipeline-overridable constant defined in the shader module”, and “Converting the IDL value
value to WGSL type T must not throw a TypeError.” -/
def constantsOf (p : Program) (all : List (String × Dyadic)) : Except String (List (String × Value)) := all.mapM fun (key, x) => do
  let some o := p.overrides.find? fun o => key = (match o.id with | some id => toString id | none => o.name) | throw s!"no override is called {key}"
  let .scalar s := o.type | throw s!"the type of {key}"
  let some v := toWgslType s x | throw s!"{key} is no number of its type"
  return (key, v)

/-- “get the entry point”: that with the name, or the only one of the stage. -/
def entryOf (p : Program) (stage : Stage) (name : Option String) : Option String := match name with
  | some name => some name
  | none => match p.functions.filter (·.stage = some stage) with
    | [f] => some f.name
    | _ => none

/-- Create a stage of a pipeline. -/
def makeStage (d : Device) (stage : Stage) (module : Nat) (entry : Option String) (constants : List (String × Dyadic)) : Except Json ShaderStage := do
  -- A pipeline with a module that is none is an error too.
  let some m := d.modules[module]? | throw (refused "the module is invalid")
  let some name := entryOf m.program stage entry | throw (refused "no entry point")
  let constants ← (constantsOf m.program constants).mapError refused
  match createStage m.program name constants with
  | .ok made => if made.stage = stage then return made else throw (refused "an entry point of another stage")
  | .error (.fault (.unsupported what)) => throw (Protocol.unsupported what)
  | .error why => throw (refused (reprStr why))

end Shaders.Run
