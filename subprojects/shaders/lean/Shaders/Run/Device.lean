import Shaders.Render.Same
import Protocol.Batch
import Shaders.Once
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

/-- The text of a module, and what the device has for which it is checked. What becomes of it hangs on nothing else. -/
structure ModuleOf where
  code : String
  support : Support
deriving DecidableEq, Hashable

def ModuleOf.made (m : ModuleOf) : Except ModuleError Checked := createModule m.code m.support

/-- A stage of a pipeline, by its module, the name of its entry point and its constants (WebGPU §10.1.2). -/
structure StageOf where
  module : Marked ModuleOf
  stage : Stage
  entry : Option String
  constants : List (String × Dyadic)
deriving DecidableEq, Hashable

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
  let first := offset / 2
  -- Two bytes of each cell, and of the first and the last one what belongs to the part.
  let all := Nat.fold ((offset + size + 1) / 2 - first) (init := ByteArray.emptyWithCapacity (size + 2)) fun i _ out =>
    let n := b.valueAt (first + i)
    (out.push (UInt8.ofNat n)).push (UInt8.ofNat (n >>> 8))
  if offset % 2 = 0 ∧ size % 2 = 0 then all else all.extract (offset % 2) (offset % 2 + size)

/-- Write bytes into a buffer. -/
def writeBytes (b : Buffer) (offset : Nat) (bytes : ByteArray) : Buffer :=
  let first := offset / 2
  let last := (offset + bytes.size + 1) / 2
  (List.range (last - first)).foldl (init := b) fun b i =>
    let at_ (place : Nat) : Option Nat := if place < offset then none else (bytes[place - offset]?).map (·.toNat)
    let old := b.valueAt (first + i)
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

/-- What is said of a module: the diagnostics that are no errors, by their severity, and the places where another implementation can refuse it, for the text allows other numbers there. -/
def saidOf : Except ModuleError Checked → Json
  | .ok m =>
    let warnings := m.unknownRules.map fun (_, name) => ("warning", s!"the rule {name} is not known")
    let messages := m.diagnostics.map (fun x => (x.severity.name, reprStr x.trigger.rule)) ++ warnings
    .obj [("taken", .bool true), ("choices", .arr (m.program.unsure.map fun (place : Nat) => .num place)), ("messages", .arr (messages.map fun (severity, text) => .arr [.str severity, .str text]))]
  -- This says something of our parser, and nothing of the module.
  | .error (.syntax .broken) => Protocol.unsupported "the parser has lost its way in the module"
  | .error (.syntax e) => refused (reprStr e) (placeOf e)
  | .error (.rejected ⟨_, .unsupported what, _⟩) | .error (.rejected ⟨_, .fault (.unsupported what), _⟩) => Protocol.unsupported what
  | .error (.rejected ⟨place, why, isChoice⟩) => refused (reprStr why) place isChoice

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
  let some v := toWgslType s x | throw s!"{key} isn't in its type"
  return (key, v)

/-- “get the entry point”: that with the name, or the only one of the stage. -/
def entryOf (p : Program) (stage : Stage) (name : Option String) : Option String := match name with
  | some name => some name
  | none => match p.functions.filter (·.stage = some stage) with
    | [f] => some f.name
    | _ => none

/-- Why a stage cannot be made. -/
inductive NoStage where
  /-- A pipeline with a module that is none is an error too. -/
  | noModule
  | noEntryPoint
  | otherStage
  | constant (why : String)
  | pipeline (why : PipelineError)

def NoStage.said : NoStage → Json
  | .noModule => refused "the module is invalid"
  | .noEntryPoint => refused "no entry point"
  | .otherStage => refused "an entry point of another stage"
  | .constant why => refused why
  | .pipeline (.fault (.unsupported what)) => Protocol.unsupported what
  | .pipeline why => refused (reprStr why)

/-- A stage of a pipeline with a module. -/
def stageIn (module : Except ModuleError Checked) (s : StageOf) : Except NoStage ShaderStage := do
  let .ok m := module | throw .noModule
  let some name := entryOf m.program s.stage s.entry | throw .noEntryPoint
  let constants ← (constantsOf m.program s.constants).mapError .constant
  let made ← (createStage m.program name constants).mapError .pipeline
  if made.stage = s.stage then return made else throw .otherStage

def StageOf.made (s : StageOf) : Except NoStage ShaderStage := stageIn s.module.is.made s

end Shaders.Run
