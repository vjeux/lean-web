import Protocol.Batch
import Wasm.Limits.Refuse
import Wasm.Run.Script

/-!
# What the runner is asked and answers

What came of a command or a call, as JSON. A condition is said by its name (FR12), as in `unknown "type" 3`, and a value with its type and its bits (spec 016 FR8).
-/

namespace Wasm.Run

open Protocol (Json)
open Script (Said nameOf)

/-- A value as its type and its bits. -/
def write : Val → String
  | .CONST .I32 c => s!"i32:{c.toNat}"
  | .CONST .I64 c => s!"i64:{c.toNat}"
  | .CONST .F32 c => s!"f32:{(Machine.bitsOf .F32 c).getD 0}"
  | .CONST .F64 c => s!"f64:{(Machine.bitsOf .F64 c).getD 0}"
  | .VCONST _ c => s!"v128:{c.toNat}"
  | .REF_NULL_ADDR => "ref.null"
  | .REF_I31_NUM i => s!"ref.i31:{i.toNat}"
  | .REF_STRUCT_ADDR _ => "ref.struct"
  | .REF_ARRAY_ADDR _ => "ref.array"
  | .REF_FUNC_ADDR _ => "ref.func"
  | .REF_EXN_ADDR _ => "ref.exn"
  | .REF_HOST_ADDR a => s!"ref.host:{a}"
  | .REF_EXTERN (.REF_HOST_ADDR a) => s!"ref.extern:{a}"
  | .REF_EXTERN _ => "ref.extern"

def answer : Said → Json
  | .done => .obj [("done", .bool true)]
  | .values vs => .obj [("values", .arr (vs.map fun v => .str (write v)))]
  | .trap why => .obj [("trap", .str (nameOf why))]
  | .exhausted d _ => .obj [("exhausted", .str (nameOf d))]
  | .exception => .obj [("exception", .bool true)]
  | .malformed why source => .obj [("malformed", .str why), ("at", .str (String.ofList (source.take 8)))]
  | .invalid why => .obj [("invalid", .str (nameOf why))]
  | .unlinkable why => .obj [("unlinkable", .str (nameOf why))]
  | .malformedCustom why within => .obj [("malformed custom", .str why), ("in", .str within)]
  | .invalidCustom why => .obj [("invalid custom", .str why)]
  | .tooLong => Protocol.limit "steps"
  | .broken what => .obj [("broken", .str what)]

/-- The proposals that a request turns on. -/
def featuresOf (request : Json) : Except String Features := do
  if (request.field? "features").isNone then return {}
  ((← request.get "features" Json.str?).splitOn " ").foldlM (init := {}) fun f word => match word with
    | "" => pure f
    | "threads" => pure { f with threads := true }
    | "legacy-exceptions" => pure { f with legacyExceptions := true }
    | "wide-arithmetic" => pure { f with wideArithmetic := true }
    | "compact-imports" => pure { f with compactImports := true }
    | _ => throw s!"there is no proposal {word}"

/-- What is wrong with bytes that are no module, and where. -/
def answerBytes : Binary.Error → Json
  | .malformed why place => .obj [("malformed", .str (nameOf why)), ("place", .num place)]
  | .needs p => .obj [("needs", .str p.text)]
  | .legacyBeside => .obj [("malformed", .str "legacyBeside")]
  | .tooManyLocals => Protocol.limit "locals"

/-- What is wrong with a text that is no module, and where. -/
def answerText (e : Text.Error) : Json := .obj [("malformed", .str (nameOf e.why)), ("place", .num e.place)]

/-- Why there is no module: what is wrong, or the dimension that is above a limit. -/
def answerRefused {ε : Type} (wrong : ε → Json) : Limit.Refused ε → Json
  | .wrong why => wrong why
  | .structure_ d _ => Protocol.limit (nameOf d)
  | .binary d _ => Protocol.limit (nameOf d)
  | .text d _ => Protocol.limit (nameOf d)

/-! ## Limits -/

/-- The most that a request allows of the dimensions of one kind, each by its name: `{"limits": {"structure": {"types": 6}}}`. -/
def mostOf {δ : Type} [Repr δ] [DecidableEq δ] (all : List δ) (kind : String) (request : Json) : Except String (δ → Option Nat) :=
  match request.field? "limits" >>= (·.field? kind) with
  | none => .ok fun _ => none
  | some (.obj fields) => do
    let known ← fields.mapM fun (name, most) => do
      let some d := all.find? (nameOf · == name) | throw s!"no dimension of a {kind} is called {name}"
      let some n := most.nat? | throw s!"the limit of {name} is a number"
      pure (d, n)
    return fun d => known.lookup d
  | some _ => .error "limits are written as names with numbers"

/-- All limits of a request. -/
def allowedOf (request : Json) : Except String Limit.Allowed := do
  return { structure_ := ← mostOf Limit.Structure.all "structure" request, binary := ← mostOf Limit.Binary.all "binary" request, text := ← mostOf Limit.Text.all "text" request,
           execution := ← mostOf Limit.Execution.all "execution" request }

end Wasm.Run
