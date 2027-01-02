import Protocol.Batch
import Shaders.Gles.State
import Shaders.Glsl.Lookup

/-!
# What the program answers about OpenGL ES

Requests of `lean-web-shaders` about commands of OpenGL ES 3.0 (spec 067 FR9). A call is a list: its name, and its arguments in the order of the text. An enumerant is its name, a number is one or is written
`"27/10"`, a pointer is null or `{"bytes"}` with digits, and `"$0"` is the first name that calls before have given.

- `{"ask": "calls", "calls"}`: run them. `out` has what those of them answer that answer something, one after another; names that were generated stand in it as their numbers, and in `open`, for the text lets an
  implementation choose them.
- `calls` in front of a shader (`Glsl.lean`): its samplers look at the textures that are bound then. `samplers` has the unit of each that isn't 0.
-/

namespace Shaders.Run.Gles

open Protocol (Json)
open Shaders.Gles

/-- An argument, and the names that it has if it stands for some. -/
private def argument (made : List Nat) (j : Json) : Except String Value := match j with
  | .null => .ok (.pointer none)
  | .num n => .ok (.int n)
  | .bool b => .ok (.bool b)
  | .str s =>
    if s.startsWith "$" then match (s.drop 1).toNat?.bind (made[·]?) with
      | some n => .ok (.int n)
      | none => .error s!"no name {s}"
    else match s.splitOn "/" with
      | [n, d] => match n.toInt?, d.toNat? with
        | some n, some d => .ok (.float (Raster.Real.quotient 40 (n : Dyadic) (d : Dyadic)).middle)
        | _, _ => .error s!"no number {s}"
      | _ => .ok (.enum s)
  | j => match (j.field? "bytes").bind Json.hex? with
    | some b => .ok (.pointer (some b))
    | none => .error "no argument of a call"

/-- What a command has answered, as JSON. -/
private def said : Value → Json
  | .enum e => .str e
  | .int n => .num n
  | .float x => .num (Raster.Real.roundEven x)
  | .bool b => .str (if b then "TRUE" else "FALSE")
  | .pointer _ | .names _ => .null

/-- What came of some calls: the state, the answers with those of them that are open, and the names that were given. -/
structure Ran where
  state : State
  out : List (Json × Bool) := []
  made : List Nat := []

/-- Whether the last parameter of a command is a list of names that it reads. -/
private def takesNames (name : String) : Bool := (Gen.commands.find? (·.name = name)).any fun p => p.parameters.getLast?.any fun q => q.type = .unsigned && q.passing = .read

/-- The same for one that it writes names to, and no others. -/
private def givesNames (name : String) : Bool := name.startsWith "Gen" && (Gen.commands.find? (·.name = name)).any fun p => p.parameters.getLast?.any fun q => q.type = .unsigned && q.passing = .written

private def one (r : Ran) (j : Json) : Except String (Except Json Ran) := do
  let some (head :: rest) := j.arr? | throw "a call is a list"
  let some name := head.str? | throw "a call begins with its name"
  let arguments ← rest.mapM (argument r.made)
  let arguments := if !takesNames name then arguments else match arguments with
    | n :: names => [n, .names (names.filterMap fun | .int n => some n.toNat | _ => none)]
    | [] => []
  match call r.state name arguments with
  | .error why => return .error (if why.startsWith "unsupported: " then Protocol.unsupported (why.drop 13).toString else .obj [("error", .str why)])
  | .ok (state, answers) =>
    let isNames := givesNames name
    -- What is bound can be one of the names that were given.
    let isOfName (v : Value) : Bool := match v with
      | .int n => name.startsWith "GetInteger" && n.toNat ∈ r.made && arguments.head?.any fun | .enum e => (e.splitOn "BINDING").length > 1 | _ => false
      | _ => false
    let isOpen (v : Value) : Bool := isNames ∨ name = "GetError" ∧ r.state.hasOpenError ∨ isOfName v
    return .ok { state, out := r.out ++ answers.map fun v => (said v, isOpen v), made := if isNames then r.made ++ answers.filterMap fun | .int n => some n.toNat | _ => none else r.made }

/-- Run calls one after another. -/
def ran (own : Implementation) (calls : List Json) : Except String (Except Json Ran) := go calls { state := { own } }
where
  go : List Json → Ran → Except String (Except Json Ran)
    | [], r => return .ok r
    | j :: rest, r => do match ← one r j with
      | .ok r => go rest r
      | .error j => return .error j

/-- The answer to `calls`. -/
def respond (own : Implementation) (request : Json) : Except String Json := do
  match ← ran own (← request.get "calls" Json.arr?) with
  | .error j => return j
  | .ok r =>
    let holes := r.out.zipIdx.filterMap fun ((_, isOpen), i) => if isOpen then some (Json.num i) else none
    return .obj ((if holes.isEmpty then [] else [("open", .arr holes)]) ++ [("out", .arr (r.out.map (·.1)))])

/-- What answers for the texture functions of a shader, with the textures of a state: the sampler of a name is for the unit that `samplers` has for it, or for the first one. -/
def texture (s : State) (samplers : List (String × Nat)) (stage : Glsl.Stage) (isEven : Bool × Bool) : Glsl.Answer := fun r known => match r with
  | .texture name sampler type all _ result =>
    let unit := (samplers.lookup sampler).getD 0
    let target := match type with | .sampler shape _ _ => shape.target | _ => ""
    let t := (s.textureAt unit target).2
    -- A sampler object has the parameters of sampling for its unit, if there is one [OpenGL ES 3.0: 3.8.2/12, 13, 22].
    let p := match s.samplers[((s.units[unit]?).getD {}).sampler]? with
      | some own => own ++ t.parameters.filter fun (name, _) => (own.lookup name).isNone
      | none => t.parameters
    let changes : Glsl.Changes := if stage = .vertex then .none else match known with
      | some at_ => Glsl.changesOf type name isEven at_
      | none => .unknown
    some (Glsl.lookup t p name type all result changes)
  | _ => none

end Shaders.Run.Gles
