import Shaders.Glsl.Link
import Shaders.Run.Gles

/-!
# What the program answers about GLSL

Requests of `lean-web-shaders` that need no device (spec 067 FR4). A shader is a list of strings; an entry of it is a string, `{"hex"}` with the digits of its bytes, or `{"repeat", "times"}`.

- `{"ask": "compile", "stage", "source"}`: whether a shader compiles, with the number of its warnings if it has any.
- `{"ask": "link", "vertex", "fragment"}`: whether two shaders make a program.
- `{"ask": "calls", "calls"}`: commands of OpenGL ES (`Gles.lean`), which can also stand in front of a shader that runs.
- `{"ask": "shade", "vertex", "fragment", "pixel"}`, each shader or both: run the shaders for one vertex and one fragment. With both, the fragment gets what the vertex has written. The answer has in `out` the
  components of all outputs, truth values as 0 and 1, and in `open` the places of those that the text leaves open. `isUnsure`: something that it leaves open has decided what ran. `vertex_id`, `instance`,
  `at`, `front`, `point` and `depth_range` are what the built-in variables have. A fragment is in the middle of its pixel, the first one without `pixel` and `at`, and has others around it at the
  same depth.
-/

namespace Shaders.Run.Glsl

open Protocol (Json)
open Shaders.Glsl

private def bytesOf (j : Json) : Except String ByteArray := match j with
  | .str s => .ok s.toUTF8
  | j => match j.field? "hex", j.field? "repeat" with
    | some h, _ => match h.hex? with
      | some b => .ok b
      | none => .error "a string of digits"
    | _, some s => do
      let some s := s.str? | .error "a string to repeat"
      let n ← j.get "times" Json.nat?
      return (String.join (List.replicate n s)).toUTF8
    | _, _ => .error "a string of a shader"

private def sourceOf (name : String) (request : Json) : Except String (List ByteArray) := do (← request.get name Json.arr?).mapM bytesOf

/-- What the program has: the limits of the text, and no extensions. -/
def own : Implementation := {}

/-- Why a shader is refused; what stopped at a limit of ours is none of its errors. -/
private def refusal (what : String) (place : Place := default) : Json :=
  if what.startsWith "limit: " then Protocol.limit (what.drop 7).toString else if what.startsWith "unsupported: " then Protocol.unsupported (what.drop 13).toString
  else .obj [("error", .str what), ("line", .num place.line), ("string", .num place.file)]

private def compiled (stage : Stage) (source : List ByteArray) : Except Json Shader := match compile own stage source with
  | .ok s => .ok s
  | .error e => .error (refusal e.what e.place)

/-- A number of 32 bits by its bits. -/
private def bits (n : Nat) : Json := .str (String.ofList ((List.range 8).reverse.map fun i => Json.hexDigit (n / 16 ^ i % 16)))

private def taken (x : Approx) : Nat := (bitsOfNumber x).value

/-- The integer that a component of an output is, and whether the text leaves it open. -/
private def component : Approx → Int × Bool
  | .bool b isSure => (if b then 1 else 0, !isSure)
  | .int n low high => (n, low < high)
  | x => (taken x, !(x.isSure || (infinityOf x).any (·.2)))

/-- The scalars of a value, in the order of its parts. -/
private def parts : (fuel : Nat) → Value → List Approx
  | fuel + 1, .array all => all.flatMap (parts fuel)
  | fuel + 1, .struct members => members.flatMap fun (_, v) => parts fuel v
  | _, v => scalarsOf v

/-- The pixel of a fragment: how many are to the left of it, and how many below. -/
private def pixelOf (request : Json) : Except String (Int × Int) := do
  let all ← request.getD "pixel" (fun j => j.arr?.bind (·.mapM Json.int?)) [0, 0]
  return (all.headD 0, all.getD 1 0)

/-- The variables of a stage that have a value from outside. `right` and `up`: how far a fragment is from the one of the request. Where one of these is in a point, nobody says. -/
private def builtIns (request : Json) (stage : Stage) (right up : Int := 0) : Except String (List (Variable × Value)) := do
  let number (n : Int) : Approx := .ofFloat (n : Dyadic)
  let numbers (name : String) (other : List Int) : Except String (List Approx) := do return ((← request.getD name (fun j => j.arr?.bind (·.mapM Json.int?)) other)).map number
  let range ← numbers "depth_range" [0, 1]
  let depths : Value := .struct ([("near", range.headD (number 0)), ("far", range.getD 1 (number 1)), ("diff", operation .highp "-" [range.getD 1 (number 1), range.headD (number 0)])].map fun (name, x) => (name, .scalar .f32 x))
  let more : List (String × Value) ← match stage with
    | .vertex => do
      let one (name : String) : Except String Value := do return .scalar .i32 (.ofInt (← request.getD name Json.int? 0))
      pure [("gl_VertexID", ← one "vertex_id"), ("gl_InstanceID", ← one "instance")]
    | .fragment => do
      let half : Dyadic := .ofOdd 1 1 (by decide)
      let given ← request.getD "at" (fun j => j.arr?.bind (·.mapM Json.int?)) []
      let (x, y) ← pixelOf request
      let at_ : List Dyadic := if given.isEmpty then [(x : Dyadic) + half, (y : Dyadic) + half, half, 1] else given.map fun (n : Int) => (n : Dyadic)
      let place : List Approx := (at_.zip [(right : Dyadic), (up : Dyadic), 0, 0]).map fun (x, more) => .ofFloat (x + more)
      let inPoint : Value := .vec .f32 (← numbers "point" [0, 0])
      pure [("gl_FragCoord", .vec .f32 place), ("gl_FrontFacing", .scalar .bool (.ofBool (← request.getD "front" Json.bool? true))), ("gl_PointCoord", if right = 0 ∧ up = 0 then inPoint else inPoint.unsure)]
  return (("gl_DepthRange", depths) :: more).map fun (name, v) => (.global name, v)

/-- Answer the texture functions of a vertex shader, which has no fragments around it. -/
private def answered (texture : Answer) : Glsl.Task Memory → Glsl.Task Memory
  | .ask r point next => match texture r none with
    | some v => answered texture (next v)
    | none => .ask r point fun v => answered texture (next v)
  | .either next => .either fun isFirst => answered texture (next isFirst)
  | task => task

/-- Run a task that nobody else answers for. -/
private def finished (task : Glsl.Task Memory) : Except Json Memory := match task.ending with
  | .memory m => .ok m
  | .discarded isUnsure => .error (.obj (("discarded", .bool true) :: if isUnsure then [("isUnsure", .bool true)] else []))
  | .stopped why => .error (refusal why)
  | .asks (.derivative ..) => .error (Protocol.unsupported "GLSL ES 3.00, 8.9: derivatives")
  | .asks (.texture name ..) => .error (Protocol.unsupported s!"GLSL ES 3.00, 8.8: {name}")

/-- What a shader has written, each output with its value: those of a fragment shader in the order of their locations, and others as they are declared. -/
private def outputs (s : Shader) (after : Memory) : List (GlobalVariable × Value) :=
  let all := s.variables.filter fun v => v.storage = .output ∧ !v.isBuiltIn
  let all := if s.stage = .fragment then all.mergeSort fun a b => a.location.getD 0 ≤ b.location.getD 0 else all
  all.map fun v => (v, (if after.isUnsure then Wgsl.Value.unsure else id) ((after.globals[Variable.global v.name]?).getD (.array [])))

/-- The answer about a shader that ran. -/
private def said (s : Shader) (after : Memory) : Json :=
  let all := (outputs s after).flatMap fun (_, v) => (parts 100 v).map component
  let holes := all.zipIdx.filterMap fun ((_, isOpen), i) => if isOpen then some (Json.num i) else none
  let special (name key : String) : List (String × Json) := if !s.used.contains (.global name) then [] else match after.globals[Variable.global name]? with
    | some (.vec _ all) => [(key, .arr (all.map fun x => bits (taken x)))]
    | some (.scalar _ x) => [(key, bits (taken x))]
    | _ => []
  .obj (special "gl_Position" "position" ++ special "gl_PointSize" "size" ++ special "gl_FragDepth" "depth"
    ++ [("out", .arr (all.map fun (n, _) => .num n))] ++ (if holes.isEmpty then [] else [("open", .arr holes)]) ++ if after.isUnsure then [("isUnsure", .bool true)] else [])

private def shade (request : Json) : Except String Json := do
  let vertex ← if (request.field? "vertex").isSome then some <$> sourceOf "vertex" request else pure none
  let fragment ← if (request.field? "fragment").isSome then some <$> sourceOf "fragment" request else pure none
  let forVertex ← builtIns request .vertex
  let forFragment ← ((0, 0) :: around).mapM fun (x, y) => do pure ((x, y), ← builtIns request .fragment x y)
  let (x, y) ← pixelOf request
  let isEven : Bool × Bool := (x % 2 = 0, y % 2 = 0)
  let calls ← Gles.ran {} (← request.getD "calls" Json.arr? [])
  let samplers ← request.getD "samplers" (fun | .obj all => all.mapM fun (name, j) => j.nat?.map (name, ·) | _ => none) []
  let answer : Except Json Json := do
    let state := (← calls).state
    let run (v : Shader) : Glsl.Task Memory := answered (Gles.texture state samplers .vertex isEven) (v.run forVertex)
    let shade (f : Shader) := f.shade isEven needsChanges (Gles.texture state samplers .fragment isEven)
    let first : Option Shader ← vertex.mapM (compiled .vertex)
    let second : Option Shader ← fragment.mapM (compiled .fragment)
    match first, second with
    | some v, some f =>
      if let .error why := link own v f then throw (refusal why)
      let after ← finished (run v)
      -- An input has the value of the output with its name.
      let passed := (outputs v after).map fun (o, value) => (Variable.global o.name, value)
      return said f (← finished (shade f fun x y => (forFragment.lookup (x, y)).getD [] ++ passed))
    | some v, none => return said v (← finished (run v))
    | none, some f => return said f (← finished (shade f fun x y => (forFragment.lookup (x, y)).getD []))
    | none, none => throw (.obj [("error", .str "no shader")])
  return match answer with
    | .ok j | .error j => j

/-- The answer to a request about GLSL, if it is one. -/
def respond (ask : String) (request : Json) : Except String (Option Json) := do
  match ask with
  | "compile" =>
    let stage ← match ← request.get "stage" Json.str? with
      | "vertex" => pure Stage.vertex
      | "fragment" => pure .fragment
      | other => .error s!"no stage {other}"
    return some (match compiled stage (← sourceOf "source" request) with
      | .ok s => .obj (("compiles", .bool true) :: if s.warnings.isEmpty then [] else [("warnings", .num s.warnings.length)])
      | .error j => j)
  | "link" =>
    let vertex ← sourceOf "vertex" request
    let fragment ← sourceOf "fragment" request
    return some (match compiled .vertex vertex, compiled .fragment fragment with
      | .ok v, .ok f => match link own v f with
        | .ok _ => .obj [("links", .bool true)]
        | .error why => refusal why
      | .error j, _ | _, .error j => j)
  | "shade" => return some (← shade request)
  | "calls" => return some (← Gles.respond {} request)
  | _ => return none

end Shaders.Run.Glsl
