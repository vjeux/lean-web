import Protocol.Batch
import Shaders.Render.Gl
import Shaders.Run.Textures

/-!
# Questions about GLSL ES

What `lean-web-shaders` answers about shaders of WebGL (spec 067 FR4, FR15):

- `{"ask": "glsl", "kind", "code", "webgl"}`: whether a shader compiles in WebGL 1 or 2. `extensions` has the names of those that the context has enabled.
- `{"ask": "glsl program", "vertex", "fragment", "webgl", "draws"}`: whether two shaders compile and link, and what each draw leaves in every pixel of a small image. A draw has the values of the `attributes`, the same for all vertices, and the
  `uniforms`, each as a list of its numbers in hexadecimal digits of binary64. It draws two triangles that cover the image, whose corners the attribute gets that `position` names.

The answer has `compile` or `link` with what is wrong, or `pixels` with the color of the image for each draw: the least and the greatest that each of its four components can be anywhere, in units of 1/255.
-/

namespace Shaders.Run.Glsl

open Protocol (Json)
open Raster.Real Shaders.Wgsl Shaders.Render Shaders.Glsl

private def why : Why → Json
  | .error number message => .obj [("number", .str number), ("message", .str message)]
  | .unsupported what => .obj [("number", .str "unsupported"), ("message", .str what)]

/-- What a problem is for the suite: what nobody has written stops the case. -/
def problem (stage : String) (line : Nat) (w : Why) : Json := match w with
  | .unsupported what => Protocol.unsupported s!"{what} (GLSL ES, {stage})"
  | w => .obj [(stage, why w), ("line", .num line)]

def optionsOf (request : Json) (kind : ShaderKind) : Except String Options := do
  let isNew := (← request.getD "webgl" Json.nat? 2) = 2
  let extensions ← (← request.getD "extensions" Json.arr? []).mapM fun e => match e.str? with | some s => .ok s | none => .error "an extension is a name"
  return { kind, isNew, extensions }

def kindOf : String → Except String ShaderKind
  | "vertex" => .ok .vertex
  | "fragment" => .ok .fragment
  | other => .error s!"no kind of shader is {other}"

def compileOne (request : Json) : Except String Json := do
  let kind ← kindOf (← request.get "kind" Json.str?)
  match compile (← optionsOf request kind) (← request.get "code" Json.str?) with
  | .ok _ => return .obj [("compiled", .bool true)]
  | .error p => return problem "compile" p.line p.why

/-- Numbers for a variable, in its type. -/
def numbersFor (t : GlslType) (all : List Dyadic) : Shaders.Wgsl.Value :=
  let s := (t.component?).getD .i32
  valueOf t (all.map fun x => if s = .bool then .ofBool (x ≠ 0) else if s.isInteger then .ofInt (truncate x) else .ofFloat (binary32.nearest x))

/-- Draw two triangles over an image of 8 by 8 pixels, and what its pixels have. -/
def drawQuad (e : Executable) (corners : String) (attributes uniforms : List (String × List Dyadic)) : Json :=
  let values := uniforms.foldl (init := e.initial) fun values (name, all) => match e.uniform? name with
    | some (i, element) => match e.uniforms[i]? with
      | some u => values.set u element (numbersFor u.type all)
      | none => values
    | none => values
  let position (i : Nat) : List Dyadic := [if i < 2 then -1 else 1, if i % 2 = 0 then -1 else 1, 0, 1]
  let input (i : Nat) : Input := {
    builtins := [(.vertex_index, .scalar .u32 (.ofInt i)), (.instance_index, .scalar .u32 (.ofInt 0))]
    located := e.attributes.flatMap fun a => match a.location with
      | none => []
      | some n =>
        let all := if a.name = corners then position i else (attributes.lookup a.name).getD []
        let floats := (leaves e.vertex.structs true GlslType.mostDepth a.type).foldl (init := (([] : List (Nat × Shaders.Wgsl.Value)), 0, 0)) fun (done, k, first) (_, t) =>
          let count := (t.count?).getD 1
          let own := (List.range count).map fun j => all.getD (first + j) (if j = 3 then 1 else 0)
          ((n + k, numbersFor t own) :: done, k + 1, first + count)
        floats.1 }
  let size := 8
  let layout := TexelFormatLayout.ofFormat .rgba8unorm
  let image : Image := { layout, levels := #[{ size := (size, size, 1), texels := .replicate (size * size) (layout.write [.ofFloat (twoTo (-3)), .ofFloat (twoTo (-2)), .ofFloat (twoTo (-1)), .ofFloat 1]) }] }
  let state : Gl.DrawState := { viewport := { width := size, height := size }, scissor := ((0, 0), (size, size)), targets := [some {}] }
  let o := Gl.draw state (vertexStage e values) (fragmentStage e values 1) .triangles [[0, 1, 2, 1, 3, 2]] [input 0, input 1, input 2, input 3] [] { colors := [some { image }] }
  match o.stopped with
  | some what => if what = tooManyRequests then Protocol.limit what else Protocol.unsupported what
  | none =>
    let texels := ((o.attachments.colors.head?.join.bind fun a => a.image.levels[0]?).map (·.texels)).getD #[]
    let all := texels.toList.map layout.codes
    let bounds := (List.range 4).map fun i =>
      let own := all.filterMap (·[i]?)
      let taken := own.map (·.value)
      let first := taken.headD 0
      Json.arr [.num (taken.foldl min first), .num (taken.foldl max first), .num (own.foldl (fun n c => min n c.low) first), .num (own.foldl (fun n c => max n c.high) first)]
    .obj [("color", .arr bounds), ("isUnsure", .bool o.isUnsure), ("errors", .arr (o.errors.map fun e => .str (reprStr e)))]

def readValues (j : Json) : Except String (List (String × List Dyadic)) := match j with
  | .obj all => all.mapM fun (name, numbers) => match numbers.arr?.bind (·.mapM double?) with
    | some numbers => .ok (name, numbers)
    | none => .error s!"{name} has numbers"
  | _ => .error "values have names"

def runProgram (request : Json) : Except String Json := do
  let vertex := compile (← optionsOf request .vertex) (← request.get "vertex" Json.str?)
  let fragment := compile (← optionsOf request .fragment) (← request.get "fragment" Json.str?)
  match vertex, fragment with
  | .error p, .error q => return match q.why with
    | .unsupported _ => problem "compile" q.line q.why
    | _ => problem "compile" p.line p.why
  | .error p, _ | _, .error p => return problem "compile" p.line p.why
  | .ok vertex, .ok fragment => match link { isNew := (← request.getD "webgl" Json.nat? 2) = 2 } vertex fragment with
    | .error w => return problem "link" 0 w
    | .ok e =>
      let corners ← request.get "position" Json.str?
      let draws ← (← request.getD "draws" Json.arr? []).mapM fun d => do
        return drawQuad e corners (← readValues (← d.get "attributes" some)) (← readValues (← d.get "uniforms" some))
      match draws.find? fun d => (d.field? "color").isNone with
      | some stopped => return stopped
      | none => return .obj [("drawn", .arr draws)]

end Shaders.Run.Glsl
