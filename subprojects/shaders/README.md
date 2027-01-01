# Shading languages and GPU pipelines

What a GPU computes for WebGL and WebGPU: GLSL ES and WGSL, and the pipelines of OpenGL ES and WebGPU.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

**What is there:** the parser of WGSL with the module that its tree says, its operators and numeric functions with bounds for every result that the standard allows, its types with their layouts, the checks of a whole module with every error that the standard names, running its entry points with buffers, textures and samplers, WebGPU's render pipeline from vertices to blended pixels, its tables as data, and the texels of every compressed format that WebGPU and WebGL have (BC1 to BC7, ETC1, ETC2, EAC, ASTC and PVRTC1) after the Khronos Data Format Specification. GLSL ES 1.00 and 3.00 are there with their preprocessor, every check of a shader and of a pair that is linked, and the draw of OpenGL ES that runs them. **What is not there yet:** the state of OpenGL ES, what most extensions of WebGL add to the language, and the APIs of WebGPU and WebGL.

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Shaders`. Each block below is a whole file, and `-- …` has what a command prints.

**`parse` reads a module** and gives its tree by the grammar of the standard, or why it is none, with the place as a number of characters from the start:

```lean
import Shaders.Wgsl.Parse
open Shaders.Wgsl

def shader := "
@fragment
fn main(@location(0) color: vec4<f32>) -> @location(0) vec4<f32> {
  return color * 0.5; // half as bright
}"

#eval (parse shader).isOk
-- true

-- `if` is a keyword, and nothing can be assigned to a sum
#eval (parse "fn if() {}").toOption.isSome
-- false
#eval match parse "fn f() { a + b = 1; }" with
  | .ok _ => "a module"
  | .error why => reprStr why
-- "Shaders.Wgsl.SyntaxError.unexpected 11 \"+\""
```

The leaves of a tree are its tokens, each with its name in the grammar, its characters and its place:

```lean
import Shaders.Wgsl.Parse
open Shaders.Wgsl

#eval (parse "const n = array<vec2<u32>>();").toOption.map fun tree =>
  tree.leaves.map fun (_, text, _) => text
-- some ["const", "n", "=", "array", "<", "vec2", "<", "u32", ">", ">", "(", ")", ";"]
```

**A profile says where browsers do otherwise than the text.** Without one `parse` follows the words of the standard; `Profile.chromium`, `Profile.firefox` and `Profile.webkit` do what these browsers do, and [disagreements.md](../../docs/disagreements.md#wgsl) lists the places:

```lean
import Shaders.Wgsl.Parse
open Shaders.Wgsl

-- by the words `/*/*/` is a whole comment; for the browsers another one begins in it, and has no end
#eval (parse "/*/*/ const a = 1;").isOk
-- true
#eval (parse "/*/*/ const a = 1;" .chromium).isOk
-- false
```

Two theorems say what a tree is, for every profile and every module that `parse` takes: one of the grammar for a `translation_unit`, whose leaves are the whole text but for blankspace and comments (and with the profile `chromium` a `;` behind `break if`).

```lean
import Shaders.Wgsl.Parse
open Shaders.Wgsl

#check @parse_derives
-- @parse_derives : ∀ {source : String} {profile : Profile} {tree : SyntaxTree},
--   parse source profile = Except.ok tree →
--     Shaders.Syntax.Derives grammar (Shaders.Syntax.Symbol.list Nonterminal.translation_unit) tree
#check @parse_reads
-- @parse_reads : ∀ {source : String} {profile : Profile} {tree : SyntaxTree},
--   parse source profile = Except.ok tree →
--     ∃ chars,
--       removeComments profile source.toList = Except.ok chars ∧ Reads profile 0 chars (Shaders.Syntax.Tree.leaves tree)
```

**`abstract` says what a tree means**: directives, declarations, statements and expressions with their places, without signs and abbreviations. Nothing is resolved in it, and `mentions` has the names that a declaration needs from elsewhere:

```lean
import Shaders.Wgsl.Abstract
import Shaders.Wgsl.Check.Names
open Shaders.Wgsl

def module? (text : String) : Option Module := (parse text).toOption.bind abstract

#eval (module? "fn area(r: f32) -> f32 { let s = r * r; return s * pi; } const pi = 3.14159;").map fun m =>
  m.declarations.map fun d => ((d.name?.map (·.text)).getD "", d.mentions)
-- some [("area", ["f32", "f32", "pi"]), ("pi", [])]
```

**`evaluate` works out an operator or a numeric function**, with the nearest value and the bounds of all that the standard's accuracy allows (§15.7.4). An operator knows what its operands were made of, so the bounds of a sum have the results of every order in which it can be computed (§15.7.5):

```lean
import Shaders.Wgsl.Numeric
open Shaders.Wgsl Raster.Real

def third : Option (Rat × Rat) := match evaluate { isEarly := false } "/" [.scalar .f32 (.ofFloat 1), .scalar .f32 (.ofFloat 3)] with
  | .ok (.scalar _ (.float _ (some i) _)) => some (i.low.toRat, i.high.toRat)
  | _ => none

-- 1 / 3 in `f32` can be off by 2.5 units in the last place, each of which is 2⁻²⁵: these are the first and the last number within them
#eval third.map fun (low, high) => ((1 / 3 - low) * 2 ^ 25, (high - 1 / 3) * 2 ^ 25)
-- some ((5 : Rat)/3, (7 : Rat)/3)
```

**`createModule` checks a module**: names and scopes, the type of every expression, constants with their errors, statements with their behaviors, attributes, entry points, aliases, and whether barriers and derivatives are only in uniform control flow (§15.2). It gives the module with its types, or the first error with its place:

```lean
import Shaders.Wgsl.Check.Program
open Shaders.Wgsl

def say (text : String) : String := match createModule text with
  | .ok m => reprStr (m.program.functions.map (·.name))
  | .error (.syntax why) => reprStr why
  | .error (.rejected why) => reprStr why.why

#eval say "@compute @workgroup_size(4) fn main() { var x = 1 + 2.5; x *= 2; }"
-- "[\"main\"]"
#eval say "fn f() { var x: i32 = 2.5; }"
-- "Shaders.Wgsl.Rejection.initializerType"
#eval say "const n = 7 / (3 - 3);"
-- "Shaders.Wgsl.Rejection.fault (Shaders.Wgsl.Fault.divisionByZero)"

-- the derivative of `x` needs all four invocations of a quad, and only some of them may get there
#eval say "@fragment fn main(@location(0) x: f32) { if x > 0 { _ = dpdx(x); } }"
-- "Shaders.Wgsl.Rejection.notUniform (some (Shaders.Wgsl.TriggeringRule.derivative_uniformity))"
```

**`dispatch` runs a compute shader** for a number of workgroups, on buffers and textures that are named as its variables are. `createStage` makes the stage of a pipeline first, with the values of overrides if there are any. The outcome has what the buffers and textures are afterwards, each number with its bounds, and the dynamic errors that came up, as a race of two invocations:

```lean
import Shaders.Wgsl.Check.Program
import Shaders.Wgsl.Run.Dispatch
open Shaders.Wgsl

-- eight invocations in two workgroups, which count together
def counting := "
@group(0) @binding(0) var<storage, read_write> sums: array<atomic<u32>, 2>;
@compute @workgroup_size(4)
fn main(@builtin(workgroup_id) group: vec3u, @builtin(global_invocation_id) id: vec3u) {
  atomicAdd(&sums[group.x], id.x);
}"

def after : Option (List Nat × List DynamicError) := do
  let m ← (createModule counting).toOption
  let stage ← (createStage m.program "main").toOption
  let outcome := dispatch stage (2, 1, 1) [("sums", Buffer.zero 8)]
  let sums ← outcome.buffers.lookup "sums"
  -- each number of 32 bits is in two cells of 16 bits
  return ([0, 2].map fun i => (sums.bitsAt i).value, outcome.errors)

#eval after
-- some ([6, 22], [])
```

`invoke` runs single invocations of a vertex shader, or the quads of a fragment shader, and `Outcome.check` says whether what a GPU has left in a buffer can be right.

**`draw` runs a render pipeline** as WebGPU §23.2 says: vertices are fetched and shaded, primitives assembled and clipped, pixels and samples covered, fragments shaded in quads, and depth, stencil, masks and blending decide what is written to the attachments:

```lean
import Shaders.Render.Draw
import Shaders.Wgsl.Check.Program
open Shaders.Wgsl Shaders.Render

-- one triangle over the upper left half of a picture
def half := "
@vertex fn corners(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f {
  return array(vec4f(-1, 1, 0, 1), vec4f(-1, -0.99, 0, 1), vec4f(0.99, 1, 0, 1))[i];
}
@fragment fn paint() -> @location(0) u32 { return 7; }"

def picture : Option (List Nat) := do
  let m ← (createModule half).toOption
  let vertex ← (createStage m.program "corners").toOption
  let fragment ← (createStage m.program "paint").toOption
  -- four times four pixels of 32 bits
  let target : Attachment := { image := .filled (.ofFormat .r32uint) .d2 (4, 4, 1) 1 1 1 0 }
  let state : RenderState := { viewport := { width := 4, height := 4 }, scissor := ((0, 0), (4, 4)) }
  let outcome := draw { vertex, fragment := some fragment, targets := [some {}] } state { count := 3 } { colors := [some target] }
  let color ← outcome.attachments.colors.head?.join
  let level ← color.image.levels[0]?
  return level.texels.toList.map color.image.layout.bitsOf

#eval picture
-- some [7, 7, 7, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]
```

Every texel of an attachment has the bounds of what is allowed. Whether a pixel is covered whose middle is on an edge, or near one, is left open by the standard, so both are, and `RenderOutcome.check` says of the pixels of a GPU whether they can be right.

**`compile` and `link` take the shaders of WebGL**, in GLSL ES 1.00 or 3.00. What is wrong has the line and the number that the standard gives it (§10 of 3.00, §11 of 1.00), and a program its attributes, uniforms and blocks as the API names them. `Shaders.Glsl.vertexStage` and `fragmentStage` make stages of it that `Shaders.Render.Gl.draw` runs:

```lean
import Shaders.Glsl.Link
open Shaders.Glsl

def vertex := "#version 300 es
in vec2 corner;
uniform Turn { mat2 by; float scale; };
out vec2 at;
void main() { at = corner; gl_Position = vec4(by * corner * scale, 0.0, 1.0); }"

def fragment := "#version 300 es
precision mediump float;
in vec2 at;
uniform sampler2D image;
out vec4 color;
void main() { color = texture(image, at); }"

def program : Except Why Executable := do
  let compiled (kind : ShaderKind) (source : String) := (compile { kind, isNew := true } source).mapError (·.why)
  link { isNew := true } (← compiled .vertex vertex) (← compiled .fragment fragment)

-- the uniforms with the name and the place that the API knows them by; a block has the layout of std140
#eval program.toOption.map fun p => p.uniforms.toList.map fun u => (u.name, u.block, u.offset)
-- some [("image", none, 0), ("by", some 0, 0), ("scale", some 0, 32)]

-- an integer is no floating point number here: the first of the semantic errors in §10.3
#eval match compile { kind := .fragment } "void main() { mediump float a = 1; }" with
  | .error p => toString p.line ++ " " ++ reprStr p.why
  | .ok _ => "none"
-- "1 Shaders.Glsl.Why.error \"S0001\" \"int for float\""
```

**`Types` says how values lie in memory** (§14.4), which a program has to know that writes the buffers of a shader:

```lean
import Shaders.Wgsl.Layout
open Shaders.Wgsl

-- struct Light { position: vec3<f32>, power: f32, color: vec3<f32> }
def vector : Ty := .vec (.is 3) (.is .f32)
def light : Structure := ({} : Types).declare "Light"
  [{ name := "position", type := vector }, { name := "power", type := .scalar .f32 }, { name := "color", type := vector }]

-- the offset of each member, and the alignment and the size of the whole
#eval (light.offsets, light.layout)
-- ([0, 12, 16], some (16, 32))
```

**The standard's tables are lists.** `Gen.functions` has every built-in function with the ways to call it and what its type parameters stand for, `Gen.rules` the type rules of expressions, `Gen.texelFormats` the formats of storage textures, and so on:

```lean
import Shaders.Wgsl.Gen.Functions
import Shaders.Wgsl.Gen.Modules
import Shaders.Wgsl.Gen.Types
open Shaders.Wgsl

-- the functions that sample a texture
#eval ((Gen.functions.flatMap (·.signatures)).map (·.name)).eraseDups.filter (·.startsWith "textureSample")
-- ["textureSample", "textureSampleBias", "textureSampleCompare", "textureSampleCompareLevel", "textureSampleGrad",
--  "textureSampleLevel", "textureSampleBaseClampToEdge"]

-- the channels of `rgb10a2unorm`
#eval (Gen.texelFormats.find? (·.format == .rgb10a2unorm)).map (·.channels)
-- some (Shaders.Wgsl.ChannelFormats.each
--   [(['r', 'g', 'b'], Shaders.Wgsl.ChannelFormat.«10unorm»), (['a'], Shaders.Wgsl.ChannelFormat.«2unorm»)])

-- a vector of three elements: 12 bytes at a multiple of 16, or 6 at a multiple of 8
#eval (Gen.layouts.filter fun l => l.types.1.any fun | .vec (.is 3) _ => true | _ => false).map fun l =>
  (l.types, l.align, l.size)
-- [(([Shaders.Wgsl.Ty.vec (Shaders.Wgsl.Slot.is 3) (Shaders.Wgsl.Slot.param "T")],
--    [Shaders.Wgsl.Premise.oneOf
--       "T"
--       [Shaders.Wgsl.Ty.scalar (Shaders.Wgsl.Scalar.bool),
--        Shaders.Wgsl.Ty.scalar (Shaders.Wgsl.Scalar.i32),
--        Shaders.Wgsl.Ty.scalar (Shaders.Wgsl.Scalar.u32),
--        Shaders.Wgsl.Ty.scalar (Shaders.Wgsl.Scalar.f32)]]),
--   Shaders.Wgsl.Bytes.bytes 16,
--   Shaders.Wgsl.Bytes.bytes 12),
--  (([Shaders.Wgsl.Ty.vec (Shaders.Wgsl.Slot.is 3) (Shaders.Wgsl.Slot.is (Shaders.Wgsl.Scalar.f16))], []),
--   Shaders.Wgsl.Bytes.bytes 8,
--   Shaders.Wgsl.Bytes.bytes 6)]
```

## What is in this folder

- [Spec 067](specs/067-shaders-and-gpu/spec.md) says what it has to do and which tests hold it to that, and its [plan](specs/067-shaders-and-gpu/plan.md) what comes when.
- `lean/Shaders/` is its library, `Shaders`: `Syntax/` for what the grammar of any language needs, `Wgsl/`, `Glsl/`, `DataFormat/` for compressed texels, and `Render/`. It may import `Raster`, and Lean's own library.
- `crates/wgsl-gen` reads the text of WGSL and writes `lean/Shaders/Wgsl/Gen/`. `spec-data/wgsl/` has the words that it knows, with their license.
- `crates/shaders-tests` runs WebGPU's conformance suite, as it is, on a GPU whose shaders the library checks and runs. `tests/expectations/cts/` has the cases that do not pass, each with what explains it. Its suite `profiles` holds the profiles of browsers to the modules of the project's `tests/profiles/wgsl/`. Its suite `glsl` has the shaders that Khronos's tests of WebGL keep in files.

To build it and to check it alone, from the root of the repository:

```
lake build Shaders
cargo xtask conformance shaders/cts shader/validation
cargo xtask conformance shaders/glsl
cargo xtask full-check --cycle --sub-project shaders
```

What one case of the suite asks, and what it is told:

```
cargo run -p shaders-tests -- show 'shader/validation/parse/break/placement:stmt="for_break"'
```
