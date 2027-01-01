import Shaders.DataFormat.Pvrtc
import Shaders.Run.Glsl
import Shaders.Run.Known

/-!
# The program that answers about shaders

`lean-web-shaders` answers a line of JSON for each line of JSON (spec 067 FR11, FR15). What a request makes is known by the number that it gives it, until `reset`:

- `{"ask": "module", "id", "code", "enable", "language"}`: a module of WGSL. `enable` has the enable-extensions that the device has, and `language` the language extensions of the implementation; without
  them all are there. `profile` can be that of a browser. The answer has the `messages`, each with its severity, and `refused` with the reason and the place if it is none.
  Where the text allows several numbers in a const-expression, others than ours can decide otherwise: `choices` has the places where another implementation can refuse a module that is taken, and
  `isChoice` says that it can take one that is refused.
- `{"ask": "compute pipeline", "id", "module", "entry", "constants"}`: a constant is a pair of its name and the bits of a binary64 number, in hexadecimal digits.
- `{"ask": "buffer", "id", "size"}`, `{"ask": "write", "buffer", "offset", "data"}`, `{"ask": "read", "buffer", "offset", "size"}` and `{"ask": "copy", "from", "start", "buffer", "offset", "size"}`: buffers, with bytes in
  hexadecimal digits.
- `{"ask": "texture", "id", "format", "size", "volume", "levels", "samples"}`: a texture, whose third size is a depth if it's a `volume` and else a number of layers.
- `{"ask": "write texels", "texture", "level", "layer", "aspect", "first", "count", "data"}` and `{"ask": "read texels", …}`: texel blocks of a subresource, row after row, with nothing between them. `first` and `count`
  are in blocks along each axis.
- `{"ask": "clear", "view", "slice", "color"}` and `{"ask": "clear", "view", "depth", "stencil"}`: all texels of what a pass draws into. A number is written as the bits of a binary64 number.
- `{"ask": "resolve", "from", "to"}`: the mean of the samples of each texel (WebGPU §17.1.2).
- `{"ask": "sampler", "id", …}`: a sampler, with all members of its descriptor.
- `{"ask": "render pipeline", "id", "vertex", "fragment", "primitive", "multisample", "depthStencil", "targets", "buffers"}`: the stages are written as for a compute pipeline, and the rest is what the descriptor has.
- `{"ask": "image", "format", "width", "height", "data"}`: the texels of an image in a compressed format, row after row, each with four numbers of `f32` as their bits.
- `{"ask": "texels", "format", "data", "given"}`: which of the texels that somebody else has read from some blocks are not among those that the text allows.
- `{"ask": "dispatch", "pipeline", "count", "bindings", "immediates"}`: run a compute shader. A binding has its `group`, its `binding`, and what it is: a part of a buffer with `buffer`, `offset` and `size`, a `view` of a
  texture, or a `sampler`. The answer has the dynamic errors that there were. With `given`, what something else has in a buffer after the same run, by its `group` and `binding` with the `data`, there are `verdicts`:
  `{"outside": n}` for the first byte that is none that the text allows, `"exact"` when there is no other, and else `"bounds"` (FR13).
- `{"ask": "draw", "pipeline", "call", "colors", "depthStencil", "viewport", "scissor", "constant for blending", "reference for the stencil", "buffers of vertices", "buffer of indices", "bindings", "immediates"}`: a draw into some views. The answer has
  how many samples passed all tests, too.
- `{"ask": "glsl", …}` and `{"ask": "glsl program", …}` are about shaders of WebGL (`Glsl.lean`).
-/

namespace Shaders.Run

open Protocol (Json)
open Shaders.Wgsl Shaders.Render Raster.Real

def profile? : String → Option Support
  | "standard" => some {}
  | "chromium" => some .chromium
  | "firefox" => some .firefox
  | "webkit" => some { profile := .webkit }
  | _ => none

private def natOf (bytes : ByteArray) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

private def done : Json := .obj []

/-- The constants of a stage. -/
def readConstants (request : Json) : Except String (List (String × Dyadic)) := do
  (← request.getD "constants" Json.arr? []).mapM fun one => match one.arr? with
    | some [name, value] => match name.str?, value.hex?.bind fun bytes => binary64.ofBits (natOf bytes) with
      | some name, some x => return (name, x)
      | _, _ => .error "a constant is a name and a finite number"
    | _ => .error "a constant is a pair"

/-- Of texels that somebody else has read from blocks of a compressed format, as four numbers of `f32` each and block after block, those that the text does not allow: the number of the block, of the texel in it and
of the component, the number that was read, and the bounds of those that are allowed in units of 2⁻²⁴. -/
def disallowed (b : Blocks) (blocks seen : ByteArray) : List Json :=
  let count := b.width * b.height
  (blocksIn b.bytes blocks).toList.zipIdx.flatMap fun (block, i) =>
    let texels := b.decode block
    (List.range count).flatMap fun texel => (texels.getD texel []).zipIdx.filterMap fun (x, component) =>
      let at_ := 16 * (i * count + texel) + 4 * component
      let bits := (List.range 4).foldr (fun k n => n * 256 + seen[at_ + k]!.toNat) 0
      let isSRGB : Bool := b.isSRGB ∧ component < 3
      let bounds : List Json := match ofComponent isSRGB x with
        | .float _ (some r) _ => [.num (floor (r.low * twoTo 24)), .num (ceil (r.high * twoTo 24))]
        | _ => []
      if allows isSRGB x bits then none else some (.arr ([i, texel, component, bits].map (.num ·) ++ bounds))

/-- An image in a compressed format as the texels that a shader reads of it, by the name of its format: those of `Blocks.named?`, and PVRTC1 with 4 or with 2 bits for a texel, with an alpha and without, whose blocks do not
stand alone. None if there is no such format, or if these are not the bytes of an image of this size. -/
def imageIn (format : String) (width height : Nat) (bytes : ByteArray) : Option (List (List Approx)) :=
  let pvrtc : List (String × Bool × Bool) := [("pvrtc1-rgba-4bpp", false, true), ("pvrtc1-rgba-2bpp", true, true), ("pvrtc1-rgb-4bpp", false, false), ("pvrtc1-rgb-2bpp", true, false)]
  match pvrtc.lookup format, Blocks.named? format with
  | some (hasTwoBits, hasAlpha), _ =>
    let words := max 2 ((width + if hasTwoBits then 7 else 3) / if hasTwoBits then 8 else 4) * max 2 ((height + 3) / 4)
    if width.isPowerOfTwo ∧ height.isPowerOfTwo ∧ bytes.size = 8 * words then some ((DataFormat.Pvrtc.decode hasTwoBits hasAlpha width height (blocksIn 8 bytes)).toList.map (·.map (ofComponent false))) else none
  | none, some b =>
    let (columns, rows, _) := b.size width height 1
    if bytes.size = columns * rows * b.bytes then some ((b.image columns width height (blocksIn b.bytes bytes)).toList.map fun | .numbers all => all | _ => []) else none
  | none, none => none

/-- What is bound at a place: a part of a buffer, a view of a texture, or a sampler. -/
inductive What where
  | buffer (id offset size : Nat)
  | view (is : View)
  | sampler (id : Nat)

structure Bound where
  place : Nat × Nat
  what : What

def readBound (one : Json) : Except String Bound := do
  let place := (← one.get "group" Json.nat?, ← one.get "binding" Json.nat?)
  match one.field? "view", one.field? "sampler" with
  | some view, _ => return { place, what := .view (← readView view) }
  | _, some _ => return { place, what := .sampler (← one.get "sampler" Json.nat?) }
  | _, _ => return { place, what := .buffer (← one.get "buffer" Json.nat?) (← one.get "offset" Json.nat?) (← one.get "size" Json.nat?) }

/-- The places whose parts of buffers overlap. -/
def overlaps (bound : List Bound) : List ((Nat × Nat) × (Nat × Nat)) :=
  let named := bound.zipIdx.filterMap fun (b, i) => match b.what with
    | .buffer id offset size => some (i, b.place, id, offset, size)
    | _ => none
  named.flatMap fun (i, a, x, start, size) => named.filterMap fun (j, b, y, start', size') => if i < j ∧ x = y ∧ start < start' + size' ∧ start' < start + size then some (a, b) else none

/-- A stage that is made, with what it is made of. -/
structure MadeStage where
  of : StageOf
  is : ShaderStage
  isOf : of.made = .ok is

/-- The same for a pipeline, and the vertex buffers that it reads. -/
structure MadePipeline where
  of : PipelineOf StageOf
  is : RenderPipeline
  isOf : of.made = .ok is
  layouts : List (Option VertexBuffer)

/-- A device for a test, whose objects are known by their numbers, and what is known from before. -/
structure Gpu where
  support : Support := {}
  modules : Std.HashMap Nat (Marked ModuleOf) := {}
  stages : Std.HashMap Nat MadeStage := {}
  pipelines : Std.HashMap Nat MadePipeline := {}
  buffers : Std.HashMap Nat (Marked Buffer) := {}
  textures : Std.HashMap Nat TextureOf := {}
  samplers : Std.HashMap Nat SamplerState := {}
  known : Known := {}

/-- What a run leaves, for who asks. -/
private def said (errors : List DynamicError) (isUnsure : Bool) (more : List (String × Json) := []) : Json :=
  .obj ([("errors", .arr (errors.map fun e => .str (reprStr e))), ("isUnsure", .bool isUnsure)] ++ more)

/-- Why a run has no result: at a limit of ours it could have gone on, and else something is not written. -/
private def stoppedBy (what : String) : Json := if what = tooManyRequests then Protocol.limit what else Protocol.unsupported what

/-- Bytes that something else has where a run writes, as the numbers of so many bytes each, whose first byte is the last. -/
def numbersIn (width : Nat) (bytes : ByteArray) : Array Nat :=
  .ofFn fun (i : Fin (bytes.size / max width 1)) => (List.range width).foldr (fun k n => n * 256 + ((bytes[i.val * width + k]?).getD 0).toNat) 0

private def verdict : Verdict → Json
  | .outside n => .obj [("outside", .num n)]
  | .exactInside => .str "exact"
  | .consistentWithBounds => .str "bounds"

namespace Gpu

def given? (d : Gpu) (b : Bound) : Option ((Nat × Nat) × Given) := (b.place, ·) <$> match b.what with
  | .buffer id offset size =>
    let whole := (d.buffers[id]?).getD default
    some (.buffer (if offset = 0 ∧ whole.is.size ≤ size / 2 then whole else { is := whole.is.extract (offset / 2) ((offset + size) / 2) }))
  | .view v => ((d.textures[v.texture]?).bind v.sight?).map fun s => .view { is := s }
  | .sampler id => (d.samplers[id]?).map .sampler

/-- What is bound, if all of it is there. -/
def around? (d : Gpu) (bound : List Bound) (immediates : ByteArray) : Option Around := (bound.mapM d.given?).map fun bound => { bound, immediates }

/-- Put back what a run has left in what was bound. -/
def putBack (d : Gpu) (bound : List Bound) (l : Left) : Gpu := bound.foldl (init := d) fun d b => match b.what, l.written.lookup b.place with
  | .buffer id offset _, some (.buffer part) =>
    { d with buffers := d.buffers.modify id fun whole =>
        if offset = 0 ∧ part.is.size = whole.is.size then part else whole.change fun whole => whole.extract 0 (offset / 2) ++ part.is ++ whole.extract (offset / 2 + part.is.size) whole.size }
  | .view v, some (.view planes) => { d with textures := d.textures.modify v.texture fun t => match v.aspectOf t with
      | none => t
      | some aspect => planes.zipIdx.foldl (init := t) fun t (layers, i) => layers.zipIdx.foldl (init := t) fun t (plane, k) => t.put (v.firstLevel + i) (v.firstLayer + k) aspect.name plane }
  | _, _ => d

/-- Run a compute shader. `theirs` has what something else has in some of the buffers after the same run, by their places: each is held to what is allowed (spec 067 FR13). -/
def dispatch (d : Gpu) (made : MadeStage) (count : Nat × Nat × Nat) (bound : List Bound) (immediates : ByteArray) (theirs : List ((Nat × Nat) × ByteArray) := []) : Json × Gpu := match d.around? bound immediates with
  | none => (Protocol.unsupported nothingIsBound, d)
  | some around => match d.known.dispatch { stage := made.of, count, overlaps := overlaps bound, around } made.is made.isOf with
    | (⟨l, _⟩, known) =>
      let d := { d with known }
      match l.stopped with
      | some what => (stoppedBy what, d)
      | none =>
        let verdicts := theirs.map fun (place, bytes) =>
          if !l.errors.isEmpty ∨ l.isUnsure then verdict .consistentWithBounds
          else match l.written.lookup place, around.bound.lookup place with
            | some (.buffer b), _ | _, some (.buffer b) => verdict (b.is.compare (numbersIn 2 bytes))
            | _, _ => .null
        (said l.errors l.isUnsure (if theirs.isEmpty then [] else [("verdicts", .arr verdicts)]), d.putBack bound l)

/-- What an attachment is made of, with its aspect. -/
def ground? (d : Gpu) (a : Target) (aspect : String) : Option (Aspect × Ground) := do
  let t ← d.textures[a.view.texture]?
  let own ← if aspect = "all" then a.view.aspectOf t else (aspectsOf t.format).find? (·.name = aspect)
  return (own, ← a.ground? t own)

def putPlane (d : Gpu) (a : Option Target) (own : Option (Aspect × Ground)) (after : Option (Marked Plane)) : Gpu := match a, own, after with
  | some a, some (aspect, _), some after => { d with textures := d.textures.modify a.view.texture fun t => t.put a.view.firstLevel a.view.firstLayer aspect.name after }
  | _, _, _ => d

/-- Draw into the attachments of a pass. `theirs` has the texels that something else has in the color attachments after the same draw, and in the depth and the stencil behind them; each is held to what is allowed
(spec 067 FR13). -/
def draw (d : Gpu) (made : MadePipeline) (state : RenderState) (streams : List (Marked Buffer)) (indices : Marked Buffer) (call : DrawCall) (colors : List (Option Target)) (depthStencil : Option Target)
    (bound : List Bound) (immediates : ByteArray) (theirs : List (Option ByteArray) := []) : Json × Gpu := match d.around? bound immediates with
  | none => (Protocol.unsupported nothingIsBound, d)
  | some around =>
    let grounds := colors.map fun a => a.bind fun a => d.ground? a "all"
    let depth := depthStencil.bind fun a => d.ground? a "depth-only"
    let stencil := depthStencil.bind fun a => d.ground? a "stencil-only"
    let pass : Pass := { colors := grounds.map (·.map (·.2)), depth := depth.map (·.2), stencil := stencil.map (·.2) }
    match d.known.draw { pipeline := made.of, state, streams, indices, call, pass, around } made.is made.isOf with
    | (⟨l, _⟩, known) =>
      let d := { d with known }
      match l.stopped with
      | some what => (stoppedBy what, d)
      | none =>
        let d := (colors.zip (grounds.zip l.colors)).foldl (init := d) fun d (a, own, after) => d.putPlane a own after
        let d := (d.putPlane depthStencil depth l.depth).putPlane depthStencil stencil l.stencil
        let after := l.attachments.colors ++ [l.attachments.depthStencil.depth, l.attachments.depthStencil.stencil]
        let verdicts := (after.zip theirs).map fun
          | (some a, some bytes) =>
            if !l.errors.isEmpty ∨ l.isUnsure then verdict .consistentWithBounds else verdict (a.image.compare a.level (numbersIn ((a.image.layout.bits + 7) / 8) bytes))
          | _ => .null
        (said l.errors l.isUnsure ([("passed", .num l.attachments.passed.1)] ++ if theirs.isEmpty then [] else [("verdicts", .arr verdicts)]), d.putBack bound l.toLeft)

/-- All texels of an attachment with the same components. -/
def clear (d : Gpu) (a : Target) (aspect : String) (components : List Dyadic) : Gpu := match d.ground? a aspect with
  | none => d
  | some (own, ground) => match ground.attachment? with
    | none => d
    | some before =>
      let l := before.image.layout
      let texel := l.write (components.map fun x => if l.value.1.isInteger then .ofInt (truncate x) else .ofFloat x)
      let levels := before.image.levels.map fun level => { level with texels := .replicate level.texels.size texel }
      d.putPlane (some a) (some (own, ground)) (some (ground.after { before with image := { before.image with levels } }))

/-- The mean of the samples of each texel. -/
def resolve (d : Gpu) (source target : Target) : Gpu := match (d.ground? source "all").bind (·.2.attachment?), d.ground? target "all" with
  | some from_, some (own, ground) => match ground.attachment? with
    | none => d
    | some to =>
      let n := max from_.image.samples 1
      let l := from_.image.layout
      let texels := ((from_.image.levels[0]?).map (·.texels)).getD #[]
      let number : Approx → Dyadic := fun | .float (.finite x) _ _ => x | .int i _ _ => (i : Dyadic) | _ => 0
      let mean (i : Nat) : Texel :=
        let sum := (List.range n).foldl (init := [(0 : Dyadic), 0, 0, 0]) fun sum k => (sum.zip (l.read (texels.getD (i * n + k) (.bits 0)))).map fun (x, y) => x + number y
        to.image.layout.write (sum.map fun x => .ofFloat (quotient 60 x (n : Dyadic)).middle)
      let levels := to.image.levels.map fun level => { level with texels := .ofFn fun (i : Fin (texels.size / n)) => mean i.val }
      d.putPlane (some target) (some (own, ground)) (some (ground.after { to with image := { to.image with levels } }))
  | _, _ => d

/-- Create a stage of a pipeline by the number of its module. -/
def makeStage (d : Gpu) (stage : Stage) (module : Nat) (entry : Option String) (constants : List (String × Dyadic)) : Except Json StageOf := match d.modules[module]? with
  | some m => .ok { module := m, stage, entry, constants }
  | none => .error (refused "the module is invalid")

end Gpu

/-! ## Reading what a pass is given -/

def readTarget (j : Json) : Except String (Option Target) := match j with
  | .null => return none
  | j => do return some { view := ← readView (← j.get "view" some), slice := ← j.getD "slice" Json.nat? 0 }

/-- A stage of a render pipeline, and what is refused. -/
def readStage (d : Gpu) (stage : Stage) (j : Json) : Except String (Except Json StageOf) := do
  let entry ← j.getD "entry" (fun j => j.str?.map some) none
  return d.makeStage stage (← j.get "module" Json.nat?) entry (← readConstants j)

/-- `GPURenderPipelineDescriptor` (§10.3), without its layout. -/
def readRenderPipeline (d : Gpu) (j : Json) : Except String (Except Json (PipelineOf StageOf × List (Option VertexBuffer))) := do
  let primitive ← j.getD "primitive" some (.obj [])
  let multisample ← j.getD "multisample" some (.obj [])
  let vertex ← readStage d .vertex (← j.get "vertex" some)
  let fragment ← match j.field? "fragment" with
    | none | some .null => pure (.ok none)
    | some f => do pure ((← readStage d .fragment f).map some)
  let depthStencil ← match j.field? "depthStencil" with
    | none | some .null => pure none
    | some s => some <$> readDepthStencil s
  let buffers ← (← j.getD "buffers" Json.arr? []).mapM readVertexBuffer
  let targets ← (← j.getD "targets" Json.arr? []).mapM readColorTarget
  let topology ← primitive.getD "topology" (oneOf Names.topologies) .triangleList
  let stripIndexFormat ← primitive.getD "stripIndexFormat" (fun f => (oneOf Names.indexFormats f).map some) none
  let isCounterClockwise ← primitive.getD "frontFace" (oneOf [("ccw", true), ("cw", false)]) true
  let cull ← primitive.getD "cullMode" (oneOf Names.cullModes) .none
  let unclippedDepth ← primitive.getD "unclippedDepth" Json.bool? false
  let samples ← multisample.getD "count" Json.nat? 1
  let sampleMask ← multisample.getD "mask" Json.nat? 0xFFFFFFFF
  let alphaToCoverage ← multisample.getD "alphaToCoverageEnabled" Json.bool? false
  return do
    return ({ vertex := ← vertex, fragment := ← fragment, topology, stripIndexFormat, isCounterClockwise, cull, unclippedDepth, samples, sampleMask, alphaToCoverage, targets, depthStencil }, buffers)

/-- What a pass has set when a draw is issued, without what is bound for the shaders; the contents of the buffers of vertices and of indices stand beside it. -/
def readRenderState (d : Gpu) (j : Json) (layouts : List (Option VertexBuffer)) : Except String (RenderState × List (Marked Buffer) × Marked Buffer) := do
  let some [x, y, width, height, minDepth, maxDepth] := (← j.get "viewport" Json.arr?).mapM double? | .error "a viewport has six numbers"
  let some [left, top, right, bottom] := (← j.get "scissor" Json.arr?).mapM Json.int? | .error "a scissor rectangle has four numbers"
  let some blendConstant := (← j.get "constant for blending" Json.arr?).mapM double? | .error "a blend constant has four numbers"
  let part (b : Json) : Except String (Marked Buffer × Nat × Nat) := do
    let id ← b.get "buffer" Json.nat?
    let some contents := d.buffers[id]? | .error s!"no buffer {id}"
    return (contents, ← b.get "offset" Json.nat?, ← b.get "size" Json.nat?)
  let set ← (← j.getD "buffers of vertices" Json.arr? []).mapM fun | .null => pure none | b => some <$> part b
  let streams := layouts.zipIdx.filterMap fun (layout, i) => match layout, (set.getD i none) with
    | some layout, some (contents, offset, size) => some ({ layout with offset, size }, contents)
    | _, _ => none
  let (indexBuffer, indices) ← match j.field? "buffer of indices" with
    | none | some .null => pure (none, default)
    | some b => do
      let (contents, offset, size) ← part b
      pure (some ({ contents := #[], offset, size, format := ← b.get "format" (oneOf Names.indexFormats) } : IndexBuffer), contents)
  return ({
    viewport := { x, y, width, height, minDepth, maxDepth }, scissor := ((left, top), (right, bottom)), blendConstant, stencilReference := ← j.getD "reference for the stencil" Json.nat? 0
    indexBuffer, vertexBuffers := streams.map (·.1) }, streams.map (·.2), indices)

def readCall (j : Json) : Except String DrawCall := do
  return { count := ← j.get "count" Json.nat?, instanceCount := ← j.get "instances" Json.nat?, first := ← j.get "first" Json.nat?, baseVertex := ← j.getD "baseVertex" Json.int? 0
           firstInstance := ← j.get "firstInstance" Json.nat?, isIndexed := ← j.getD "indexed" Json.bool? false }

/-- The answer to a request, and what is kept. -/
def respond (d : Gpu) (request : Json) : Except String (IO (Json × Gpu)) := do
  let ask ← request.get "ask" Json.str?
  let of (name : String) := request.get name Json.nat?
  match ask with
  | "reset" => return pure (done, { known := d.known })
  | "glsl" => return pure (← Glsl.compileOne request, d)
  | "glsl program" => return pure (← Glsl.runProgram request, d)
  | "module" =>
    let name ← request.getD "profile" Json.str? "standard"
    let some support := profile? name | .error s!"no profile {name}"
    let names ← request.getD "enable" Json.arr? (support.enable.map fun e => .str e.name)
    let enable := support.enable.filter fun e => names.any fun name => name.str? = some e.name
    let names ← request.getD "language" Json.arr? (support.language.map fun e => .str e.name)
    let language := support.language.filter fun e => names.any fun name => name.str? = some e.name
    let id ← request.getD "id" Json.nat? 0
    let code ← request.get "code" Json.str?
    return do
      let m : Marked ModuleOf := { is := { code, support := { support with enable, language } } }
      let (made, known) := d.known.module m
      return (saidOf made.1, { d with modules := d.modules.insert id m, known })
  | "compute pipeline" =>
    let (id, module) := (← of "id", ← of "module")
    let entry ← request.getD "entry" (fun j => j.str?.map some) none
    let constants ← readConstants request
    return do return match d.makeStage .compute module entry constants with
      | .error why => (why, d)
      | .ok stage => match d.known.stage stage with
        | (⟨made, h⟩, known) => match made, h with
          | .ok made, h => (done, { d with stages := d.stages.insert id { of := stage, is := made, isOf := h.symm }, known })
          | .error why, _ => (why.said, { d with known })
  | "buffer" =>
    let (id, size) := (← of "id", ← of "size")
    return do return (done, { d with buffers := d.buffers.insert id { is := .zero size } })
  | "write" =>
    let (id, offset) := (← of "buffer", ← of "offset")
    let bytes ← request.get "data" Json.hex?
    return do return (done, { d with buffers := d.buffers.modify id (·.change (writeBytes · offset bytes)) })
  | "read" =>
    let (id, offset, size) := (← of "buffer", ← of "offset", ← of "size")
    let some b := d.buffers[id]? | .error s!"no buffer {id}"
    return do return (.obj [("data", .ofHex (bytesOf .taken b.is offset size))], d)
  | "copy" =>
    let (from_, start, to, offset, size) := (← of "from", ← of "start", ← of "buffer", ← of "offset", ← of "size")
    let some b := d.buffers[from_]? | .error s!"no buffer {from_}"
    let part := b.is.extract (start / 2) ((start + size) / 2)
    return do return (done, { d with buffers := d.buffers.modify to (·.change fun whole => whole.extract 0 (offset / 2) ++ part ++ whole.extract ((offset + size) / 2) whole.size) })
  | "image" =>
    let (width, height) := (← of "width", ← of "height")
    match imageIn (← request.get "format" Json.str?) width height (← request.get "data" Json.hex?) with
    | none => .error "no such format, or not the bytes of an image of this size"
    | some texels =>
      -- The number that is taken, as the bits of a binary32 number.
      let bits (x : Approx) : Nat := match x with
        | .float (.finite y) _ _ => binary32.bitsOf (binary32.nearest y)
        | .float (.infinity isNegative) _ _ => if isNegative then 0xFF800000 else 0x7F800000
        | _ => 0x7FC00000
      return do return (.obj [("texels", .arr (texels.map fun own => .arr (own.map fun x => .num (bits x))))], d)
  | "texels" =>
    let format ← request.get "format" Json.str?
    let some b := Blocks.named? format | .error s!"no format {format} has its texels in blocks"
    let (blocks, seen) := (← request.get "data" Json.hex?, ← request.get "given" Json.hex?)
    if seen.size * b.bytes ≠ blocks.size * b.width * b.height * 16 then .error "not as many texels as the blocks have"
    return do return (.obj [("wrong", .arr (disallowed b blocks seen))], d)
  | "texture" =>
    let t : TextureOf := .blank (← request.get "format" Json.str?) (← request.get "size" triple?) (← request.get "volume" Json.bool?) (← of "levels") (← of "samples")
    let id ← of "id"
    return do return (done, { d with textures := d.textures.insert id t })
  | "write texels" =>
    let id ← of "texture"
    let some t := d.textures[id]? | .error s!"no texture {id}"
    let part ← readPart request t
    let bytes ← request.get "data" Json.hex?
    match t.write part bytes with
    | none => return pure (Protocol.unsupported s!"texels of the format {t.format}", d)
    | some t => return do return match t.plane? part.level part.layer part.aspect.name with
      | none => (done, { d with textures := d.textures.insert id t })
      | some plane => match d.known.plane plane with
        | (plane, known) => (done, { d with textures := d.textures.insert id (t.put part.level part.layer part.aspect.name plane), known })
  | "read texels" =>
    let id ← of "texture"
    let some t := d.textures[id]? | .error s!"no texture {id}"
    match t.read (← readPart request t) with
    | none => return pure (Protocol.unsupported s!"texels of the format {t.format}", d)
    | some bytes => return do return (.obj [("data", .ofHex bytes)], d)
  | "clear" =>
    let some a ← readTarget request | .error "nothing to clear"
    let numbers (key : String) : Except String (Option (List Dyadic)) := match request.field? key with
      | none => .ok none
      | some j => match j.arr?.bind (·.mapM double?) with
        | some all => .ok (some all)
        | none => .error s!"{key} has numbers"
    let (color, depth, stencil) := (← numbers "color", ← numbers "depth", ← numbers "stencil")
    let one (d : Gpu) (aspect : String) (all : Option (List Dyadic)) : Gpu := (all.map fun all => d.clear a aspect all).getD d
    return do return (done, one (one (one d "all" color) "depth-only" depth) "stencil-only" stencil)
  | "resolve" =>
    let (some source, some target) := (← readTarget (← request.get "from" some), ← readTarget (← request.get "to" some)) | .error "nothing to resolve"
    return do return (done, d.resolve source target)
  | "sampler" =>
    let id ← of "id"
    let s ← readSampler request
    return do return (done, { d with samplers := d.samplers.insert id s })
  | "render pipeline" =>
    let id ← of "id"
    match ← readRenderPipeline d request with
    | .error why => return pure (why, d)
    | .ok (p, layouts) => return do return match d.known.pipeline p with
      | (⟨made, h⟩, known) => match made, h with
        | .error why, _ => (why.said, { d with known })
        | .ok made, h => match made.fragment.bind (checkInterstage made.vertex) with
          | some why => (refused (reprStr why), { d with known })
          | none => (done, { d with pipelines := d.pipelines.insert id { of := p, is := made, isOf := h.symm, layouts }, known })
  | "draw" =>
    let some made := d.pipelines[← of "pipeline"]? | return pure (refused "the pipeline is invalid", d)
    let bound ← (← request.getD "bindings" Json.arr? []).mapM readBound
    let (state, streams, indices) ← readRenderState d request made.layouts
    let immediates ← request.getD "immediates" Json.hex? .empty
    let call ← readCall (← request.get "call" some)
    let colors ← (← request.getD "colors" Json.arr? []).mapM readTarget
    let depthStencil ← readTarget ((request.field? "depthStencil").getD .null)
    let theirs ← (← request.getD "given" Json.arr? []).mapM fun
      | .null => pure none
      | bytes => match bytes.hex? with
        | some bytes => pure (some bytes)
        | none => throw "the texels of an attachment are bytes"
    return do return d.draw made state streams indices call colors depthStencil bound immediates theirs
  | "dispatch" =>
    let count ← match (← request.get "count" Json.arr?).mapM Json.nat? with
      | some [x, y, z] => pure (x, y, z)
      | _ => .error "a count has three numbers"
    let bound ← (← request.getD "bindings" Json.arr? []).mapM readBound
    let immediates ← request.getD "immediates" Json.hex? .empty
    let theirs ← (← request.getD "given" Json.arr? []).mapM fun one => do return ((← one.get "group" Json.nat?, ← one.get "binding" Json.nat?), ← one.get "data" Json.hex?)
    match d.stages[← of "pipeline"]? with
    | none => return pure (refused "the pipeline is invalid", d)
    | some made => return do return d.dispatch made count bound immediates theirs
  | other => return pure (Protocol.unsupported other, d)

end Shaders.Run

def main : IO UInt32 := Protocol.serveFrom {} Shaders.Run.respond
