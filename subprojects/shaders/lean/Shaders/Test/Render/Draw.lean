import Shaders.Render.Draw
import Shaders.Wgsl.Check.Program

/-!
# Tests of drawing

Small draws whose pixels are known from WebGPU §23.2 without a GPU.
-/

namespace Shaders.Test.Render

open Shaders.Wgsl Shaders.Render Raster.Real

/-! ## Vertices and primitives -/

/-- spec 067 FR5: the primitives of each topology are those of the examples in §23.2.3, and a restart value splits a strip. The number of a vertex or of an instance behind the last `u32` is 0. -/
def primitives_are_assembled : Bool :=
  let buffer (words : List Nat) : IndexBuffer := { contents := (words.map Cell.bits).toArray, format := .uint16, size := 2 * words.length }
  let lists := resolveIndices { count := 6, isIndexed := true, baseVertex := 10 } (some (buffer [1, 2, 65535, 4, 5, 6])) (some .uint16)
  assemble .lineList [0, 1, 2, 3, 4] = [[0, 1], [2, 3]] ∧ assemble .lineStrip [0, 1, 2] = [[0, 1], [1, 2]] ∧ assemble .triangleList [0, 1, 2, 3] = [[0, 1, 2]] ∧
  assemble .triangleStrip [0, 1, 2, 3, 4, 5] = [[0, 1, 2], [2, 1, 3], [2, 3, 4], [4, 3, 5]] ∧ assemble .pointList [7, 8] = [[7], [8]] ∧
  lists = [[11, 12], [14, 15, 16]] ∧ resolveIndices { count := 2, first := 5, isIndexed := true } (some (buffer [1, 2, 3, 4, 5, 6])) none = [] ∧
  resolveIndices { count := 3, first := 4 } none none = [[4, 5, 6]] ∧
  resolveIndices { count := 3, first := 0xFFFFFFFE } none none = [[0xFFFFFFFE, 0xFFFFFFFF, 0]] ∧
  [0, 1].map ({ count := 1, firstInstance := 0xFFFFFFFF } : DrawCall).instance = [0xFFFFFFFF, 0]

#guard primitives_are_assembled

private def takenOf : Value → List Rat := fun v => v.scalars.map fun
  | (_, .float (.finite x) _ _) => x.toRat
  | (_, .int n _ _) => n
  | _ => -99

/-- spec 067 FR5: a vertex format is read by its name, and its components are adjusted to the type of the shader, as in the examples of §10.3.7.1 and §23.2.2. -/
def attributes_are_fetched : Bool :=
  let fetch (format : String) (words : List Nat) (type : Ty) : Option (List Rat) := do
    let f ← vertexFormat? format
    let b : VertexBuffer := { contents := (words.map Cell.bits).toArray, size := 2 * words.length, stride := 0, attributes := [{ format := f, offset := 0, location := 3 }] }
    let v ← (attributesOf b [(3, type)] 0 0).lookup 3
    return takenOf v
  let vec (n : Nat) (s : Scalar) : Ty := .vec (.is n) (.is s)
  let near (all : Option (List Rat)) (others : List Rat) : Bool := all.any fun all => all.length = others.length ∧ (all.zip others).all fun (a, b) => a - b < 1 / 100 ∧ b - a < 1 / 100
  near (fetch "snorm8x2" [0xD070] (vec 2 .f32)) [88 / 100, -38 / 100] && fetch "float32x3" [0, 0x3F80, 0, 0x4000, 0, 0x4040] (vec 2 .f32) == some [1, 2] &&
  fetch "sint32" [5, 0] (vec 4 .i32) == some [5, 0, 0, 1] && near (fetch "unorm8x2" [0xFF7F] (vec 4 .f16)) [1 / 2, 1, 0, 1] && near (fetch "unorm8x2" [0xFF7F] (.scalar .f16)) [1 / 2] &&
  fetch "unorm8x4-bgra" [0xFF00, 0x00FF] (vec 4 .f32) == some [1, 1, 0, 0] && fetch "uint16x2" [7, 8] (vec 2 .u32) == some [7, 8] &&
  fetch "unorm10-10-10-2" [0x03FF, 0xC000] (vec 4 .f32) == some [1, 0, 0, 1] && ({ contents := #[.bits 0], size := 2, stride := 4, attributes := [{ format := default, offset := 0, location := 0 }] } : VertexBuffer).isOutside 1 0

#guard attributes_are_fetched

/-! ## Draws -/

/-- A stage of a module. -/
def stageOf (text name : String) : Option ShaderStage := (createModule text).toOption.bind fun c => (createStage c.program name).toOption

/-- An attachment of some size with texels that are all the same. -/
def target (format : TexelFormatLayout) (size samples bits : Nat) : Attachment := { image := .filled format .d2 (size, size, 1) 1 1 samples bits }

/-- The bits of an attachment that are taken. -/
def bitsIn (a : Attachment) : List Nat := (a.image.levels[0]?.map fun l => l.texels.toList.map a.image.layout.bitsOf).getD []

private def positions (all : String) : String := s!"@vertex fn v(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f \{ return array({all})[i]; }"

/-- The corners of a square with two triangles, a triangle over the upper left half, and one that is twice as large as the framebuffer. -/
def square : String := "vec4f(-1, 1, 0, 1), vec4f(-1, -1, 0, 1), vec4f(1, 1, 0, 1), vec4f(1, -1, 0, 1)"

/-- What a draw leaves in an attachment of `r32uint` with four times four pixels, which are 0 before. -/
def drawn (vertices fragment : String) (count : Nat) (change : RenderPipeline → RenderPipeline := id) (before : DepthStencil := {}) (call : DrawCall → DrawCall := id)
    (state : RenderState → RenderState := id) : Option RenderOutcome := do
  let vertex ← stageOf (if vertices.contains "@vertex" then vertices else positions vertices) "v"
  let fragment ← stageOf fragment "f"
  let p := change { vertex, fragment := some fragment, targets := [some {}] }
  let s : RenderState := { viewport := { width := 4, height := 4 }, scissor := ((0, 0), (4, 4)) }
  return draw p (state s) (call { count }) { colors := [some (target (.ofFormat .r32uint) 4 p.samples 0)], depthStencil := before }

private def one : String := "@fragment fn f() -> @location(0) u32 { return 1; }"

private def colorOf (o : Option RenderOutcome) : Option (List Nat) := o.bind fun o => if o.stopped.isSome ∨ !o.errors.isEmpty then none else (o.attachments.colors.head?.join).map bitsIn

/-- spec 067 FR6: two triangles of a square cover each of its pixels once, a triangle has the pixels whose middle is in it, and what is outside of the clip volume or behind the eye is not drawn. -/
def triangles_cover_their_pixels : Bool :=
  let strip (p : RenderPipeline) : RenderPipeline := { p with topology := .triangleStrip }
  colorOf (drawn square one 4 strip) = some (List.replicate 16 1) ∧
  colorOf (drawn "vec4f(-1, 0.99, 0, 1), vec4f(-1, -0.99, 0, 1), vec4f(0.99, 0.99, 0, 1)" one 3) = some [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ∧
  -- The depth goes from 0 at the upper end to 2 at the lower one, and ends in the middle.
  colorOf (drawn "vec4f(-1, 1, 0, 1), vec4f(-1, -3, 4, 1), vec4f(3, 1, 0, 1)" one 3) = some (List.replicate 8 1 ++ List.replicate 8 0) ∧
  -- One corner is behind the eye: the triangle goes on beyond the upper end.
  (colorOf (drawn "vec4f(-1, -1, 0, 1), vec4f(1, -1, 0, 1), vec4f(0, 0, 0, -1)" one 3)).any (·.length = 16) ∧
  colorOf (drawn "vec4f(-1, 1, 2, 1), vec4f(-1, -1, 2, 1), vec4f(1, 1, 2, 1)" one 3) = some (List.replicate 16 0)

#guard triangles_cover_their_pixels

/-- spec 067 FR6: a thin triangle whose third corner goes to the other side on the grid is seen from behind. The two beside it that have the sample both, and it from behind, are one: in 256ths of a pixel the corners are
(0, 0.4), (2560, 1280.4) and (1280.49, 640.51), and the sample is at (961, 481), between the lines from (0, 0) to (2560, 1280) and to (1280, 641). -/
def triangles_can_turn_over : Bool :=
  let corner (x y : Dyadic) : Corner :=
    let at_ (n : Dyadic) : Dyadic := n * twoTo (-11) - 1
    { x := .exact (at_ x), y := .exact (-at_ y), z := .exact 0, w := .exact 1, distances := [] }
  let part (n : Int) : Dyadic := scaled n (-8)
  let (u, v, a) := (corner 0 (part 102), corner 2560 (1280 + part 102), corner (1280 + part 125) (640 + part 131))
  let (below, above) := (corner 1000 3000, corner 1280 100)
  let shape (corners : List Corner) : Option Shape := triangle corners { width := 16, height := 16 } {} false
  let seen (corners : List Corner) : Option Int := (shape corners).map fun s => if !(s.covers (3, 1) (part 961) (part 481)).holds then 0 else if s.isFront.holds then 1 else -1
  [[u, v, a], [v, u, below], [a, v, above], [u, a, above]].map seen = [some (-1), some 1, some 0, some 1]

#guard triangles_can_turn_over

/-- spec 067 FR5, FR6: where a clip distance that goes evenly over a square is below 0, nothing is drawn (WebGPU §23.2.4); it is −1 in the upper left corner and 1 in the lower right one. -/
def distances_clip : Bool :=
  let io := "enable clip_distances; struct Out { @builtin(position) p: vec4f, @builtin(clip_distances) d: array<f32, 2> }
    @vertex fn v(@builtin(vertex_index) i: u32) -> Out { let p = array(vec3f(-1, 1, -1), vec3f(-1, -1, 0), vec3f(1, 1, 0), vec3f(1, -1, 1))[i]; return Out(vec4f(p.xy, 0, 1), array(1, p.z)); }"
  colorOf (drawn io one 4 fun p => { p with topology := .triangleStrip }) = some [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1]

#guard distances_clip

/-- spec 067 FR6: a line along the upper end of the framebuffer lies between two rows, and the one that is outside has it, as if it were a rectangle whose upper edge belongs to it. A line down the middle of a column has it. -/
def lines_have_one_side : Bool :=
  let lines := "vec4f(-0.75, -1, 0, 1), vec4f(-0.75, 1, 0, 1), vec4f(0.75, 1, 0, 1), vec4f(0.75, 0, 0, 1), vec4f(-0.75, 0, 0, 1)"
  let which := "enable primitive_index; @fragment fn f(@builtin(primitive_index) i: u32) -> @location(0) u32 { return i + 1; }"
  colorOf (drawn lines which 5 fun p => { p with topology := .lineStrip }) = some [1, 0, 0, 3, 4, 4, 4, 3, 1, 0, 0, 0, 1, 0, 0, 0]

#guard lines_have_one_side

/-- spec 067 FR6: the front is where the corners go counter-clockwise, and the other side is culled if asked. -/
def sides_are_told : Bool :=
  let side := "@fragment fn f(@builtin(front_facing) is: bool) -> @location(0) u32 { return select(2u, 1u, is); }"
  let strip (p : RenderPipeline) : RenderPipeline := { p with topology := .triangleStrip }
  let turned := "vec4f(-1, 1, 0, 1), vec4f(1, 1, 0, 1), vec4f(-1, -1, 0, 1), vec4f(1, -1, 0, 1)"
  colorOf (drawn square side 4 strip) = some (List.replicate 16 1) ∧ colorOf (drawn turned side 4 strip) = some (List.replicate 16 2) ∧
  colorOf (drawn turned side 4 fun p => { strip p with isCounterClockwise := false }) = some (List.replicate 16 1) ∧
  colorOf (drawn turned side 4 fun p => { strip p with cull := .back }) = some (List.replicate 16 0) ∧ colorOf (drawn turned side 4 fun p => { strip p with cull := .front }) = some (List.replicate 16 2)

#guard sides_are_told

/-- spec 067 FR6: positions in the framebuffer, vertex, instance and primitive indices, flat and interpolated inputs are those of WGSL §13.3.1. -/
def inputs_are_given : Bool :=
  let strip (p : RenderPipeline) : RenderPipeline := { p with topology := .triangleStrip }
  let place := "@fragment fn f(@builtin(position) p: vec4f) -> @location(0) u32 { return u32(p.x) + 10 * u32(p.y); }"
  let io := "struct Out { @builtin(position) p: vec4f, @location(0) @interpolate(flat) n: u32, @location(1) x: f32 }
    @vertex fn v(@builtin(vertex_index) i: u32, @builtin(instance_index) k: u32) -> Out { let p = array(vec4f(-1, 1, 0, 1), vec4f(-1, -1, 0, 1), vec4f(2, 2, 0, 2), vec4f(2, -2, 0, 2))[i]; return Out(p, i + 10 * k, p.x / p.w * 100); }"
  let flat := "@fragment fn f(@location(0) @interpolate(flat) n: u32) -> @location(0) u32 { return n; }"
  let smooth := "@fragment fn f(@location(1) x: f32) -> @location(0) u32 { return u32(x + 101); }"
  colorOf (drawn square place 4 strip) = some [0, 1, 2, 3, 10, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33] ∧
  -- The first vertex of the second triangle of a strip is the third one, and the second instance is drawn over the first.
  (colorOf (drawn io flat 4 strip (call := fun c => { c with instanceCount := 2, firstInstance := 3 }))).any (fun all => all.eraseDups.all fun n => n = 40 ∨ n = 42) ∧
  -- With a `w` of 2 at the right the number does not go evenly over the screen.
  (colorOf (drawn io smooth 4 strip)).any fun all => all.all fun n => n ≤ 201

#guard inputs_are_given

/-- spec 067 FR7: depths and stencils are compared and written, and a color only comes behind both tests. -/
def tests_decide_what_is_written : Bool :=
  let strip (p : RenderPipeline) : RenderPipeline := { p with topology := .triangleStrip }
  let depth := target (.ofAspect .«32float») 4 1 (binary32.bitsOf (twoTo (-1)))
  let stencil := target (.of [('r', .«8uint»)] (.u32, [.channel 'r', .constant 0, .constant 0, .constant 1])) 4 1 3
  let slanted := "vec4f(-1, 1, 0, 1), vec4f(-1, -1, 0, 1), vec4f(1, 1, 1, 1), vec4f(1, -1, 1, 1)"
  let run (state : DepthStencilState) := drawn slanted one 4 (fun p => { strip p with depthStencil := some state }) { depth := some depth, stencil := some stencil } id (fun s => { s with stencilReference := 3 })
  -- The depth goes from 1/8 to 7/8 over the four pixels of a row.
  colorOf (run { depthCompare := .less }) = some [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0] ∧
  ((run { depthCompare := .less, depthWrites := true }).bind (·.attachments.depthStencil.depth)).map (fun a => (bitsIn a).take 4 |>.map fun n => (binary32.ofBits n).map (·.toRat)) =
    some [some (1 / 8), some (3 / 8), some (1 / 2), some (1 / 2)] ∧
  ((run { depthCompare := .less, front := { compare := .equal, pass := .incrementClamp, depthFail := .zero } }).bind (·.attachments.depthStencil.stencil)).map (fun a => (bitsIn a).take 4) = some [4, 4, 0, 0] ∧
  ((run { front := { compare := .less, fail := .invert } }).bind (·.attachments.depthStencil.stencil)).map (fun a => (bitsIn a).take 2) = some [252, 252] ∧
  colorOf (run { front := { compare := .less } }) = some (List.replicate 16 0) ∧
  -- Where the stencil test fails, no depth is written either (`docs/spec-issues/webgpu-rasterization.md`, row 5).
  ((run { depthWrites := true, front := { compare := .less } }).bind (·.attachments.depthStencil.depth)).map (fun a => (bitsIn a).take 4 |>.map fun n => (binary32.ofBits n).map (·.toRat)) =
    some [some (1 / 2), some (1 / 2), some (1 / 2), some (1 / 2)]

#guard tests_decide_what_is_written

/-- spec 067 FR7: a point is never culled, and so its operation on the stencil is done with every `cullMode` (`docs/spec-issues/webgpu-rasterization.md`, row 7). Of a triangle it is done where the triangle is not culled. -/
def points_write_the_stencil : Bool :=
  let stencil := target (.of [('r', .«8uint»)] (.u32, [.channel 'r', .constant 0, .constant 0, .constant 1])) 4 1 3
  let left (topology : Topology) (cull : Cull) (state : DepthStencilState) : Option Nat :=
    ((drawn square one 3 (fun p => { p with topology, cull, depthStencil := some state }) { stencil := some stencil } id (fun s => { s with stencilReference := 7 })).bind (·.attachments.depthStencil.stencil)).bind fun a =>
      some ((bitsIn a).foldl max 0)
  let front : DepthStencilState := { front := { pass := .replace } }
  let back : DepthStencilState := { back := { pass := .replace } }
  ([.none, .front, .back] : List Cull).all (fun cull => left .pointList cull front = some 7 ∧ left .pointList cull back = some 3) ∧
  left .triangleList .none front = some 7 ∧ left .triangleList .front front = some 3 ∧ left .triangleList .back front = some 7 ∧ left .triangleList .none back = some 3

#guard points_write_the_stencil

/-- spec 067 FR6: of two triangles beside each other every pixel runs the shader once, also where both could have it: what only another rasterizer has writes nothing. -/
def edges_run_once : Bool :=
  let count := "@group(0) @binding(0) var<storage, read_write> n: atomic<u32>; @fragment fn f() -> @location(0) u32 { atomicAdd(&n, 1u); return 1; }"
  let o := drawn square count 4 (fun p => { p with topology := .triangleStrip }) (state := fun s => { s with bindings := [((0, 0), .buffer (.zero 4))] })
  o.any fun o => match o.bindings with
    | [(_, .buffer b)] => (b.bitsAt 0).value = 16
    | _ => false

#guard edges_run_once

/-- spec 067 FR7: a depth bias is as large as the greatest depth of the primitive asks, of what clipping leaves of it (§10.3.6, §23.2.4): two corners are at depth ¼, and the third would be at 8. -/
def biases_go_by_the_clipped_primitive : Bool :=
  let run (vertices : String) (bias : Int) : Option Nat := do
    let depth := target (.ofAspect .«32float») 4 1 0
    let o ← drawn vertices one 3 (fun p => { p with depthStencil := some { depthCompare := .always, depthWrites := true, bias } }) { depth := some depth }
    (bitsIn (← o.attachments.depthStencil.depth)).head?
  let deep := "vec4f(-1, 1, 0.25, 1), vec4f(-1, -1, 0.25, 1), vec4f(3, 1, 8, 1)"
  let flat := "vec4f(-1, 1, 0.25, 1), vec4f(-1, -1, 0.25, 1), vec4f(3, 1, 0.25, 1)"
  let units (all : String) (bias : Int) : Option Rat := do
    let of (n : Nat) : Option Rat := (binary32.ofBits n).map (·.toRat)
    return ((← of (← run all bias)) - (← of (← run all 0))) * 2 ^ 25
  units deep 1 = some 4 ∧ units deep 2 = some 8 ∧ units flat 1 = some 1

#guard biases_go_by_the_clipped_primitive

/-- spec 067 FR7: colors are blended by the factors and the operation, and only the channels of the mask change. -/
def colors_are_blended : Bool :=
  let vertex := stageOf (positions square) "v"
  let run (color : String) (t : ColorTarget) (before : Nat) : Option (List Rat) := do
    let fragment ← stageOf s!"@fragment fn f() -> @location(0) vec4f \{ return vec4f({color}); }" "f"
    let p : RenderPipeline := { vertex := ← vertex, fragment := some fragment, topology := .triangleStrip, targets := [some t] }
    let s : RenderState := { viewport := { width := 4, height := 4 }, scissor := ((1, 1), (2, 2)), blendConstant := [twoTo (-1), 0, 0, 0] }
    let o := draw p s { count := 4 } { colors := [some (target (.ofFormat .rgba8unorm) 4 1 before)] }
    let a ← o.attachments.colors.head?.join
    return ((a.image.read? { x := 1, y := 1 }).getD []).map fun | .float (.finite x) _ _ => (roundEven (x * 255) : Rat) | _ => -1
  let over : BlendComponent := { source := .srcAlpha, destination := .oneMinusSrcAlpha }
  run "1, 0.2, 0, 1" {} 0 = some [255, 51, 0, 255] ∧ run "1, 0.2, 0, 0.6" { blend := some (over, over) } 0xFF0000FF = some [255, 31, 0, 194] ∧
  run "1, 0, 1, 0" { writeMask := 5 } 0x11223344 = some [255, 0x33, 255, 0x11] ∧ run "0.2, 0.2, 0.2, 0.2" { blend := some ({ operation := .max, destination := .one }, { source := .constant }) } 0x00FF0010 = some [51, 51, 255, 0] ∧
  run "0.4, 0.4, 0.4, 1" { blend := some ({ operation := .reverseSubtract, destination := .one }, {}) } 0x00FFFFFF = some [153, 153, 153, 255]

#guard colors_are_blended

/-- spec 067 FR6: with four samples a pixel is covered in part, and masks take samples away. -/
def samples_are_covered : Bool :=
  let half := "vec4f(-1, 1, 0, 1), vec4f(-1, -1, 0, 1), vec4f(-0.75, 1, 0, 1), vec4f(-0.75, -1, 0, 1)"
  let run (vertices fragment : String) (change : RenderPipeline → RenderPipeline := id) := (colorOf (drawn vertices fragment 4 fun p => change { p with topology := .triangleStrip, samples := 4 })).map (·.take 8)
  -- The samples with x of 3/8 and 1/8 are in the left half of the first pixel.
  run half one = some [1, 0, 1, 0, 0, 0, 0, 0] ∧ run square one (fun p => { p with sampleMask := 6 }) = some [0, 1, 1, 0, 0, 1, 1, 0] ∧
  run square "@fragment fn f(@builtin(sample_index) i: u32) -> @location(0) u32 { return i + 1; }" = some [1, 2, 3, 4, 1, 2, 3, 4] ∧
  run square "struct Out { @builtin(sample_mask) m: u32, @location(0) c: u32 } @fragment fn f(@builtin(sample_mask) m: u32) -> Out { return Out(m & 3u, 7); }" = some [7, 7, 0, 0, 7, 7, 0, 0]

#guard samples_are_covered

/-- spec 067 FR5, FR6: a draw goes batch by batch, and each vertex that a batch needs has its place there, so that a strip which goes on in the next one is the strip that it was; and the vertices that are in no
primitive run as well. 1,030 points are two batches: the last one is drawn over the others, and each vertex adds to what the fragment shader counts. -/
def draws_go_batch_by_batch : Bool :=
  let lists := [[7, 8, 9, 7, 10], [3, 4]]
  let batches := batchesOf .triangleStrip lists 2
  batches.map (fun b => (b.primitives, b.indices)) = [([([7, 8, 9], 0), ([9, 8, 7], 1)], #[7, 8, 9]), ([([9, 7, 10], 2)], #[9, 7, 10]), ([], #[3, 4])] ∧
  batches.all (fun b => b.indices.toList.zipIdx.all fun (v, place) => b.places[v]? = some place) ∧
  let points := "@vertex fn v(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f { return vec4f(f32(i % 4) / 2 - 0.75, 0.75, 0, 1); }"
  let count := "enable primitive_index; @group(0) @binding(0) var<storage, read_write> n: atomic<u32>; @fragment fn f(@builtin(primitive_index) i: u32) -> @location(0) u32 { atomicAdd(&n, 1u); return i; }"
  let o := drawn points count 1030 (fun p => { p with topology := .pointList }) (state := fun s => { s with bindings := [((0, 0), .buffer (.zero 4))] })
  (colorOf o).map (·.take 4) = some [1028, 1029, 1026, 1027] ∧ o.any fun o => match o.bindings with
    | [(_, .buffer b)] => (b.bitsAt 0).value = 1030
    | _ => false

#guard draws_go_batch_by_batch

/-- spec 067 FR13: a pixel whose middle is on an edge can be covered or not, and other outputs are outside. -/
def edges_are_free : Bool :=
  let o := drawn "vec4f(-1, 1, 0, 1), vec4f(-1, -1, 0, 1), vec4f(1, 1, 0, 1)" one 3
  let check (all : List Nat) : Option Verdict := o.bind fun o => (o.attachments.colors.head?.join).map fun a => o.check a all.toArray
  check [1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] = some .consistentWithBounds ∧ check [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0] = some .consistentWithBounds ∧
  check [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0] = some (.outside 7) ∧ check [0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0] = some (.outside 0)

#guard edges_are_free

end Shaders.Test.Render
