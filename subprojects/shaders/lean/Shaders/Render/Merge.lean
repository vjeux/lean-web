import Shaders.Render.Fragment
import Shaders.Wgsl.Numeric

/-!
# Output merging

WebGPU §23.2.7 to §23.2.11: which samples of an attachment a fragment changes, and to what: the masks, the tests of depth and stencil, blending, and the write.
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-! ## The state of a pipeline (§10.3.5, §10.3.6) -/

/-- “GPUBlendFactor defines how either a source or destination blend factors is calculated”. -/
inductive BlendFactor where
  | zero | one | src | oneMinusSrc | srcAlpha | oneMinusSrcAlpha | dst | oneMinusDst | dstAlpha | oneMinusDstAlpha | srcAlphaSaturated | constant | oneMinusConstant | src1 | oneMinusSrc1 | src1Alpha | oneMinusSrc1Alpha
deriving DecidableEq, Repr, Inhabited

/-- “GPUBlendOperation defines the algorithm used to combine source and destination blend factors”. -/
inductive BlendOperation where
  | add | subtract | reverseSubtract | min | max
deriving DecidableEq, Repr, Inhabited

/-- `GPUBlendComponent`, “which describe how the color or alpha components of a fragment are blended”. -/
structure BlendComponent where
  operation : BlendOperation := .add
  source : BlendFactor := .one
  destination : BlendFactor := .zero
deriving DecidableEq, Repr, Inhabited

/-- §10.3.6: “GPUStencilOperation defines the following operations”. -/
inductive StencilOperation where
  | keep | zero | replace | invert | incrementClamp | decrementClamp | incrementWrap | decrementWrap
deriving DecidableEq, Repr, Inhabited

/-- `GPUStencilFaceState`, “which describe how stencil comparisons and operations are performed”. -/
structure StencilFace where
  compare : CompareFunction := .always
  fail : StencilOperation := .keep
  depthFail : StencilOperation := .keep
  pass : StencilOperation := .keep
deriving DecidableEq, Repr, Inhabited

/-- `GPUDepthStencilState`, “which describe how a GPURenderPipeline will affect a render pass's depthStencilAttachment”. -/
structure DepthStencilState where
  depthWrites : Bool := false
  depthCompare : CompareFunction := .always
  front : StencilFace := {}
  back : StencilFace := {}
  readMask : Nat := 0xFFFFFFFF
  writeMask : Nat := 0xFFFFFFFF
  /-- A whole number in WebGPU, and any in OpenGL ES. -/
  bias : Dyadic := 0
  biasSlopeScale : Dyadic := 0
  biasClamp : Dyadic := 0
deriving Repr, Inhabited

/-- `GPUColorTargetState`: the blending of an attachment, and the “Bitmask controlling which channels are written to when drawing to this color target.” -/
structure ColorTarget where
  blend : Option (BlendComponent × BlendComponent) := none
  writeMask : Nat := 0xF
deriving Repr, Inhabited

/-! ## Attachments -/

/-- An attachment, with the coverage of a grid by its samples. -/
structure Attachment where
  image : Image
  level : Nat := 0
  layer : Nat := 0
deriving Repr, Inhabited

/-- “depthStencilAttachment”: the image of its depth aspect, and that of its stencil aspect. -/
structure DepthStencil where
  depth : Option Attachment := none
  stencil : Option Attachment := none
deriving Repr, Inhabited

def Attachment.address (a : Attachment) (pixel : Int × Int) (sample : Nat) : Address := { level := a.level, layer := a.layer, x := pixel.1, y := pixel.2, sample }

/-- One texel instead of another, where it is not sure which. -/
def joinTexels (l : TexelFormatLayout) (a b : Texel) : Texel := .codes ((l.codes a).zip (l.codes b) |>.map fun (x, y) => ⟨x.value, min x.low y.low, max x.high y.high⟩)

/-- Write a texel, or leave it. -/
def Attachment.put (a : Attachment) (pixel : Int × Int) (sample : Nat) (is : Decision) (texel : Texel) : Attachment :=
  let address := a.address pixel sample
  match a.image.texel? address with
  | none => a
  | some old => if !is.isPossible then a else { a with image := a.image.set address (is.choose (joinTexels a.image.layout) texel old) }

/-! ## Depth and stencil -/

/-- `compare fragment`: “If attachment is undefined or does not have aspect, return true.” “Return true if comparing value with attachmentValue using compareFunc succeeds, and false otherwise.” -/
def compareFragment (f : CompareFunction) (value stored : Approx) : Decision :=
  -- The integers of a stencil are compared as numbers too.
  let number : Approx → Approx
    | .int n low high => .float (.finite (n : Dyadic)) (some ⟨(low : Dyadic), (high : Dyadic)⟩) none
    | x => x
  .ofApprox (f.test (number value) (number stored))

/-- The biased depth of a fragment (§10.3.6): “Let r be the minimum positive representable value > 0 in the format converted to a 32-bit float. Let maxDepthSlope be the maximum of the horizontal and vertical slopes of the fragment's depth
value.” “Constant depth bias added to each triangle fragment.” “max depth in primitive” is that of the primitive that is rasterized, which clipping can have made smaller: it's at least the depth of this fragment. Reading (`docs/spec-issues/webgpu-rasterization.md`): `2^(exp(max depth in primitive) - r)` for a floating point format takes the number of its fraction bits for r. -/
def biasedDepth (s : DepthStencilState) (depth : TexelFormatLayout) (p : Primitive) (vp : Viewport) (most : Number) (z : Number) : Number :=
  if !p.shape.isPolygon ∨ (s.bias = 0 ∧ s.biasSlopeScale = 0) then z
  else
    let isFloat := depth.channels.any fun (_, _, c) => c.stored.format?.isSome
    let bits := (depth.channels.head?.map (·.2.2.bits)).getD 32
    -- “If format is a unorm format”, “Otherwise, if format is a float format”.
    let unit : Number := if isFloat then
        let of (x : Dyadic) : Dyadic := match exponent x with | some e => twoTo (e - 23) | none => 0
        ⟨of most.value, ⟨of (least most.range.low z.range.low), of most.range.high⟩⟩
      else let r := quotient 64 1 (2 ^ bits - 1 : Nat); ⟨r.middle, r⟩
    let slope := p.shape.slope.times (vp.maxDepth - vp.minDepth)
    let bias := (unit.times s.bias).add (slope.times s.biasSlopeScale)
    -- “If state.depthBiasClamp > 0: Set bias to min(state.depthBiasClamp, bias). Otherwise, if state.depthBiasClamp < 0: Set bias to max(state.depthBiasClamp, bias).”
    let held (x : Dyadic) : Dyadic := if s.biasClamp > 0 then least s.biasClamp x else if s.biasClamp < 0 then greatest s.biasClamp x else x
    let error := bias.range.abs.high * twoTo (-20)
    z.add ⟨held bias.value, (bias.range.widen error).rising held⟩

/-- What a stencil operation makes of the value that is there, in the bits of the attachment. -/
def StencilOperation.apply (op : StencilOperation) (bits : Nat) (reference stored : Approx) : Approx :=
  let most : Int := 2 ^ bits - 1
  let each (f : Int → Int) (isRising : Bool) : Approx := match stored with
    | .int n low high => if isRising then .int (f n) (f low) (f high) else .int (f n) (f high) (f low)
    | x => x
  -- A number that goes around the end can be any if it is not known.
  let around (f : Int → Int) : Approx := match stored with
    | .int n low high => if low = high then .ofInt (f n) else .int (f n) 0 most
    | x => x
  match op with
  | .keep => stored
  | .zero => .ofInt 0
  | .replace => match reference with
    | .int n _ _ => .ofInt (n % (most + 1))
    | x => x
  | .invert => each (most - ·) false
  | .incrementClamp => each (fun n => min most (n + 1)) true
  | .decrementClamp => each (fun n => max 0 (n - 1)) true
  | .incrementWrap => around fun n => (n + 1) % (most + 1)
  | .decrementWrap => around fun n => (n - 1) % (most + 1)

/-- A stencil value with some of its bits changed: “Bitmask controlling which depthStencilAttachment stencil value bits are written to when performing stencil operations.” -/
private def masked (mask bits : Nat) (new old : Approx) : Approx := match new, old with
  | .int n low high, .int o low' high' =>
    let mask := mask % 2 ^ bits
    if mask = 2 ^ bits - 1 then new
    else
      let one := (Nat.land n.toNat mask + Nat.land o.toNat (2 ^ bits - 1 - mask) : Nat)
      if low = high ∧ low' = high' then .ofInt one else .int one 0 (2 ^ bits - 1)
  | _, _ => new

/-- “stencilReadMask: Bitmask controlling which depthStencilAttachment stencil value bits are read when performing stencil comparison tests.” -/
private def read (mask : Nat) : Approx → Approx
  | .int n low high => if low = high then .ofInt (Nat.land n.toNat mask : Nat) else .int (Nat.land n.toNat mask : Nat) 0 mask
  | x => x

/-! ## Blending (§10.3.5.1) -/

/-- What a blend can read. -/
structure BlendInputs where
  source : List Approx
  second : List Approx
  destination : List Approx
  constant : List Approx

/-- An operation on `f32`, with what its rounding can make of it. No text says how exactly a blend is computed. -/
private def compute (name : String) (a b : Approx) : Approx := match evaluate { isEarly := false } name [.scalar .f32 a, .scalar .f32 b] with
  | .ok (.scalar _ x) => x
  | _ => .any .f32

/-- “Blend factor RGBA components”. -/
def BlendFactor.of (f : BlendFactor) (i : BlendInputs) (component : Nat) : Approx :=
  let one : Approx := .ofFloat 1
  let at_ (all : List Approx) (n : Nat) : Approx := all.getD n (.any .f32)
  let minus (x : Approx) : Approx := compute "-" one x
  match f with
  | .zero => .ofFloat 0
  | .one => one
  | .src => at_ i.source component
  | .oneMinusSrc => minus (at_ i.source component)
  | .srcAlpha => at_ i.source 3
  | .oneMinusSrcAlpha => minus (at_ i.source 3)
  | .dst => at_ i.destination component
  | .oneMinusDst => minus (at_ i.destination component)
  | .dstAlpha => at_ i.destination 3
  | .oneMinusDstAlpha => minus (at_ i.destination 3)
  -- “(min(A_src, 1 - A_dst), min(A_src, 1 - A_dst), min(A_src, 1 - A_dst), 1)”
  | .srcAlphaSaturated => if component = 3 then one else compute "min" (at_ i.source 3) (minus (at_ i.destination 3))
  | .constant => at_ i.constant component
  | .oneMinusConstant => minus (at_ i.constant component)
  | .src1 => at_ i.second component
  | .oneMinusSrc1 => minus (at_ i.second component)
  | .src1Alpha => at_ i.second 3
  | .oneMinusSrc1Alpha => minus (at_ i.second 3)

/-- “RGBA Components” of an operation, for one of them. -/
def BlendComponent.of (b : BlendComponent) (i : BlendInputs) (component : Nat) : Approx :=
  let source := i.source.getD component (.any .f32)
  let destination := i.destination.getD component (.any .f32)
  let s := compute "*" source (b.source.of i component)
  let d := compute "*" destination (b.destination.of i component)
  let settled : Approx → Approx
    | .float v range _ => .float v range none
    | x => x
  settled (match b.operation with
    | .add => compute "+" s d
    | .subtract => compute "-" s d
    | .reverseSubtract => compute "-" d s
    | .min => compute "min" source destination
    | .max => compute "max" source destination)

/-- The number that a normalized attachment can have for a color: between 0 and 1, or between -1 and 1, before it is blended and after. -/
private def clampFor (l : TexelFormatLayout) (letter : Char) (x : Approx) : Approx := match (((l.channels.find? (·.1 = letter)).map (·.2.2.written)).getD .itself : Written), x with
  | .within low high, .float v range _ =>
    let held (x : Dyadic) : Dyadic := greatest (low : Dyadic) (least (high : Dyadic) x)
    let v := match v with | .finite x => .finite (held x) | v => v
    .float v (some ((range.getD ⟨(low : Dyadic), (high : Dyadic)⟩).rising held)) none
  | _, x => x

/-- The color that an attachment gets. “If targetDesc.blend is provided”: “Set the RGB components of color to the value computed by performing the operation described by colorBlend.operation with the values described by colorBlend.srcFactor and
colorBlend.dstFactor. Set the alpha component of color to the value computed by performing the operation described by alphaBlend.operation with the values described by alphaBlend.srcFactor and alphaBlend.dstFactor.” Only the channels of the
`writeMask` change. -/
def blended (t : ColorTarget) (l : TexelFormatLayout) (constant : List Approx) (color second : List Approx) (old : Texel) : Texel :=
  let letters := ['r', 'g', 'b', 'a']
  -- “Color currently in the color attachment. Missing green/blue/alpha channels default to 0, 0, 1, respectively.”
  let destination := l.read old
  let new := match t.blend with
    | none => color
    | some (rgb, alpha) =>
      let clamped (all : List Approx) : List Approx := (letters.zip all).map fun (letter, x) => clampFor l letter x
      let i : BlendInputs := { source := clamped color, second := clamped second, destination, constant := clamped constant }
      (List.range 4).map fun n => if n = 3 then alpha.of i n else rgb.of i n
  let codes := match l.write new with
    | .codes all => all
    | _ => []
  .codes (((l.channels.zip codes).zip (l.codes old)).map fun (((letter, _, _), new), old) => if t.writeMask.testBit ((letters.idxOf? letter).getD 4) then new else old)

/-! ## A fragment -/

/-- What a draw needs of the pipeline and the pass, for output merging. -/
structure MergeState where
  targets : List (Option ColorTarget)
  depthStencil : Option DepthStencilState := none
  /-- “mask: Mask determining which samples are written to.” -/
  sampleMask : Nat := 0xFFFFFFFF
  alphaToCoverage : Bool := false
  /-- “state.[[blendConstant]]” -/
  blendConstant : List Dyadic := [0, 0, 0, 0]
  stencilReference : Nat := 0
  viewport : Viewport
  latitude : Latitude := {}
  /-- The depths that a fragment is held between, if they are not those of the viewport. OpenGL ES has 0 and 1 (its 3.0, §3.6.2 and §3.9.2.3). -/
  depths : Option (Dyadic × Dyadic) := none
  /-- `SAMPLE_COVERAGE_VALUE` and `SAMPLE_COVERAGE_INVERT` of OpenGL ES (its 3.0, §4.1.3): a share of the samples that are written. -/
  coverage : Option (Dyadic × Bool) := none
deriving Repr, Inhabited

/-- “render attachments”, with what is counted. -/
structure Attachments where
  colors : List (Option Attachment)
  depthStencil : DepthStencil := {}
  /-- How many samples passed all tests, for an occlusion query (§20.2): the number that is taken, and the least and the greatest. -/
  passed : Int × Int × Int := (0, 0, 0)
deriving Repr, Inhabited

/-- A color with four components. A shader's output can have fewer. -/
private def fourOf : Option Value → List Approx
  | some v =>
    let all := v.scalars
    let s := (all.head?.map (·.1)).getD .f32
    let one : Approx := if s.isInteger then .ofInt 1 else .ofFloat 1
    all.map (·.2) ++ (([.zero s, .zero s, .zero s, one] : List Approx).drop all.length)
  | none => List.replicate 4 (.any .f32)

/-- §23.2.9: “if alpha ≤ 0.0, the result is 0x0. if alpha ≥ 1.0, the result is 0xFFFFFFFF. intermediate alpha values should result in a proportionate number of bits set to 1 in the mask.” The first samples are taken here, and any other can be. -/
def alphaMask (alpha : Approx) (count sample : Nat) : Decision := match alpha with
  | .float (.finite a) range _ =>
    let share := roundEven (a * (count : Dyadic))
    { holds := (sample : Int) < share, isSure := range.any fun i => i.high ≤ 0 ∨ 1 ≤ i.low }
  | _ => { holds := true, isSure := false }

/-- `process depth stencil` and `process color attachments`, for one sample of a fragment. -/
def mergeSample (m : MergeState) (primitives : Array Primitive) (f : Fragment) (sample : Nat) (is : Decision) (all : Attachments) : Attachments :=
  match primitives[f.primitive]? with
  | none => all
  | some p =>
    let count := f.samples.length
    -- §23.2.11: “The final sample mask for a pixel is computed as: rasterization mask & mask & shader-output mask.” “Only the lower count bits of the mask are considered.” “If the least-significant bit at position N of the final sample mask has
    -- value of "0", the sample color outputs (corresponding to sample N) to all attachments of the fragment shader are discarded. Also, no depth test or stencil operations are executed on the relevant samples of the depth-stencil attachment.”
    let color := fourOf (f.colors.lookup (0, 0))
    -- “If the builtin is not output from the fragment shader, and alphaToCoverageEnabled is enabled, the shader-output mask becomes the alpha-to-coverage mask. Otherwise, it defaults to 0xFFFFFFFF.”
    let shader : Decision := match f.mask with
      | some (.int n low high) => { holds := n.toNat.testBit sample, isSure := low = high }
      | some _ => { holds := true, isSure := false }
      | none => if m.alphaToCoverage then alphaMask (color.getD 3 (.any .f32)) count sample else { holds := true }
    let share : Decision := match m.coverage with
      | some (value, isInverted) => let d := alphaMask (.ofFloat value) count sample; if isInverted then { d with holds := !d.holds } else d
      | none => { holds := true }
    let is := ((is.and { holds := m.sampleMask.testBit sample }).and shader).and share
    if !is.isPossible then all
    else
      let (x, y) := (samplePositions count).getD sample (twoTo (-1), twoTo (-1))
      let state := m.depthStencil.getD {}
      let depth := all.depthStencil.depth
      let stencil := all.depthStencil.stencil
      -- The depth of the sample: that of the shader, which is held in the viewport's range, or that of the primitive.
      let own := p.depth m.viewport ((f.pixel.1 : Dyadic) + x) ((f.pixel.2 : Dyadic) + y)
      let z : Approx := match f.depth with
        | some (z, none) => z
        -- WGSL §13.3.1.1.2: “If the shader returns a depth value that violates the depth mode promise, then an indeterminate depth value may be used instead.” The promise is about “the original depth of the fragment”.
        | some (z, some mode) =>
          let isKept := ((own.map (·.toApprox)).map fun original => compareFragment (match mode with | .less => .lessEqual | .greater => .greaterEqual) z original).getD { holds := true, isSure := false }
          if isKept.holds ∧ isKept.isSure then z else z.unsure .f32
        | none => match own with
          | none => .any .f32
          | some z => match depth with
            | none => z.toApprox
            | some a =>
              (biasedDepth state a.image.layout p m.viewport (m.viewport.depthOf p.shape.greatestDepth) z).toApprox
      -- “Set fragment.depth to clamp(value, vp.minDepth, vp.maxDepth).” “The depth input to this stage, if any, is clamped to the current [[viewport]] depth range (regardless of whether the fragment shader stage writes the frag_depth builtin).”
      let z : Approx := match z with
        | .float v range _ =>
          let (low, high) := m.depths.getD (m.viewport.minDepth, m.viewport.maxDepth)
          let held (x : Dyadic) : Dyadic := greatest low (least high x)
          let v := match v with | .finite x => .finite (held x) | _ => .finite low
          .float v (some (range.elim ⟨low, high⟩ fun i => i.rising held)) none
        | x => x
      let stored (a : Attachment) : Approx := ((a.image.read? (a.address f.pixel sample)).bind (·.head?)).getD (.any .f32)
      -- What is compared is the depth as the attachment would have it.
      let compared (a : Attachment) : Approx := ((a.image.layout.read (a.image.layout.write [z])).head?).getD z
      let depthPassed : Decision := match depth with
        | some a => compareFragment state.depthCompare (compared a) (stored a)
        | none => { holds := true }
      -- “Set stencilState to depthStencilDesc?.stencilFront if rp.frontFacing is true and depthStencilDesc?.stencilBack otherwise.” Where it is not sure which it is, either can be used.
      let isFront := p.isFront
      let face := if isFront.holds then state.front else state.back
      let bits := (stencil.bind fun a => a.image.layout.channels.head?.map (·.2.2.bits)).getD 8
      let reference : Approx := .ofInt (m.stencilReference % 2 ^ bits : Nat)
      let stencilPassed : Decision := match stencil with
        | some a =>
          let d := compareFragment face.compare (read state.readMask reference) (read state.readMask (stored a))
          if isFront.isSure ∨ state.front = state.back then d else { d with isSure := false }
        | none => { holds := true }
      let stencil := stencil.map fun a =>
        let old := stored a
        -- “If fragment.stencilPassed is false: Let stencilOp be stencilState.failOp. Otherwise, if fragment.depthPassed is false: Let stencilOp be stencilState.depthFailOp. Otherwise: Let stencilOp be stencilState.passOp.”
        let after (op : StencilOperation) : Approx := masked state.writeMask bits (op.apply bits reference old) old
        let join (a b : Approx) : Approx := a.join .u32 b
        let new := stencilPassed.choose join (depthPassed.choose join (after face.pass) (after face.depthFail)) (after face.fail)
        let new := if isFront.isSure ∨ state.front = state.back then new else new.unsure .u32
        a.put f.pixel sample is (a.image.layout.write [new])
      -- “If pipeline.[[writesDepth]] is true and fragment.depthPassed is true: Set the value of the depth aspect of state.[[depthStencilAttachment]] at fragment.destination to fragment.depth.” The words
      -- say nothing of the stencil test there.
      let passed := (is.and depthPassed).and stencilPassed
      let depth := depth.map fun a => if state.depthWrites then a.put f.pixel sample (if m.latitude.depthNeedsStencil then passed else is.and depthPassed) (a.image.layout.write [z]) else a
      -- “If fragment.depthPassed is false or fragment.stencilPassed is false, return.”
      let colors := all.colors.zipIdx.map fun (a, i) => match a, (m.targets.getD i none) with
        | some a, some t => match f.colors.lookup (i, 0), a.image.texel? (a.address f.pixel sample) with
          | some v, some old =>
            let texel := blended t a.image.layout (m.blendConstant.map .ofFloat) (fourOf v) (fourOf (f.colors.lookup (i, 1))) old
            some (a.put f.pixel sample passed texel)
          | _, _ => some a
        | a, _ => a
      let (n, low, high) := all.passed
      { colors, depthStencil := { depth, stencil }
        passed := (if passed.holds then n + 1 else n, if passed.holds ∧ passed.isSure then low + 1 else low, if passed.isPossible then high + 1 else high) }

/-- What a fragment changes. Its samples are not changed by one another. -/
def merge (m : MergeState) (primitives : Array Primitive) (f : Fragment) (all : Attachments) : Attachments :=
  f.samples.zipIdx.foldl (fun all (is, sample) => mergeSample m primitives f sample is all) all

end Shaders.Render
