import Shaders.Render.Names
import Shaders.Run.Device
import Shaders.Wgsl.Blocks
import Shaders.Wgsl.Formats

/-!
# The textures of the device for the tests

A texture is kept as the texels of its subresources, each of which is an image of one level, one layer and one aspect (WebGPU §6.1). What a shader has a handle to is made of them for each dispatch and
each draw, and what it writes is put back. The bytes come and go as rows of texel blocks, without padding between them: who asks knows how a buffer is laid out.
-/

namespace Shaders.Run

open Protocol (Json)
open Shaders.Wgsl Shaders.Render Raster.Real

/-- The aspect of a subresource, with the format that it has by itself (§26.1.2.1, “aspect-specific format”). -/
structure Aspect where
  name : String
  format : String
deriving DecidableEq, Repr, Inhabited

/-- The aspects of a format, and those of its views. -/
def aspectsOf (format : String) : List Aspect := match format with
  | "depth24plus-stencil8" => [⟨"depth-only", "depth24plus"⟩, ⟨"stencil-only", "stencil8"⟩]
  | "depth32float-stencil8" => [⟨"depth-only", "depth32float"⟩, ⟨"stencil-only", "stencil8"⟩]
  | "stencil8" => [⟨"stencil-only", "stencil8"⟩]
  | "depth16unorm" | "depth24plus" | "depth32float" => [⟨"depth-only", format⟩]
  | _ => [⟨"all", format⟩]

/-- One aspect of one layer of one level: the size in texels, and what is in it. A format with blocks has its bytes, and what they decode to is read from them. -/
structure Plane where
  size : Nat × Nat × Nat
  /-- The texels, the samples of each beside each other; of a format with blocks the blocks, each with the number that its bytes are. -/
  texels : Array Texel
deriving Inhabited

/-- What a texture has at first in each place: “zero” for a texture that nothing has written (§6.1). -/
def Plane.blank (format : String) (size : Nat × Nat × Nat) (samples : Nat) : Plane := match Blocks.named? format with
  | some b =>
    let (columns, rows, slices) := b.size size.1 size.2.1 size.2.2
    { size, texels := .replicate (columns * rows * slices) (.bits 0) }
  | none => { size, texels := .replicate (size.1 * size.2.1 * size.2.2 * samples) (.bits 0) }

/-- `GPUTextureDescriptor` (§6.1.1). -/
structure TextureOf where
  format : String
  size : Nat × Nat × Nat
  /-- "3d": the third size is a depth, and gets less with each level. -/
  isVolume : Bool
  levels : Nat
  samples : Nat
  /-- By level, layer, and the name of the aspect. -/
  planes : Std.HashMap (Nat × Nat × String) Plane

def TextureOf.layers (t : TextureOf) : Nat := if t.isVolume then 1 else t.size.2.2

/-- “Logical miplevel-specific texture extent” (§6.1). -/
def TextureOf.sizeAt (t : TextureOf) (level : Nat) : Nat × Nat × Nat := Image.sizeAt (t.size.1, t.size.2.1, if t.isVolume then t.size.2.2 else 1) level

def TextureOf.blank (format : String) (size : Nat × Nat × Nat) (isVolume : Bool) (levels samples : Nat) : TextureOf :=
  let t : TextureOf := { format, size, isVolume, levels, samples, planes := {} }
  { t with planes := .ofList ((List.range levels).flatMap fun level => (List.range t.layers).flatMap fun layer => (aspectsOf format).map fun a =>
      ((level, layer, a.name), .blank a.format (t.sizeAt level) samples)) }

/-- Where bytes go to or come from: a subresource, and in it the first block and how many there are along each axis. -/
structure Part where
  level : Nat
  layer : Nat
  aspect : Aspect
  first : Nat × Nat × Nat
  count : Nat × Nat × Nat

/-- The numbers of the places of a part among the blocks of its subresource, row after row. -/
def Part.places (p : Part) (columns rows : Nat) : List Nat :=
  (List.range p.count.2.2).flatMap fun z => (List.range p.count.2.1).flatMap fun y => (List.range p.count.1).map fun x => ((p.first.2.2 + z) * rows + p.first.2.1 + y) * columns + p.first.1 + x

/-- How many blocks a subresource has along its rows and how many rows of them, and how many bytes one has. -/
def shapeOf (format : String) (size : Nat × Nat × Nat) (samples : Nat) : Option (Nat × Nat × Nat) := match Blocks.named? format with
  | some b =>
    let (columns, rows, _) := b.size size.1 size.2.1 1
    some (columns, rows, b.bytes)
  | none => (TexelFormatLayout.named? format).map fun l => (size.1 * samples, size.2.1, (l.bits + 7) / 8)

/-- The bytes of a part, block after block. -/
def TextureOf.read (t : TextureOf) (p : Part) : Option ByteArray := do
  let plane ← t.planes[(p.level, p.layer, p.aspect.name)]?
  let (columns, rows, _) ← shapeOf p.aspect.format plane.size t.samples
  let bytes : Texel → List Nat := match Blocks.named? p.aspect.format with
    | some b => fun | .bits n => (List.range b.bytes).map fun i => n / 256 ^ i % 256 | _ => List.replicate b.bytes 0
    | none => ((TexelFormatLayout.named? p.aspect.format).getD default).bytesOf
  return (p.places columns rows).foldl (init := ByteArray.empty) fun out i => (bytes (plane.texels.getD i (.bits 0))).foldl (fun out b => out.push (UInt8.ofNat b)) out

/-- Bytes into a part, block after block. -/
def TextureOf.write (t : TextureOf) (p : Part) (bytes : ByteArray) : Option TextureOf := do
  let plane ← t.planes[(p.level, p.layer, p.aspect.name)]?
  let (columns, rows, width) ← shapeOf p.aspect.format plane.size t.samples
  let texels := (p.places columns rows).zipIdx.foldl (init := plane.texels) fun texels (place, i) =>
    texels.setIfInBounds place (.bits ((List.range width).foldr (fun k n => n * 256 + bytes[i * width + k]!.toNat) 0))
  return { t with planes := t.planes.insert (p.level, p.layer, p.aspect.name) { plane with texels } }

/-! ## Views -/

/-- `GPUTextureViewDescriptor` (§6.2.1), with everything in it. -/
structure View where
  texture : Nat
  format : String
  dimension : Dimension
  aspect : String
  firstLevel : Nat
  levels : Nat
  firstLayer : Nat
  layers : Nat
  swizzle : List ViewChannel
  isFilterable : Bool
deriving DecidableEq
/-- The aspect that a view has of a texture, with the format that the view gives it. -/
def View.aspectOf (v : View) (t : TextureOf) : Option Aspect := do
  let own ← (aspectsOf t.format).find? fun a => v.aspect = "all" ∨ v.aspect = a.name
  return if own.name = "all" then { own with format := v.format } else own

/-- What a shader sees of a view. -/
def View.image (v : View) (t : TextureOf) : Option Image := do
  let aspect ← v.aspectOf t
  let blocks := Blocks.named? aspect.format
  let layout ← if blocks.isSome then some Blocks.layout else TexelFormatLayout.named? aspect.format
  let levels ← (List.range v.levels).mapM fun i => do
    let planes ← (List.range v.layers).mapM fun k => t.planes[(v.firstLevel + i, v.firstLayer + k, aspect.name)]?
    let (w, h, d) := t.sizeAt (v.firstLevel + i)
    let texels := planes.foldl (init := #[]) fun all plane => match blocks with
      | none => all ++ plane.texels
      | some b =>
        let (columns, rows, _) := b.size w h 1
        let each := columns * rows
        (List.range d).foldl (init := all) fun all z => all ++ b.image columns w h ((plane.texels.extract (z * each) ((z + 1) * each)).map fun | .bits n => n | _ => 0)
    return ({ size := (w, h, d), texels } : Level)
  return { layout, dimension := v.dimension, layers := v.layers, samples := t.samples, levels := levels.toArray, isFilterable := v.isFilterable, swizzle := v.swizzle }

/-- An image with each texel as a shader sees it. What some bits stand for takes an exact division, so each number of bits is read once (`texels_are_seen`). -/
def seen (t : Image) : Image :=
  let bits : Texel → Option Nat := fun | .bits n => some n | _ => none
  { t with levels := t.levels.map fun level => { level with texels := mapOnce bits (fun texel => .numbers (t.layout.read texel)) level.texels } }

/-- spec 067 FR9: a shader reads the same of an image that has been seen as of the image itself, at every address, though the same bits are read only once. -/
theorem texels_are_seen (t : Image) (a : Address) : (seen t).read? a = t.read? a := by
  have h (level : Level) : mapOnce (fun | .bits n => some n | _ => none) (fun texel => Texel.numbers (t.layout.read texel)) level.texels = level.texels.map fun texel => .numbers (t.layout.read texel) :=
    mapOnce_eq_map _ _ (fun x y n hx hy => by cases x <;> cases y <;> simp_all) _
  have level (i : Int) : (seen t).level? i = (t.level? i).map fun l => { l with texels := l.texels.map fun texel => .numbers (t.layout.read texel) } := by
    simp only [Image.level?, seen, h]
    split
    · rfl
    · simp
  have place : (seen t).place? a = t.place? a := by
    simp only [Image.place?, level]
    cases t.level? a.level <;> rfl
  simp only [Image.read?, Image.texel?, level, place]
  cases hl : t.level? a.level with
  | none => rfl
  | some l =>
    cases hp : t.place? a with
    | none => rfl
    | some i =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Array.getElem?_map]
      cases l.texels[i]? <;> rfl

/-- The textures of a device by their numbers, with what the shaders of the last draw or dispatch have seen of the views that they read: a test draws a hundred times with the same ones. -/
structure Textures where
  all : Std.HashMap Nat TextureOf := {}
  kept : List (View × Image) := []
  /-- What is kept is of the texture as it is now. -/
  isOfNow : ∀ (v : View) (image : Image), (v, image) ∈ kept → ∃ own, (all[v.texture]?).bind v.image = some own ∧ image = seen own := by simp

namespace Textures

/-- What is kept without the views of a texture, which can be another one now. -/
private def without (t : Textures) (id : Nat) : List (View × Image) := t.kept.filter fun (v, _) => v.texture ≠ id

private theorem without_spec {t : Textures} {id : Nat} {v : View} {image : Image} (h : (v, image) ∈ t.without id) : (v, image) ∈ t.kept ∧ ¬ (id == v.texture) = true := by
  obtain ⟨hm, hi⟩ := List.mem_filter.mp h
  refine ⟨hm, ?_⟩
  simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hi
  simpa using fun e => hi e.symm

/-- A new texture. -/
def insert (t : Textures) (id : Nat) (one : TextureOf) : Textures where
  all := t.all.insert id one
  kept := t.without id
  isOfNow := by
    intro v image h
    obtain ⟨hm, hi⟩ := without_spec h
    rw [Std.HashMap.getElem?_insert, ite_eq_right hi]; exact t.isOfNow v image hm

/-- A texture that changes. -/
def modify (t : Textures) (id : Nat) (change : TextureOf → TextureOf) : Textures where
  all := t.all.modify id change
  kept := t.without id
  isOfNow := by
    intro v image h
    obtain ⟨hm, hi⟩ := without_spec h
    rw [Std.HashMap.getElem?_modify, ite_eq_right hi]; exact t.isOfNow v image hm

/-- What a view is of its texture. -/
def image? (t : Textures) (v : View) : Option Image := (t.all[v.texture]?).bind v.image

/-- What is kept of a view. -/
def seen? (t : Textures) (v : View) : Option Image := t.kept.lookup v

/-- The textures with what shaders see of one more view. -/
private def look (t : Textures) (v : View) : Textures := if (t.seen? v).isSome then t else match h : t.image? v with
  | none => t
  | some image => {
    all := t.all
    kept := (v, seen image) :: t.kept
    isOfNow := by
      intro v' image' hm
      rcases List.mem_cons.mp hm with e | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact ⟨image, h, rfl⟩
      · exact t.isOfNow v' image' hm }

/-- The textures with what shaders see of the views that they read now, and of no others: a test that makes a hundred textures reads most of them once, and what a shader sees of a texel is some twenty times as
large as the texel. -/
def looking (t : Textures) (views : List View) : Textures :=
  let now : Textures := { all := t.all, kept := t.kept.filter fun (v, _) => v ∈ views, isOfNow := fun v image hm => t.isOfNow v image (List.mem_filter.mp hm).1 }
  views.foldl look now

/-- spec 067 FR9: what is kept of a view is what the view is of its texture now, as a shader sees it. -/
theorem seen_is_of_now (t : Textures) (v : View) (image : Image) (h : t.seen? v = some image) : ∃ own, t.image? v = some own ∧ image = seen own := by
  obtain ⟨before, behind, e, _⟩ := List.lookup_eq_some_iff.mp h
  exact t.isOfNow v image (by simp [e])

end Textures

/-- The texture with what a shader has left in a view of it. -/
def View.putBack (v : View) (t : TextureOf) (after : Image) : TextureOf := match v.aspectOf t with
  | none => t
  | some aspect => after.levels.toList.zipIdx.foldl (init := t) fun t (level, i) => (List.range v.layers).foldl (init := t) fun t k =>
    let each := level.texels.size / max v.layers 1
    { t with planes := t.planes.modify (v.firstLevel + i, v.firstLayer + k, aspect.name) fun plane => { plane with texels := level.texels.extract (k * each) ((k + 1) * each) } }

/-- What is drawn into: a slice of one level and one layer. -/
structure Target where
  view : View
  slice : Nat := 0

/-- The attachment for an aspect of a view. -/
def Target.attachment (a : Target) (t : TextureOf) (aspect : Aspect) : Option Attachment := do
  let plane ← t.planes[(a.view.firstLevel, a.view.firstLayer, aspect.name)]?
  let layout ← TexelFormatLayout.named? aspect.format
  let each := plane.size.1 * plane.size.2.1 * t.samples
  return { image := { layout, samples := t.samples, levels := #[{ size := (plane.size.1, plane.size.2.1, 1), texels := plane.texels.extract (a.slice * each) ((a.slice + 1) * each) }] } }

/-- The texture with an attachment after a draw. -/
def Target.putBack (a : Target) (t : TextureOf) (aspect : Aspect) (after : Attachment) : TextureOf :=
  let own := ((after.image.levels[0]?).map (·.texels)).getD #[]
  { t with planes := t.planes.modify (a.view.firstLevel, a.view.firstLayer, aspect.name) fun plane =>
      { plane with texels := plane.texels.extract 0 (a.slice * own.size) ++ own ++ plane.texels.extract ((a.slice + 1) * own.size) plane.texels.size } }

/-! ## Reading requests -/

/-- One of the names of an enumeration. -/
def oneOf {α : Type} (all : List (String × α)) (j : Json) : Option α := j.str?.bind (List.lookup · all)

/-- A number of the interface: the bits of a binary64 number in hexadecimal digits, so that none is rounded on its way. -/
def double? (j : Json) : Option Dyadic := j.hex?.bind fun bytes => binary64.ofBits (bytes.foldl (fun n b => 256 * n + b.toNat) 0)

def triple? (j : Json) : Option (Nat × Nat × Nat) := match j.arr?.bind (·.mapM Json.nat?) with
  | some [x, y, z] => some (x, y, z)
  | _ => none

def readView (j : Json) : Except String View := do
  let swizzle ← j.get "swizzle" fun s => s.str?.bind fun s => s.toList.mapM fun c => List.lookup c Names.channels
  return {
    texture := ← j.get "texture" Json.nat?, format := ← j.get "format" Json.str?, dimension := ← j.get "dimension" (oneOf Names.dimensions), aspect := ← j.get "aspect" Json.str?
    firstLevel := ← j.get "baseMipLevel" Json.nat?, levels := ← j.get "mipLevelCount" Json.nat?, firstLayer := ← j.get "baseArrayLayer" Json.nat?, layers := ← j.get "arrayLayerCount" Json.nat?
    swizzle, isFilterable := ← j.get "can be filtered" Json.bool? }

/-- `GPUSamplerDescriptor` (§7.1.1), whose members are all there. -/
def readSampler (j : Json) : Except String SamplerState := do
  let address (key : String) := j.get key (oneOf Names.addressModes)
  let filter (key : String) := j.get key (oneOf Names.filterModes)
  return {
    addressModes := (← address "addressModeU", ← address "addressModeV", ← address "addressModeW"), magnify := ← filter "magFilter", minify := ← filter "minFilter", mipmap := ← filter "mipmapFilter"
    leastLevel := ← j.get "lodMinClamp" double?, greatestLevel := ← j.get "lodMaxClamp" double?, compare := ← j.getD "compare" (fun c => (oneOf Names.comparisons c).map some) none
    mostAnisotropy := min 16 (← j.get "maxAnisotropy" Json.nat?) }

def readPart (j : Json) (t : TextureOf) : Except String Part := do
  let name ← j.get "aspect" Json.str?
  let some aspect := (aspectsOf t.format).find? fun a => name = "all" ∨ name = a.name | .error s!"no aspect {name}"
  return { level := ← j.get "level" Json.nat?, layer := ← j.get "layer" Json.nat?, aspect, first := ← j.get "first" triple?, count := ← j.get "count" triple? }

/-- `GPUBlendComponent` (§10.3.5.1). -/
def readBlend (j : Json) : Except String BlendComponent := do
  return { operation := ← j.getD "operation" (oneOf Names.blendOperations) .add, source := ← j.getD "srcFactor" (oneOf Names.blendFactors) .one, destination := ← j.getD "dstFactor" (oneOf Names.blendFactors) .zero }

/-- `GPUColorTargetState` (§10.3.5), or null. -/
def readColorTarget : Json → Except String (Option ColorTarget)
  | .null => return none
  | j => do
    let blend ← match j.field? "blend" with
      | none | some .null => pure none
      | some b => do pure (some (← readBlend (← b.get "color" some), ← readBlend (← b.get "alpha" some)))
    return some { blend, writeMask := ← j.getD "writeMask" Json.nat? 0xF }

def readFace (j : Json) (key : String) : Except String StencilFace := do match j.field? key with
  | none | some .null => return {}
  | some f => return {
    compare := ← f.getD "compare" (oneOf Names.comparisons) .always, fail := ← f.getD "failOp" (oneOf Names.stencilOperations) .keep
    depthFail := ← f.getD "depthFailOp" (oneOf Names.stencilOperations) .keep, pass := ← f.getD "passOp" (oneOf Names.stencilOperations) .keep }

/-- `GPUDepthStencilState` (§10.3.6). -/
def readDepthStencil (j : Json) : Except String DepthStencilState := do
  return {
    depthWrites := ← j.getD "depthWriteEnabled" Json.bool? false, depthCompare := ← j.getD "depthCompare" (oneOf Names.comparisons) .always
    front := ← readFace j "stencilFront", back := ← readFace j "stencilBack"
    readMask := ← j.getD "stencilReadMask" Json.nat? 0xFFFFFFFF, writeMask := ← j.getD "stencilWriteMask" Json.nat? 0xFFFFFFFF
    bias := ((← j.getD "depthBias" Json.int? 0 : Int) : Dyadic), biasSlopeScale := ← j.getD "depthBiasSlopeScale" double? 0, biasClamp := ← j.getD "depthBiasClamp" double? 0 }

/-- `GPUVertexBufferLayout` (§10.3.7), without what is bound to its slot. -/
def readVertexBuffer (j : Json) : Except String (Option VertexBuffer) := do match j with
  | .null => return none
  | j =>
    let attributes ← (← j.get "attributes" Json.arr?).mapM fun a => do
      return ({ format := ← a.get "format" fun f => f.str?.bind vertexFormat?, offset := ← a.get "offset" Json.nat?, location := ← a.get "shaderLocation" Json.nat? } : VertexAttribute)
    return some { contents := #[], size := 0, stride := ← j.get "arrayStride" Json.nat?, stepMode := ← j.getD "stepMode" (oneOf Names.stepModes) .vertex, attributes }

end Shaders.Run
