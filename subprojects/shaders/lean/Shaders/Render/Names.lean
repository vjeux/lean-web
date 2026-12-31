import Shaders.Render.Draw

/-!
# The names of WebGPU's enumerations

What the strings of the interface mean in the types of this library: each enumeration that a pipeline, a sampler or a view of a texture is described with.
-/

namespace Shaders.Render.Names

open Shaders.Wgsl

/-- `GPUTextureViewDimension` (§6.2.1). -/
def dimensions : List (String × Dimension) := [("1d", .d1), ("2d", .d2), ("2d-array", .d2), ("cube", .cube), ("cube-array", .cube), ("3d", .d3)]

/-- `GPUTextureViewDescriptor.swizzle` (§6.2.1): “"0": Force its value to 0. "1": Force its value to 1. "r": Take its value from the red channel of the texture”, and so on. -/
def channels : List (Char × ViewChannel) := [('r', .component 0), ('g', .component 1), ('b', .component 2), ('a', .component 3), ('0', .constant 0), ('1', .constant 1)]

/-- `GPUAddressMode` (§7.1.1). -/
def addressModes : List (String × AddressMode) := [("clamp-to-edge", .clampToEdge), ("repeat", .«repeat»), ("mirror-repeat", .mirrorRepeat)]

/-- `GPUFilterMode` and `GPUMipmapFilterMode` (§7.1.1). -/
def filterModes : List (String × FilterMode) := [("nearest", .nearest), ("linear", .linear)]

/-- `GPUCompareFunction` (§7.1.1). -/
def comparisons : List (String × CompareFunction) := [
  ("never", .never), ("less", .less), ("equal", .equal), ("less-equal", .lessEqual), ("greater", .greater), ("not-equal", .notEqual), ("greater-equal", .greaterEqual), ("always", .always)]

/-- `GPUPrimitiveTopology` (§10.3.2). -/
def topologies : List (String × Topology) := [("point-list", .pointList), ("line-list", .lineList), ("line-strip", .lineStrip), ("triangle-list", .triangleList), ("triangle-strip", .triangleStrip)]

/-- `GPUCullMode` (§10.3.2). -/
def cullModes : List (String × Cull) := [("none", .none), ("front", .front), ("back", .back)]

/-- `GPUFrontFace` (§10.3.2): whether a triangle whose corners go counterclockwise is seen from the front. -/
def frontFaces : List (String × Bool) := [("ccw", true), ("cw", false)]

/-- `GPUIndexFormat` (§10.3.7). -/
def indexFormats : List (String × IndexFormat) := [("uint16", .uint16), ("uint32", .uint32)]

/-- `GPUVertexStepMode` (§10.3.7). -/
def stepModes : List (String × StepMode) := [("vertex", .vertex), ("instance", .«instance»)]

/-- `GPUBlendFactor` (§10.3.5.1). -/
def blendFactors : List (String × BlendFactor) := [
  ("zero", .zero), ("one", .one), ("src", .src), ("one-minus-src", .oneMinusSrc), ("src-alpha", .srcAlpha), ("one-minus-src-alpha", .oneMinusSrcAlpha), ("dst", .dst), ("one-minus-dst", .oneMinusDst),
  ("dst-alpha", .dstAlpha), ("one-minus-dst-alpha", .oneMinusDstAlpha), ("src-alpha-saturated", .srcAlphaSaturated), ("constant", .constant), ("one-minus-constant", .oneMinusConstant), ("src1", .src1),
  ("one-minus-src1", .oneMinusSrc1), ("src1-alpha", .src1Alpha), ("one-minus-src1-alpha", .oneMinusSrc1Alpha)]

/-- `GPUBlendOperation` (§10.3.5.1). -/
def blendOperations : List (String × BlendOperation) := [("add", .add), ("subtract", .subtract), ("reverse-subtract", .reverseSubtract), ("min", .min), ("max", .max)]

/-- `GPUStencilOperation` (§10.3.6). -/
def stencilOperations : List (String × StencilOperation) := [
  ("keep", .keep), ("zero", .zero), ("replace", .replace), ("invert", .invert), ("increment-clamp", .incrementClamp), ("decrement-clamp", .decrementClamp), ("increment-wrap", .incrementWrap),
  ("decrement-wrap", .decrementWrap)]

end Shaders.Render.Names
