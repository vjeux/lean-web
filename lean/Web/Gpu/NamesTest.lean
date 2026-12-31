import Shaders.Render.Names
import Web.Gen.Webgpu.R20261116.Declared

/-!
# The names of the library are those of WebGPU's enumerations
-/

namespace Web.Gpu.NamesTest

open Shaders.Render.Names Web.Idl

/-- The values of an enumeration of WebGPU, in the order of its declaration. -/
def valuesOf (name : String) : List String := (Gen.Webgpu.R20261116.Declared.declarations.filterMap fun
  | .enumeration identifier values _ => if text identifier = name then some (values.map text) else none
  | _ => none).flatten
where text (t : Text) : String := .ofList (t.map Char.ofNat)

/-- spec 026 FR8: what `Shaders.Render` knows by a name of the interface has all values of the enumeration, and no others: a name that is not there would stop a run. -/
def names_are_those_of_the_interface : Bool :=
  let all : List (String × List String) := [
    ("GPUTextureViewDimension", dimensions.map (·.1)), ("GPUAddressMode", addressModes.map (·.1)), ("GPUFilterMode", filterModes.map (·.1)), ("GPUMipmapFilterMode", filterModes.map (·.1)),
    ("GPUCompareFunction", comparisons.map (·.1)), ("GPUPrimitiveTopology", topologies.map (·.1)), ("GPUFrontFace", frontFaces.map (·.1)), ("GPUCullMode", cullModes.map (·.1)),
    ("GPUIndexFormat", indexFormats.map (·.1)), ("GPUVertexStepMode", stepModes.map (·.1)), ("GPUBlendFactor", blendFactors.map (·.1)), ("GPUBlendOperation", blendOperations.map (·.1)),
    ("GPUStencilOperation", stencilOperations.map (·.1))]
  all.all fun (name, known) => !(valuesOf name).isEmpty && (valuesOf name).all known.contains && known.all (valuesOf name).contains

#guard names_are_those_of_the_interface

/-- spec 026 FR9: each vertex format of WebGPU is one that a vertex buffer can have (§10.3.7.1). -/
def vertex_formats_are_there : Bool := !(valuesOf "GPUVertexFormat").isEmpty && (valuesOf "GPUVertexFormat").all fun name => (Shaders.Render.vertexFormat? name).isSome

#guard vertex_formats_are_there

end Web.Gpu.NamesTest
