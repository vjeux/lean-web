import Shaders.Render.Draw
import Shaders.Wgsl.Check.Declaration

/-!
# What a draw and a dispatch hang on can be compared

Whoever keeps the result of a draw has to find it again by all that it was made of (`Shaders.Run.Known`), and these are the types of that: of the values and textures of shaders, of a module's features, and of the
states of a pipeline and a pass.
-/

namespace Shaders

namespace Wgsl

deriving instance Hashable for Scalar, Dimension, Extended, Operations, Approx, Profile, EnableExtension, LanguageExtension, ChannelFormat, Stored, Loaded, Written, ChannelLayout, Channel, Stage, Code, Texel, ViewChannel, AddressMode, FilterMode, CompareFunction
deriving instance DecidableEq, Hashable for Support, TexelFormatLayout, Level, Image, SamplerState, Handle, Cell

end Wgsl

namespace Render

deriving instance Hashable for BlendFactor, BlendOperation, BlendComponent, StencilOperation, StencilFace, IndexFormat, Topology, StepMode, Cull
deriving instance DecidableEq, Hashable for DepthStencilState, ColorTarget, Attachment, DepthStencil, Attachments, IndexBuffer, DrawCall, VertexAttribute, VertexBuffer, Resource, Viewport, PipelineOf, RenderState

end Render

end Shaders
