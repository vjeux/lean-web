**ID**: `026-webgl-and-webgpu` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: gpu · **Builds on**: spec 014, spec 020, spec 023, spec 024, spec 066, spec 067

# WebGL and WebGPU

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The GPU APIs of the web, whole: WebGL 1 and 2 with every extension a browser exposes, and WebGPU, bound to spec 067's shading languages and pipelines. Their state machines, validation, errors, object lifetimes, asynchronous results, context and device loss, canvas integration and uploads are exact; what draws and dispatches compute is spec 067's allowed set, narrowed by each browser's profile. Every draw call, dispatch and submission is an effect with its cause (spec 014), so properties of a page's GPU use ("nothing is drawn because of this click", "no buffer is read before its mapping resolves") can be checked and proved, and a browser's GPU output checked against its profile.

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12):

- **WebGL 1.0** (Khronos, MIT): context creation and drawing buffer presentation (context creation, the drawing buffer, the viewport, premultiplied alpha with the canvas APIs and `texImage2D`), WebGL resources, security (resource restrictions, origin restrictions, supported GLSL constructs, defense against denial of service, out-of-range array accesses), the DOM interfaces (types, `WebGLContextAttributes`, `WebGLObject`, `WebGLBuffer`, `WebGLFramebuffer`, `WebGLProgram`, `WebGLRenderbuffer`, `WebGLShader`, `WebGLTexture`, `WebGLUniformLocation`, `WebGLActiveInfo`, `WebGLShaderPrecisionFormat`, array buffers, the WebGL context with every method, `WebGLContextEvent`), and every one of its differences from OpenGL ES 2.0 (buffer object binding, no client-side arrays, no default textures, no shader binaries, buffer offset and stride requirements, enabled vertex attributes and range checking, out-of-bounds index fetches, framebuffer attachments, texture upload sizes, pixel storage parameters, reading pixels outside the framebuffer, stencil separate mask and reference, vertex attribute stride, viewport depth range, constant-color blending, no fixed point, GLSL constructs, extension queries, compressed textures, GLSL token size, characters outside GLSL's set, structure nesting, name lengths, string length queries, `texSubImage2D`'s type, packing of uniforms and varyings, feedback loops, missing attachments for reading and drawing, NaN line width, attribute aliasing, `gl_Position`'s initial value, GLSL global initialization, `defined` in the preprocessor, `#extension`'s place, cube map attachment completeness, drawing without a program, fragment shader output, initial values of GLSL variables, signed normalized conversions, name collisions, wide point clipping, the current program after a failed link, double underscores).
- **WebGL 2.0** (Khronos, MIT): the extensions moved to core, context creation and the drawing buffer, `WebGLQuery`, `WebGLSampler`, `WebGLSync`, `WebGLTransformFeedback`, `WebGLVertexArrayObject`, `WebGL2RenderingContext` with every method, its differences from WebGL 1.0 (backwards incompatibilities, GLSL ES 3.00, the vertex attribute divisor), and every one of its differences from OpenGL ES 3.0 (buffer binding and copying, transform feedback's undefined behaviors, draw buffers, no program binaries, range checking, active uniform block backing, the default framebuffer, string length queries, invalid clears, texture offsets, texel fetches, GLSL ES 1.00 fragment output, no `MapBufferRange`, `TIMEOUT_IGNORED`, `clientWaitSync`, attribute aliasing, primitive restart always on, no texture swizzles, queries on failed programs, color and sampler type matching, queries' and syncs' results not in the current frame, `#extension`'s place, only `std140`, disallowed operator variants, `FRAMEBUFFER_INCOMPLETE_DIMENSIONS`, uniform block matching, contents after invalidation, `FLOAT_32_UNSIGNED_INT_24_8_REV`, `vertexAttrib` type matching, transform feedback capture, `gl_FragDepth`, color attachments, pixel store parameters for `TexImageSource` uploads and their constraints, no ETC2 and EAC, `UNIFORM_BUFFER_OFFSET_ALIGNMENT`, `blitFramebuffer`'s rectangles, `generateMipmap`'s sizes, `deleteQuery`, required compressed formats, clamped constant blend color, `TRANSFORM_FEEDBACK_BUFFER`'s generic state, uninitialized compressed textures).
- **WebGL's extension registry** (`webgl-extensions`, an XML file for each)**:** every ratified, community-approved and draft extension that a profile exposes, with its API, its GLSL and its pipeline behavior (spec 067).
- **WebGPU** (W3C, the latest Candidate Recommendation Draft): §3 fundamentals (conventions, asynchrony with invalid internal objects and promise ordering, coordinate systems, the programming model with its timelines, memory model, resource usages and synchronization, adapters and devices, features and limits, feature detection, origin restrictions, task sources, color spaces, numeric conversions), §4 initialization, §5 buffers, §6 textures and views, §7 samplers, §8 resource binding, §9 shader modules, §10 pipelines, §11 copies, §12 command buffers, §13 command encoding, §14 programmable passes, §15 debug markers, §16 compute passes, §17 render passes, §18 bundles, §19 queues, §20 queries, §21 canvas rendering, §22 errors and debugging, §24 type definitions, §25 the feature index; §23 and §26 are spec 067's.
- **The canvas side:** HTML's `getContext` for `webgl`, `webgl2` and `webgpu`, `OffscreenCanvas` with these contexts and in workers (spec 024), `transferToImageBitmap`, and the `TexImageSource` kinds uploads take (spec 023 FR5 and FR7, spec 066, spec 027).

## Terms

- **Draw effect**: the effect of spec 014 FR5 for each WebGL draw call and clear, each WebGPU dispatch, render pass and queue submission, with its cause.
- **GL state**: the whole state vector OpenGL ES 2.0 or 3.0 defines, with WebGL's additions, as one value.
- **Timelines**: WebGPU's content, device and queue timelines (§3.4.1), modeled as three agents whose steps interleave by choices within the specification's ordering rules.

## Requirements

### WebGL

- **FR1 — Contexts and the drawing buffer.** `getContext` with every context attribute (`alpha`, `depth`, `stencil`, `antialias`, `premultipliedAlpha`, `preserveDrawingBuffer`, `powerPreference`, `failIfMajorPerformanceCaveat`, `desynchronized`, `xrCompatible`), the drawing buffer's creation, size, format and color space (`drawingBufferColorSpace`, `unpackColorSpace`, `drawingBufferStorage` where a profile has it), its presentation at each rendering opportunity (spec 020 FR5) with preservation or clearing, and premultiplication MUST follow WebGL 1.0 and 2.0.
- **FR2 — The API as a state machine.** Every method of `WebGLRenderingContext` and `WebGL2RenderingContext` MUST be a transition of the GL state with the validation OpenGL ES 2.0 or 3.0 and WebGL define, setting the error flag that `getError` reports (with its sticky flags and order) or performing the operation; every `getParameter`, `get*Parameter` and query MUST answer from the state; every object (buffers, framebuffers, programs, renderbuffers, shaders, textures, queries, samplers, syncs, transform feedbacks, vertex arrays) MUST have its lifetime, its deletion semantics and its binding rules.
- **FR3 — Every WebGL difference.** Each difference from OpenGL ES 2.0 and 3.0 that WebGL 1.0 and 2.0 list (the Scope names them) MUST be modeled as its section says.
- **FR4 — Uploads and readbacks.** `texImage2D`, `texSubImage2D`, `texImage3D`, `texSubImage3D`, the compressed variants and `readPixels`, from and to array buffer views and pixel buffers, and from every `TexImageSource` (`ImageData`, `HTMLImageElement` with its decoded image from spec 066, `HTMLCanvasElement`, `HTMLVideoElement` with its current frame from spec 027, `ImageBitmap`, `OffscreenCanvas`, `VideoFrame`), with the pixel store parameters, WebGL's flip, premultiplication and color space conversion (spec 065), and the origin check that refuses a source that is not origin-clean with a `SecurityError`, MUST be exact. With them: the size a texture takes from each kind of source (an SVG image takes its element's `width` and `height`); the conversion table from grayscale, gray with alpha, RGB and RGBA sources to each of the five unsized formats; the two guarantees for `HTMLImageElement` (a lossless 8-bit image keeps its full precision, and with premultiplication off its colors were never premultiplied), for which spec 066 delivers unpremultiplied, unconverted samples; `ImageBitmap` sources, for which flipping, premultiplication and `UNPACK_COLORSPACE_CONVERSION_WEBGL` are ignored and only `unpackColorSpace` applies; and a detached `ImageData` or `ImageBitmap`, which gives `INVALID_VALUE`.
- **FR5 — Extensions.** Each extension of the registry that a profile exposes MUST be modeled with its API, its GLSL (spec 067 FR4) and its pipeline behavior: at least `ANGLE_instanced_arrays`, `EXT_blend_minmax`, `EXT_clip_control`, `EXT_color_buffer_float`, `EXT_color_buffer_half_float`, `EXT_conservative_depth`, `EXT_depth_clamp`, `EXT_disjoint_timer_query` and `EXT_disjoint_timer_query_webgl2` (with times as choices), `EXT_float_blend`, `EXT_frag_depth`, `EXT_polygon_offset_clamp`, `EXT_render_snorm`, `EXT_shader_texture_lod`, `EXT_sRGB`, `EXT_texture_compression_bptc`, `EXT_texture_compression_rgtc`, `EXT_texture_filter_anisotropic`, `EXT_texture_mirror_clamp_to_edge`, `EXT_texture_norm16`, `KHR_parallel_shader_compile` (completion as a choice), `NV_shader_noperspective_interpolation`, `OES_draw_buffers_indexed`, `OES_element_index_uint`, `OES_fbo_render_mipmap`, `OES_sample_variables`, `OES_shader_multisample_interpolation`, `OES_standard_derivatives`, `OES_texture_float`, `OES_texture_float_linear`, `OES_texture_half_float`, `OES_texture_half_float_linear`, `OES_vertex_array_object`, `OVR_multiview2`, `WEBGL_blend_equation_advanced_coherent`, `WEBGL_blend_func_extended`, `WEBGL_clip_cull_distance`, `WEBGL_color_buffer_float`, `WEBGL_compressed_texture_astc`, `WEBGL_compressed_texture_etc`, `WEBGL_compressed_texture_etc1`, `WEBGL_compressed_texture_pvrtc`, `WEBGL_compressed_texture_s3tc`, `WEBGL_compressed_texture_s3tc_srgb`, `WEBGL_debug_renderer_info` (with each profile's masked strings), `WEBGL_debug_shaders` (with the translator's output as the profile's), `WEBGL_depth_texture`, `WEBGL_draw_buffers`, `WEBGL_draw_instanced_base_vertex_base_instance`, `WEBGL_lose_context`, `WEBGL_multi_draw`, `WEBGL_multi_draw_instanced_base_vertex_base_instance`, `WEBGL_polygon_mode`, `WEBGL_provoking_vertex`, `WEBGL_render_shared_exponent`, `WEBGL_shader_pixel_local_storage`, `WEBGL_stencil_texturing`. The set each profile exposes, and each limit it reports, MUST be that profile's, checked by running it.
- **FR6 — Context loss.** Losing a context (a choice, or `WEBGL_lose_context`) and restoring it, with `webglcontextlost`, `webglcontextrestored` and `webglcontextcreationerror`, `isContextLost`, what every method does on a lost context, and the invalidation of every object, MUST follow WebGL.

### WebGPU

- **FR7 — Adapters and devices.** `navigator.gpu` (in windows and workers), `requestAdapter` with its options (power preference, the fallback adapter, the feature level) answered by the profile's adapters or a choice, `GPUAdapter` with its features, limits and `info`, `requestDevice` with required features and limits validated as §4 says, device loss (a choice) with `device.lost` and its reasons, and `getPreferredCanvasFormat`, MUST be exact.
- **FR8 — Objects and validation.** Buffers (creation, usages, mapping with `mapAsync`'s state machine, `getMappedRange`, `unmap`, `destroy`), textures and views (dimensions, formats, mip levels, sample counts, usages, view formats and descriptors), samplers, bind group layouts, bind groups and pipeline layouts (with dynamic offsets and the default layout), shader modules (with `getCompilationInfo` and the messages of spec 067 FR1), compute and render pipelines (synchronous and asynchronous creation, every state of §10), command encoders, passes and bundles, queries and query sets, and external textures (`importExternalTexture` from a video or a `VideoFrame`, with their color conversion and their expiry at the end of the task that imported them, §6.4 and §3.10.2), MUST be validated exactly as their sections say, with invalid objects propagating (§3.2.1), and every error of §22 raised where the text raises it.
- **FR9 — Commands and queues.** Every command of §13 to §18 (copies, clears, query resolution, debug markers, every pass command: bind groups, pipelines, vertex and index buffers, viewports, scissors, blend constant, stencil reference, draws and dispatches direct and indirect, occlusion queries, timestamp writes, bundles) MUST be encoded and validated exactly, and `GPUQueue.submit`, `writeBuffer`, `writeTexture`, `copyExternalImageToTexture` and `onSubmittedWorkDone` MUST execute them on the queue timeline through spec 067's pipelines, with resource usage tracking and synchronization (§3.4.3, §3.4.4).
- **FR10 — Asynchrony and timelines.** The content, device and queue timelines MUST be modeled as §3.4.1 says, with promise resolution ordered as §3.2.2 requires and otherwise a choice: mapping, `onSubmittedWorkDone`, asynchronous pipeline creation, compilation info, error scopes, `device.lost`, and query results.
- **FR11 — Errors and debugging.** Error scopes (`pushErrorScope` and `popErrorScope` with `validation`, `out-of-memory` and `internal` filters), `uncapturederror` events, `GPUValidationError`, `GPUOutOfMemoryError` and `GPUInternalError` with messages as each profile's, labels, and debug markers MUST follow §22; out-of-memory and internal errors MUST be choices where the text lets them happen.
- **FR12 — Canvas rendering.** `GPUCanvasContext` (`configure` with format, usage, view formats, color space, tone mapping and alpha mode; `unconfigure`; `getConfiguration`; `getCurrentTexture` with its expiry at each rendering opportunity) and presentation (spec 023 FR15, with color conversion through spec 065) MUST follow §21.
- **FR13 — Features and limits.** Every feature of §25 (depth clip control, `depth32float-stencil8`, the texture compression families and their sliced 3D variants, timestamp queries, indirect first instance, `shader-f16`, renderable and storage formats, filterable and blendable `float32`, clip distances, dual-source blending, subgroups, the texture format tiers, `primitive-index`, `texture-component-swizzle`, `subgroup-size-control`, `texture-compression-unaligned`, `atomic-vec2u-min-max`, `core-features-and-limits`, and those the text adds) and every limit MUST be data, and each profile MUST expose exactly its browser's features and limits for its adapter, checked by running it.

### Effects, profiles and checks

- **FR14 — Draw effects.** Every WebGL draw call and clear, and every WebGPU dispatch, render pass and submission, MUST log a draw effect with its cause, so that "nothing is drawn because of this click" is a property like the click example's (spec 001 FR1).
- **FR15 — Profiles.** Each browser profile MUST pin its implementation (Chromium's ANGLE and Dawn, Firefox's WebGL and WebGPU implementations, WebKit's ANGLE and its WebGPU where enabled), its exposed extensions, features and limits, its renderer strings, its shader precision formats, its context-attribute defaults and the adapters it offers, and whether WebGPU is on for that platform and build.
- **FR16 — Order of work.** *(review)* Phase 1 (spec 006 M19): FR1 to FR4, FR6 and FR14 for WebGL 1. FR14's draw effects, an effect kind that only properties read, and their causes come in spec 006 M5 (spec 014 FR20). Phase 2: WebGL 2 and FR5. Phase 3: FR7 to FR13. Until an API is on `main`, `getContext` for it MUST return what the profile's browser returns when the API is unavailable (`null`), and the environment MUST NOT pretend to draw. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR17 — Conformance.** Khronos's WebGL conformance tests (`sdk/tests/conformance/` and `sdk/tests/conformance2/`, the API directories; spec 067 runs the shader and rendering ones) and the WebGPU conformance test suite (`src/webgpu/api`, `src/webgpu/idl`, `src/webgpu/web_platform`, `src/webgpu/webworker`, `src/webgpu/compat`), and WPT's `webgpu` and `webgl` directories, MUST run under spec 004 with expectations through the browser environment, every rendering result checked by spec 067 FR13's membership checker.
- **FR18 — Theorems.** These MUST be proved:
  - `gl_errors_sticky`: a WebGL error flag set by a call stays until `getError` reports it, and a call that sets an error changes no other state, except where the text says otherwise;
  - `invalid_executes_nothing`: a WebGPU command buffer that failed validation executes nothing on the queue;
  - `mapping_exclusive`: a buffer's contents are never read through `getMappedRange` while the GPU may write them, nor used by the GPU while mapped;
  - `draws_logged`: every draw, dispatch and submission logs exactly one draw effect;
  - `lost_draws_nothing`: after a context or device is lost, nothing more is drawn or dispatched until it is restored or recreated.

## The shape in Lean

```lean
namespace Web.Gpu

namespace WebGL
  structure State where …                       -- the GL state vector of OpenGL ES 2.0 or 3.0, and WebGL's additions
  inductive GLError where | invalidEnum | invalidValue | invalidOperation | invalidFramebufferOperation | outOfMemory | contextLost
  /-- One method call: the new state, the error it sets, and its effects (draws, readbacks). -/
  def call : Profile → State → Method → Args → State × Option GLError × List Effect
end WebGL

namespace WebGPU
  inductive Timeline where | content | device | queue
  structure Device where …                      -- objects, their validity, the error scopes, the lost promise
  def encode : Device → Encoder → Command → Device × Encoder
  def submit : Device → List CommandBuffer → Device × List Effect
  def mapState : Buffer → MapState                -- unmapped | pending | mapped
end WebGPU

theorem invalid_executes_nothing (d : Device) (cb : CommandBuffer) :
    ¬ cb.Valid → (submit d [cb]).2.filter Effect.isDraw = []
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite webgl-cts/conformance/context`, `TODO suite webgl-cts/conformance/canvas` | conformance |
| FR2 | `TODO suite webgl-cts/conformance/state`, `TODO suite webgl-cts/conformance/buffers`, `TODO suite webgl-cts/conformance/programs`; `TODO theorem Web.Gpu.gl_errors_sticky` | conformance, proof |
| FR3 | `TODO suite webgl-cts/conformance/misc`, `TODO suite webgl-cts/conformance2/misc` | conformance |
| FR4 | `TODO suite webgl-cts/conformance/textures`, `TODO suite webgl-cts/conformance/reading` | conformance |
| FR5 | `TODO suite webgl-cts/conformance/extensions`, `TODO suite webgl-cts/conformance2/extensions` | conformance |
| FR6 | `TODO suite webgl-cts/conformance/context` (context loss); `TODO theorem Web.Gpu.lost_draws_nothing` | conformance, proof |
| FR7 | `Web.Gpu.Page.buffers_are_mapped_and_copied` (an adapter gives one device); `TODO suite webgpu-cts/api/operation/adapter`, `TODO suite webgpu-cts/api/operation/device` | unit, conformance |
| FR8 | `Web.InfraTest.requirements_are_run` (what is required is asked, met and unmet, with the steps of §3.1.2), `Web.Gpu.Page.requirements_make_errors`, `Web.Gpu.Page.ranges_end_and_do_not_overlap`, `Web.Gpu.NamesTest.names_are_those_of_the_interface`; `theorem Web.Gpu.Memory.write_eq`, `theorem Web.Gpu.Memory.read_eq` (the pages of a buffer are its bytes); `TODO suite webgpu-cts/api/validation`; `TODO theorem Web.Gpu.mapping_exclusive` | unit, conformance, proof |
| FR9 | `Web.Gpu.Page.dispatches_run_their_shader`, `Web.Gpu.Page.passes_draw_triangles`, `Web.Gpu.Page.views_clear_in_their_format`, `Web.Gpu.Page.passes_write_their_times`; `TODO suite webgpu-cts/api/operation`; `TODO theorem Web.Gpu.invalid_executes_nothing` | unit, conformance, proof |
| FR10 | `TODO promise_ordering_cases` | unit |
| FR11 | `TODO suite webgpu-cts/api/validation/error_scope` | conformance |
| FR12 | `Web.Gpu.Page.canvases_have_textures`, `Web.Gpu.Page.pixels_are_divided_by_their_alpha`, `Web.Gpu.Page.frames_are_imported`, `Web.Gpu.Page.frames_have_the_size_in_which_they_are_shown`; `TODO suite webgpu-cts/web_platform` | unit, conformance |
| FR13 | `TODO suite webgpu-cts/api/validation/capability_checks` | conformance |
| FR14 | `TODO theorem Web.Gpu.draws_logged` | proof |
| FR15 | `TODO profiles_expose_their_browsers` (each browser run on the pinned build) | differential |
| FR16 | `review: phase order; getContext answers null where the API is not yet on main` | review |
| FR17 | `TODO xtask conformance webgl-cts`, `TODO xtask conformance webgpu-cts`, `TODO suite wpt/webgpu`, `TODO suite wpt/webgl` | conformance |
| FR18 | `TODO theorem Web.Gpu.gl_errors_sticky`, `TODO theorem Web.Gpu.invalid_executes_nothing`, `TODO theorem Web.Gpu.mapping_exclusive`, `TODO theorem Web.Gpu.draws_logged`, `TODO theorem Web.Gpu.lost_draws_nothing` | proof |

## Decision log

### DEC-1 — GPU output from the semantics

vjeux, Dec 28 2026, 11:47 Paris: "Same for glsl". What spec 023 first left as choices, the output of shaders and pipelines, now comes from spec 067; this spec keeps the API part that spec 023 had. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exhaustive, by the texts' tables of contents

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every section of WebGL 1.0 and 2.0 with every one of their differences from OpenGL ES, the extensions of WebGL's registry, every section of WebGPU's API, its timelines and promise ordering, errors and loss, canvas rendering, features and limits, and the conformance directories, each checked to exist. WebGL's specifications are under the MIT license and are transcribed like the WHATWG standards (spec 020 FR1); OpenGL ES's are read and cited only (spec 067 DEC-3). Coordinator's decision, Dec 28 2026.
