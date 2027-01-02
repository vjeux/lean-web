**ID**: `023-canvas-svg-and-frames` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: graphics · **Builds on**: spec 014, spec 020, spec 022, spec 064, spec 065, spec 066

# Canvas, images, SVG and frames

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The drawing APIs of the web and the frames a page shows, whole, bound to the standalone sub-projects that compute them: the canvas element with its 2D context, `ImageBitmap`, `OffscreenCanvas` and the bitmap renderer, images in documents, SVG with its DOM, animations, filters and masks, the geometry interfaces, and the production of each frame from the display list to pixels. Rasterization, compositing and color come from spec 065, text from spec 064 and image decoding from spec 066, so canvas read-backs and the pixels of a frame are computed, not chosen, and a browser's screenshots can be checked against its profile (DEC-2). Every drawing operation and every presented frame is an effect with its cause (spec 014). WebGL and WebGPU are spec 026; media and audio are spec 027.

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12), transcribed into the notation where its license allows (spec 020 FR1):

- **HTML's canvas section:** the `canvas` element (its size, context modes `2d`, `bitmaprenderer`, `webgl`, `webgl2` and `webgpu`, `toDataURL`, `toBlob`, `transferControlToOffscreen`, the placeholder canvas), the 2D rendering context with every mixin (`CanvasState`, `CanvasTransform`, `CanvasCompositing`, `CanvasImageSmoothing`, `CanvasFillStrokeStyles`, `CanvasShadowStyles`, `CanvasFilters`, `CanvasRect`, `CanvasDrawPath`, `CanvasUserInterface`, `CanvasSettings` (`getContextAttributes`), `CanvasText`, `CanvasDrawImage`, `CanvasImageData`, `CanvasPathDrawingStyles`, `CanvasTextDrawingStyles`, `CanvasPath`), `CanvasGradient` (linear, radial and conic), `CanvasPattern`, `TextMetrics`, `ImageData` (with its color space and pixel format), `Path2D`, the context settings (`alpha`, `colorSpace`, `colorType`, `desynchronized`, `willReadFrequently`), the drawing model, pixel manipulation, color spaces and color correction, serialization of bitmaps to files, security with the origin-clean flag, premultiplied alpha; `ImageBitmapRenderingContext`; `OffscreenCanvas` with `OffscreenCanvasRenderingContext2D`, `convertToBlob` and `transferToImageBitmap`; `ImageBitmap` and `createImageBitmap` with every option (`imageOrientation`, `premultiplyAlpha`, `colorSpaceConversion`, `resizeWidth`, `resizeHeight`, `resizeQuality`, cropping); and what a profile's browser ships beyond the pinned text (canvas layers, HDR headroom, placing elements in a canvas) as parts of that profile.
- **Images in documents:** HTML's `img` element (the update-the-image-data algorithm, selecting an image source from `srcset` with density and width descriptors and `sizes`, `picture` with `source` and its media and type conditions, `decode()`, `loading` with lazy loading, `decoding`, `fetchpriority`, `crossorigin`, `referrerpolicy`, `naturalWidth`, `naturalHeight`, `complete`, `currentSrc`, the list of available images, broken images and their rendering, image maps), and the painting of CSS images (`background-image`, `border-image`, `list-style-image`, `content`, gradients, `image-set()`, `cross-fade()`, `object-fit` and `object-position`, `image-rendering`, `image-orientation`), whose syntax is spec 022's.
- **SVG 2** (W3C, the latest published edition, with what each profile's browser implements of SVG 1.1 where it differs): document structure (`svg`, `g`, `defs`, `symbol`, `use` with its shadow trees, `switch`, `desc`, `title`, `metadata`), styling with presentation attributes, geometry properties, coordinate systems, transformations and units (`viewBox`, `preserveAspectRatio`, `transform`), paths (the path data grammar, error handling, path length), basic shapes, text (`text`, `tspan`, `textPath`, glyph positioning with `x`, `y`, `dx`, `dy` and `rotate`, `textLength` and `lengthAdjust`, text layout with CSS), embedded content (`image`, `foreignObject`), painting (`fill`, `stroke` with its properties, markers, `paint-order`, `vector-effect`, rendering hints), paint servers (gradients with spread methods and units, patterns), scripting and interactivity (events, `pointer-events`, `cursor`), linking, and the SVG DOM (`SVGElement`, `SVGGraphicsElement` with `getBBox`, `getCTM` and `getScreenCTM`, `SVGGeometryElement` with `getTotalLength`, `getPointAtLength`, `isPointInFill` and `isPointInStroke`, the animated value interfaces, lengths, angles, numbers, transforms and their lists).
- **SVG animation:** SVG Animations Level 2 (`svg-animations`) and SMIL Animation (`smil-animation`), which it calls the normative definition of nearly all of its attributes: SVG's animation elements (`animate`, `set`, `animateMotion` with `mpath`, `animateTransform`) with SMIL's timing model (begin and end lists with offsets, syncbases, events, repetitions, `accessKey()`, `wallclock()`, `indefinite` and hyperlinks, `dur`, `repeatCount`, `repeatDur`, `fill`, `restart`, `min` and `max`), calculation modes (discrete, linear, paced, spline), additive and cumulative animation, the sandwich model, and the timing DOM.
- **Filter Effects 1 and 2, CSS Masking 1, Compositing and Blending 1:** the `filter` element and every filter primitive with its formula (`feBlend`, `feColorMatrix`, `feComponentTransfer`, `feComposite`, `feConvolveMatrix`, `feDiffuseLighting` and `feSpecularLighting` with their light sources, `feDisplacementMap`, `feDropShadow`, `feFlood`, `feGaussianBlur`, `feImage`, `feMerge`, `feMorphology`, `feOffset`, `feTile`, `feTurbulence`), the filter region and resolution, `color-interpolation-filters`, CSS filter functions as their equivalent primitives, `backdrop-filter`; clipping paths (shapes and `clipPath`) and masks (mask layers, `mask` elements, luminance and alpha modes); `mix-blend-mode`, `isolation` and `background-blend-mode` with spec 065's blending.
- **Geometry Interfaces 1:** `DOMPoint`, `DOMRect`, `DOMQuad` and `DOMMatrix` with their read-only forms, operations and serialization, and parsing from CSS transform lists (spec 022).
- **SVG Paths and SVG Integration,** and placing elements in a canvas (`drawElementImage` with its paint events, Chromium's profile, from its source while no text has it).
- **Embedding SVG:** inline in HTML (spec 020's parser), as a standalone document (spec 020's XML parser), in `iframe`, `object` and `embed`, and as an image (secure animated and static modes: no scripts, no external resources).
- **Frames:** the paint order of CSS 2 Appendix E and its successors with stacking contexts (spec 022 FR13's display list), compositing layers (transforms in 3D, opacity, filters, masks, `will-change`, canvases, videos), scrolling and its offsets, and the frame presented at each rendering opportunity (spec 020 FR5).

## Terms

- **Drawing model**: HTML's order for each 2D drawing operation (§4.12.5.1.22): the shape in its coordinate space, converted to the canvas's color space, multiplied by the global alpha, filtered, then the shadow of the filtered image, and both composited with the operator within the clipping region.
- **Origin-clean**: the flag of a canvas or `ImageBitmap` that becomes false when cross-origin content is drawn into it, after which read-backs throw `SecurityError`.
- **Frame**: the pixels a document presents at one rendering opportunity, an observation (spec 001 FR3).

## Requirements

### Canvas

- **FR1 — The canvas element.** Its intrinsic size from `width` and `height` with resets on change, the context modes with their exclusivity and `null` answers, the output bitmap, `toDataURL` and `toBlob` with types, qualities and fallbacks (FR8), `transferControlToOffscreen` with its placeholder that is updated at rendering opportunities, and its rendering as a replaced element (spec 022) MUST follow HTML.
- **FR2 — The 2D context's state and model.** Every attribute and method of the mixins in the Scope MUST follow HTML: the state and its stack (`save`, `restore`, `reset`, `isContextLost`), transforms (with `DOMMatrix` arguments), compositing with every operator of Compositing and Blending, image smoothing with its qualities as the profile's filters, fill and stroke styles (colors parsed by spec 022, gradients with their color stops and interpolation, conic gradients, patterns with their repetition and transforms), shadows (offset, color, and a blur that HTML defines as a Gaussian with half the blur as its standard deviation), filters (CSS filter strings and references to SVG filters, FR6), rectangles, paths with `fill`, `stroke` and `clip` under both fill rules, `isPointInPath` and `isPointInStroke`, `drawFocusIfNeeded` (HTML no longer has `scrollPathIntoView`; a profile whose browser still has it carries it as its own), and the drawing model in its order. Geometry, stroking with dashes, joins and caps, rasterization and compositing MUST come from spec 065.
- **FR3 — Paths.** `CanvasPath`'s operations (`moveTo`, `lineTo`, `quadraticCurveTo`, `bezierCurveTo`, `arcTo`, `arc`, `ellipse`, `rect`, `roundRect` with its radii rules, `closePath`) with their errors and degenerate cases, and `Path2D` (`addPath` with a transform, construction from another path or from SVG path data, FR10) MUST follow HTML.
- **FR4 — Text.** `fillText`, `strokeText` and `measureText` with the text preparation algorithm (font from `font` parsed as CSS, `textAlign`, `textBaseline`, `direction`, `letterSpacing`, `wordSpacing`, `fontKerning`, `fontStretch`, `fontVariantCaps`, `textRendering`, `lang`, and `maxWidth`'s condensing), every field of `TextMetrics`, and glyphs from spec 064 MUST follow HTML. Canvas text is laid out as an inline box, not as bare glyphs: white space becomes spaces as `white-space: pre` would keep it, the content language applies, and both directions may mix in one string, so it builds on spec 022's inline layout and spec 061's bidirectional algorithm; how a font is condensed for `maxWidth` is left open by the text and is the profile's.
- **FR5 — Images and pixels.** `drawImage` from every `CanvasImageSource` (images, SVG images, videos at their current frame, canvases, `ImageBitmap`, `OffscreenCanvas`, `VideoFrame`) with source and destination rectangles, orientation and smoothing; `createImageData`, `getImageData` and `putImageData` with dirty rectangles, color spaces (spec 065) and pixel formats (8-bit and float16), with premultiplication's loss as HTML allows it; and the settings `alpha`, `colorSpace` and `colorType`, MUST be exact; `willReadFrequently` and `desynchronized` MUST NOT change any result.
- **FR6 — Origin-clean.** Every rule that clears the origin-clean flag (cross-origin images without CORS, videos, canvases and bitmaps that are not clean, SVG images with what the text names) and every read-back that throws `SecurityError` on a canvas that is not clean MUST follow HTML.
- **FR7 — ImageBitmap, OffscreenCanvas and the bitmap renderer.** `createImageBitmap` from every source with every option and its errors and promise timing (as choices within the text); `ImageBitmap`'s transfer and close; `OffscreenCanvas` in windows and workers (spec 024) with its contexts, `convertToBlob`, `transferToImageBitmap` and the commit of frames to the placeholder; and `ImageBitmapRenderingContext`'s `transferFromImageBitmap`, MUST follow HTML.
- **FR8 — Encoding bitmaps.** `toDataURL`, `toBlob` and `convertToBlob` MUST produce, for PNG, a valid stream whose decoding (spec 066) is the bitmap, and for JPEG and WebP a valid stream of the requested type and size; the stream itself is an allowed set unless a profile pins its browser's encoder (library, version and settings), which makes it exact. An unsupported type MUST fall back to PNG as HTML says.

### Images in documents

- **FR9 — The img element and CSS images.** HTML's algorithms for `img` and `picture` MUST be transcribed and executed: source selection with descriptors, `sizes` evaluated with media queries (spec 022), the update of the image data with its microtasks and events, the list of available images, `decode()` with its promises, lazy loading with its intersection conditions (as spec 022 computes them), `decoding` as no change in any result, `fetchpriority` through spec 069, natural sizes with density corrections and orientation, animated images with their timing (spec 066) advanced at rendering opportunities, broken images (a PDF among them: an `img` whose resource is a PDF gives its error in all three pinned browsers, and a PDF in a frame is spec 070 FR18's, its viewer's page part of that frame), and image maps; and every CSS image painted with `object-fit`, `object-position`, `image-rendering`, `image-orientation` and gradients' color interpolation through spec 065.

### SVG

- **FR10 — SVG's rendering model and DOM.** Every element and property of SVG 2 in the Scope MUST be rendered as SVG 2 defines it: the path data grammar with rendering up to the first error, basic shapes as their equivalent paths, `use` with its shadow trees and their styling, `switch` with its conditional processing, `symbol`, `viewBox` and `preserveAspectRatio`, markers with their orientation, `paint-order`, `vector-effect`, gradients and patterns with every attribute and inheritance through `href`, text with its positioning attributes, `text-anchor` with its text chunks, `textPath` with `startOffset`, `side`, `method` and `spacing`, `textLength`, wrapped text (`inline-size`, `shape-inside`), and characters to glyphs by spec 064 FR16, `foreignObject` with spec 022's layout, and `image`; and the SVG DOM MUST answer from the model, `SVGTextContentElement` included (`getNumberOfChars`, `getComputedTextLength`, `getSubStringLength`, `getStartPositionOfChar`, `getEndPositionOfChar`, `getExtentOfChar`, `getRotationOfChar`, `getCharNumAtPosition`, `selectSubString`), with `getTotalLength` and `getPointAtLength` exact on lines and arcs and, on curves, within the profile's stated precision.
- **FR11 — SVG animation.** The timing model MUST compute each animation's intervals from its begin and end lists, syncbases, events, repetitions, `fill`, `restart`, `min` and `max`; every calculation mode, `keyTimes`, `keySplines`, `keyPoints`, `by`, `from`, `to` and `values`, additive and cumulative behavior, and the sandwich model MUST follow the text, with the document's clock advanced by the event loop (spec 014) and the timing DOM (`beginElement`, `endElement`, `getStartTime`, `getCurrentTime`, `pauseAnimations`, `setCurrentTime`) exact.
- **FR12 — Filters, masks and blending.** Every filter primitive MUST compute its formula from its inputs (`SourceGraphic`, `SourceAlpha`, named results, and `BackgroundImage`, `BackgroundAlpha`, `FillPaint` and `StrokePaint` as the text and the profile define them, with tainted inputs as the text restricts them) in the filter region, at a resolution that is the profile's since Filter Effects removed `filterRes`, in the color space `color-interpolation-filters` names: `feTurbulence` exactly by its normative code; `feGaussianBlur` by its Gaussian, or by the three box blurs the text allows from a standard deviation of 2 (a set, narrowed by the profile); lighting by its formulas with surface normals and light sources; and the rest exactly. CSS filter functions MUST be their equivalent primitives, `backdrop-filter` MUST filter what is behind the element in its backdrop root, clipping paths and masks MUST follow CSS Masking, and blending and isolation MUST follow Compositing and Blending through spec 065.
- **FR13 — Embedding SVG.** SVG in each embedding (inline, standalone, `iframe`, `object`, `embed`, and as an image in the secure animated or static mode, where scripts and external resources are not run or fetched) MUST follow SVG 2 and HTML.

### Geometry and frames

- **FR14 — Geometry Interfaces.** Every interface of Geometry Interfaces 1 with its operations (multiplication, inversion, the 2D and 3D forms, `fromMatrix`, `fromFloat32Array`, `fromFloat64Array`), its serialization, and `DOMMatrix`'s parsing of CSS transform lists MUST follow the text.
- **FR15 — Frames.** At each rendering opportunity (spec 020 FR5) the display list of spec 022 FR13 MUST be painted in CSS's paint order with its stacking contexts, compositing layers (3D transforms with their flattening and backface visibility, opacity, filters, masks, blend modes, canvases, videos, iframes), scroll offsets, and caret and selection painting, and rasterized into the frame's pixels through spec 065; presenting it MUST log a draw effect. Frame timing and scrolling animations are choices within the profile's rules.
- **FR16 — Profiles.** Each browser profile MUST pin, checked by running its browser: its rasterizer (the Skia port for Chromium and for WebKit on Linux, Firefox's rasterizer and compositor), its image smoothing filters, its blur, its curve flattening for SVG lengths, its encoders (FR8), what it implements of SVG 2 and of SVG 1.1 where they differ, its SMIL support, and its canvas extensions. A frame MUST be exact under a profile whose browser rasterizes in software with pinned fonts, and an allowed set within the profile's stated tolerance otherwise (DEC-2).

### Order, checks and proofs

- **FR17 — Order of work.** *(review)* Phase 1 (spec 006 M18): FR1 to FR6, FR9 for `img`, FR14 and FR15 for the pages of spec 020's and spec 022's suites. Phase 2: FR7, FR8, FR10, FR12, FR13. Phase 3: FR11 and FR16's profiles in full. Until a feature is on `main`, a page that reaches it MUST stop with `unsupported` and its section. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR18 — Conformance.** These WPT directories MUST run under spec 004 FR2, reference tests compared by frames (FR15), each checked to exist at the pinned commit: `content-dpr` (the `Content-DPR` header's effect on an image's density, with FR9), `html/canvas/element` and `html/canvas/offscreen` with every subdirectory, `html/semantics/embedded-content/the-canvas-element`, `imagebitmap-renderingcontext`, `html/semantics/embedded-content/the-img-element`, `html/semantics/embedded-content/image-maps`, `html/semantics/embedded-content/the-area-element`, `css/css-image-animation`, `html/semantics/embedded-content/the-object-element`, `html/semantics/embedded-content/the-embed-element`, `svg` with every subdirectory (`animations`, `as-image`, `coordinate-systems`, `embedded`, `extensibility`, `fonts`, `geometry`, `interact`, `linking`, `painting`, `path`, `pservers`, `render`, `scripted`, `shapes`, `struct`, `styling`, `svg-in-svg`, `text`, `types` and the rest), `css/filter-effects`, `css/css-masking`, `css/compositing`, `css/css-images` (painting), `css/geometry`, `element-timing` and `paint-timing`. resvg's rendering tests (Apache-2.0) MUST run as a further SVG suite. `cargo xtask differential <browser> --layout` MUST compare frames with each browser's under its profile.
- **FR19 — Theorems.** These MUST be proved:
  - `origin_clean_monotone`: once a canvas or bitmap is not origin-clean, no operation makes it clean again except the two HTML names: changing the canvas's `width` or `height`, which clears the bitmap and resets the flag (§4.12.5.6), and the bitmap renderer's `transferFromImageBitmap`, which sets it to true or to the flag of the bitmap it receives;
  - `save_restore_inverse`: `restore` after `save` gives back every part of the drawing state;
  - `path_parse_prefix`: SVG's path data parser is total and renders exactly the longest valid prefix;
  - `drawing_model_order`: a 2D operation's shadow is composited before its shape, and both are clipped by the clipping region in force;
  - `image_data_round_trip`: `putImageData` then `getImageData` gives back the same pixels for every opaque color the canvas's format represents (HTML lets pixels that are not opaque come back different);
  - `smil_intervals_ordered`: the intervals an animation's timing model computes are disjoint and in increasing order.

## The shape in Lean

```lean
namespace Web.Graphics

structure DrawingState where
  transform : Matrix
  clip : Region
  styles : Styles                  -- fill, stroke, shadow, line, text, compositing, smoothing, filter
  …

namespace Canvas2D
  structure Context where (bitmap : Bitmap) (state : DrawingState) (stack : List DrawingState) (path : Path) (originClean : Bool)
  /-- One method call: the new context, its effects (a draw effect for each operation), and a `SecurityError` where read-back is refused. -/
  def call : Profile → Context → Method → Args → Except DOMException (Context × List Effect)
end Canvas2D

namespace Svg
  def render : Profile → Document → Viewport → Time → DisplayList          -- FR10 to FR12
  def intervals : TimingSpec → Clock → List Interval                         -- FR11
end Svg

def frame : Profile → Document → RenderState → Frame                         -- FR15

theorem save_restore_inverse (p : Profile) (c : Canvas2D.Context) :
    (Canvas2D.call p c .save [] >>= fun (c', _) => Canvas2D.call p c' .restore []).map (·.1.state) = .ok c.state
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite wpt/html/semantics/embedded-content/the-canvas-element`; `TODO suite wpt/html/canvas/element/canvas-host` | conformance |
| FR2 | `suite operations/canvas`, `suite operations/held`; `TODO suite wpt/html/canvas/element` (`the-canvas-state`, `transformations`, `compositing`, `fill-and-stroke-styles`, `shadows`, `filters`, `line-styles`); `TODO theorem Web.Graphics.save_restore_inverse`; `TODO theorem Web.Graphics.drawing_model_order` | conformance, proof |
| FR3 | `TODO suite wpt/html/canvas/element/path-objects` | conformance |
| FR4 | `TODO suite wpt/html/canvas/element/text` | conformance |
| FR5 | `TODO suite wpt/html/canvas/element/drawing-images-to-the-canvas`, `TODO suite wpt/html/canvas/element/pixel-manipulation`; `TODO theorem Web.Graphics.image_data_round_trip` | conformance, proof |
| FR6 | `TODO theorem Web.Graphics.origin_clean_monotone` | proof |
| FR7 | `TODO suite wpt/html/canvas/offscreen`, `TODO suite wpt/imagebitmap-renderingcontext` | conformance |
| FR8 | `TODO encoded_bitmaps_decode` | unit |
| FR9 | `TODO suite wpt/html/semantics/embedded-content/the-img-element`, `TODO suite wpt/css/css-images` | conformance |
| FR10 | `suite operations/shapes`, `suite operations/strokes`, `suite operations/boxes`, `suite operations/markers`, `suite operations/paints`, `suite operations/reflecting`, `suite operations/pointers`, `suite operations/svgtext`, `suite operations/textpictures`, `suite operations/switches`, `suite operations/links`, `suite operations/svgscripts`, `suite operations/svginterfaces`, `suite operations/pathdata`, `suite operations/viewspec`, `suite operations/transforms`, `suite operations/combining`; `TODO suite wpt/svg`; `TODO theorem Web.Graphics.path_parse_prefix` | conformance, proof |
| FR11 | `suite operations/animation`, `suite operations/smil`, `suite operations/attributes`, `suite operations/held`; `TODO suite wpt/svg/animations`; `TODO theorem Web.Graphics.smil_intervals_ordered` | conformance, proof |
| FR12 | `suite operations/filters`, `suite operations/effects`, `suite operations/masks`, `suite operations/backdrops`, `suite operations/blending`; `TODO suite wpt/css/filter-effects`, `TODO suite wpt/css/css-masking`, `TODO suite wpt/css/compositing` | conformance |
| FR13 | `suite operations/embedded`, `suite operations/views`, `suite operations/held`; `TODO suite wpt/svg/as-image`, `TODO suite wpt/html/semantics/embedded-content/the-object-element` | conformance |
| FR14 | `suite operations/geometry`; `TODO suite wpt/css/geometry` | conformance |
| FR15 | `TODO xtask differential chromium --layout` (frames) | differential |
| FR16 | `TODO frames_match_chromium_software_raster` | differential |
| FR17 | `review: phase order; unsupported features stop with their section` | review |
| FR18 | `TODO xtask conformance wpt` (FR18's directories, reference tests by frames); `TODO suite resvg` | conformance |
| FR19 | `TODO theorem Web.Graphics.origin_clean_monotone`, `TODO theorem Web.Graphics.save_restore_inverse`, `TODO theorem Web.Graphics.path_parse_prefix`, `TODO theorem Web.Graphics.drawing_model_order`, `TODO theorem Web.Graphics.image_data_round_trip`, `TODO theorem Web.Graphics.smil_intervals_ordered` | proof |

## Decision log

### DEC-1 — Pixels computed, not chosen

This spec first had what a GPU, a decoder or a rasterizer computes as choices, with a rasterizer last (Dec 28 2026, after vjeux's "Okay please put the whole browser in the plan"). vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it", then "Same for glsl" and "Same for image loading...". Pixels now come from spec 065, text from spec 064, images from spec 066, shaders from spec 067 (through spec 026) and media from spec 068 (through spec 027); this spec keeps the 2D APIs, SVG and frames. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exact frames need software rasterization

GPU rasterization varies with the hardware, so a frame can be compared bit for bit only when the browser rasterizes in software, with pinned fonts; otherwise it is compared within its profile's tolerance. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive, by the texts' tables of contents

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every part of HTML's canvas section and `img` element, SVG 2 with its DOM and animation, Filter Effects, CSS Masking, Compositing and Blending, Geometry Interfaces, the embeddings of SVG, and frames, with the WPT directories each checked to exist (the earlier `offscreen-canvas` directory does not exist; its tests are `html/canvas/offscreen`). Coordinator's decision, Dec 28 2026.
