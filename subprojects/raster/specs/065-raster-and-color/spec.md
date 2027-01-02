**ID**: `065-raster-and-color` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: raster · **Builds on**: spec 012, spec 060

# 2D rasterization, compositing and color

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

How drawing becomes pixels: path geometry and stroking, anti-aliased coverage, clips and masks, paints, compositing and blending, filters and shadows, image resampling, and color spaces with their conversions and profiles. The standards define these by formulas and algorithms, which are exact here. They leave anti-aliasing, resampling filters, approximations of blurs and the precision of color arithmetic to the implementation, so each engine profile pins its engine's, and a browser's pixels are checked exactly against its profile, or against the allowed set where its engine is not known (spec 001 FR13). A standalone sub-project (spec 060).

This spec owns the mathematics and the engines' arithmetic. The canvas API with its state, and the trees of SVG and HTML that are painted, are spec 023's; the parsing, computed values and serialization of CSS are spec 022's; glyph outlines and glyph masks are spec 064's; image files are spec 066's; decoded video frames are spec 068's; programmable shaders are spec 067's.

## Terms

- **Exact coverage**: the area of the part of a pixel's square that lies inside a filled region.
- **Engine rasterizer**: what a browser draws with, for example Skia in Chromium.
- **Working arithmetic**: the number formats an engine computes colors in (8-bit integers, 16-bit fixed point, binary16, binary32), a profile parameter.
- **Bitmap**: a rectangle of pixels with a component format, a way to store alpha (premultiplied, straight, or none) and a color space.
- **Paint**: what gives a shape its color at each point: a solid color, a gradient, a pattern or an image.
- **Source, backdrop, group**: as Compositing and Blending defines them.
- **Reading**: what this project takes a standard to say where its text is wrong, contradicts itself or another standard, or says nothing (FR15).

## Standards

Each is pinned in `external.toml` at its latest published version (spec 003 FR7). A section that is not listed holds no computation: introductions, DOM interfaces, change lists.

| Standard | Sections | Here |
|---|---|---|
| HTML, the canvas element | line styles, "trace a path" (§4.12.5.1.4); building paths (§4.12.5.1.6); `Path2D` (§4.12.5.1.7) | FR1, FR9 |
| | transformations (§4.12.5.1.8); fill and stroke styles (§4.12.5.1.10); rectangles (§4.12.5.1.11); drawing paths, clipping, `isPointInPath`, `isPointInStroke` (§4.12.5.1.13) | FR1, FR2, FR8, FR10 |
| | drawing images (§4.12.5.1.15); pixel manipulation (§4.12.5.1.16); compositing (§4.12.5.1.17); image smoothing (§4.12.5.1.18) | FR3, FR6, FR11 |
| | shadows, filters, externally defined filters, the drawing model (§4.12.5.1.19 to .22) | FR4, FR11 |
| | color spaces and their conversion (§4.12.5.4); serializing a bitmap (§4.12.5.5, with spec 066 FR14); premultiplied alpha (§4.12.5.7); `ImageData` (§8.11.1); `ImageBitmap` (§8.11.2) | FR5, FR6, FR11 |
| SVG 2 | rendering model (chapter 3: groups, painting shapes and raster images, filtering, clipping and masking, parent compositing); geometry properties (7); coordinate systems, bounding boxes, `vector-effect` (8) | FR1, FR3, FR4, FR10 |
| | paths: path data and its grammar, out-of-range arcs, reflected control points, zero-length segments, errors, distance along a path (9); basic shapes (10) | FR1 |
| | painting: fill, stroke, dash positions, cap and join shapes, markers, `paint-order`, `color-interpolation`, `shape-rendering`, `image-rendering` (13); gradients, stops and patterns (14) | FR1, FR2, FR6, FR8, FR9 |
| Compositing and Blending 1 and 2 | simple alpha compositing (§5), the general formula (§6), backdrops (§7), groups (§8), the Porter–Duff operators with `plus-lighter` and `plus-darker` of level 2 (§9), blend modes (§10) | FR3 |
| Filter Effects 1 and 2 | filter functions and their interpolation (§6, §14), filter regions (§8), all primitives (§9), `color-interpolation-filters` (§10), light sources (§11), `filter()` images (§12), the shorthands as primitives (§13), tainted primitives (§15); `backdrop-filter` (level 2) | FR4 |
| CSS Masking 1 | `clip-path` (§5), `clipPath` and `clip-rule` (§6), mask layers with their positioning and compositing (§7), `mask-border` (§8), `mask` and `mask-type` (§9), `clip` (appendix A) | FR10 |
| CSS Shapes 1 and 2, CSS Backgrounds and Borders 3, CSS Borders and Box Decorations 4, CSS Transforms 1 and 2 | basic shapes; rounded corners with the reduction of overlapping radii, `corner-shape`, border and `border-image` geometry, `box-shadow`; 2D and 3D matrices, `perspective`, flattening | FR1, FR4 |
| CSS Images 3 and 4 | linear, radial, conic and repeating gradients, color stop lists, coloring the gradient line, fix-up (§3); concrete object sizes, `object-fit`, `object-position`; `image-orientation`, `image-rendering`, `image-resolution`; `cross-fade()`, `image()`, `stripes()`, interpolation of images | FR6, FR8 |
| CSS Color 4 | every section with a computation: syntaxes' values, `none` and powerless components (§4), named, system and quirky colors (§6, appendices A and B), `hsl()`, `hwb()`, `lab()`, `lch()`, `oklab()`, `oklch()`, `color()` (§5 to §10), conversion (§11), comparison (§12), interpolation (§13), gamut mapping (§14), resolution (§15), color differences (§20) | FR5 |
| CSS Color 5 | `color-mix()` (§3), relative colors (§4), custom profiles (§5), `device-cmyk()` (§6), `light-dark()` (§7), `contrast-color()` (§8) | FR5, FR14 |
| CSS Color HDR 1 | headroom and `dynamic-range-limit` (§3), `hdr-color()` (§5), `ictcp()`, `jzazbz()`, `jzczhz()` (§6), `rec2100-pq`, `rec2100-hlg`, `rec2100-linear` (§8), compositing SDR and HDR (§9), ΔE~ITP~ (§12) | FR5 |
| ICC.1 | number types, profile connection spaces and rendering intents (§4, §6), the header, tag table and all profile classes (§7, §8), tags (§9), tag types (§10); versions 2 and 4 | FR14 |
| ITU-T H.273, BT.601, BT.709, BT.2020, BT.2100, IEC 61966-2-1 | the code points of primaries, transfer functions and matrix coefficients, full and narrow range | FR5 |
| OpenType, `COLR` and `CPAL` | version 1's paints, extend modes, transforms and composite modes, as spec 064 FR5 hands them over | FR3, FR8 |

## The shape in Lean

What the other lanes code against (spec 006 FR5). Coordinates are rational numbers, in pixels; x grows to the right and y down. The pixel (i, j) is the square from (i, j) to (i + 1, j + 1).

```lean
namespace Raster

structure Point where (x y : Rat)
/-- A piece of a contour, from the point before it. -/
inductive Segment where
  | line (p : Point) | quad (c p : Point) | cubic (c₁ c₂ p : Point)
/-- `closed` matters to strokes only: filling takes every contour as closed. -/
structure Contour where (start : Point) (segments : List Segment) (closed : Bool := true)
abbrev Path := List Contour
/-- (x, y) goes to (a x + c y + e, b x + d y + f). -/
structure Transform where (a b c d e f : Rat)
def Path.transform : Transform → Path → Path
inductive FillRule where | nonzero | evenodd

structure Edge where (a b : Point)
/-- Decided exactly, by the winding number. -/
def inside (rule : FillRule) (edges : List Edge) (p : Point) : Bool
/-- The exact coverage of the pixel (i, j) by what straight edges bound. -/
def coverage (rule : FillRule) (edges : List Edge) (i j : Int) : Rat

/-- Each curve halved `n` times, then the chords of its parts. -/
def Path.flatten (n : Nat) (path : Path) : List Edge
/-- What every flattening agrees on from some `n` on. -/
def Path.Inside (rule : FillRule) (path : Path) (p : Point) : Prop
/-- A lower and an upper bound of the exact coverage of the pixel (i, j), closer by 4 or more with each `n`. -/
def Path.coverage (rule : FillRule) (path : Path) (i j : Int) (n : Nat) : Rat × Rat

/-- Of the centres of N × N equal cells of a pixel, the share that is inside is its coverage, up to a constant over N. -/
theorem exact_coverage_is_area : 0 < N →
    (((centres i j N).countP (inside rule edges) : Rat) / (N * N) - coverage rule edges i j).abs ≤
      (edges.length * edges.length + 5 * edges.length) / N
/-- The share of those centres that are inside a path with curves comes as close as one likes to each pair of bounds. -/
theorem curved_coverage_is_area : 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → 0 < N →
    (path.coverage rule i j n).1 - ε ≤ path.share rule i j N ∧ path.share rule i j N ≤ (path.coverage rule i j n).2 + ε
```

Pictures (FR11), `Raster.Space` and `Raster.Bitmap`:

```lean
/-- What a picture says of its colors: a name of CSS, the numbers of H.273, an ICC profile, or what was measured. -/
inductive Space where
  | srgb | srgbLinear | displayP3 | displayP3Linear | a98Rgb | prophotoRgb | rec2020 | rec2100Pq | rec2100Hlg | rec2100Linear
  | codePoints (primaries transfer : Nat) | profile (icc : ByteArray) | measured (transfer : Option Transfer) (primaries : Option Primaries)

inductive Storage where | unorm (bits : Nat) | extended (bits black white : Nat) | float16 | float32
/-- A number in a pixel, from its lowest bit on. The first byte of a pixel is the lowest one. -/
structure PixelFormat.Part where (channel : Channel) (offset : Nat) (storage : Storage)
structure PixelFormat where (bytes : Nat) (parts : List PixelFormat.Part)
/-- Row by row, from the top left on, with nothing between the rows. -/
structure Plane where (width height : Nat) (format : PixelFormat) (bytes : ByteArray) (size_eq : bytes.size = width * height * format.bytes)
/-- What a sample stands for, exactly. -/
def Plane.value? (p : Plane) (x y : Nat) (channel : Channel) : Option Rat
theorem Plane.numbers_of_build : format.isValid → format.fits (numbers x y) →
    (Plane.build width height format numbers).numbers? x y = if x < width ∧ y < height then some (numbers x y) else none

inductive AlphaStorage where | none | straight | premultiplied
/-- What can be drawn, and drawn on. -/
structure Bitmap where (plane : Plane) (alpha : AlphaStorage) (space : Space)
/-- What a decoder gives. A sample of a plane is for so many pixels across and down, and the first one is at `first`. -/
structure SampledPlane where (plane : Plane) (across down : Rat) (first : Option (Rat × Rat))
/-- Quarters of a turn, clockwise, and then a flip from left to right. -/
structure Orientation where (quarters : Fin 4) (isFlipped : Bool)
structure Picture where
  (width height : Nat) (planes : List SampledPlane) (alpha : AlphaStorage) (space : Space) (matrix : Nat) (isFull : Option Bool)
  (shown? : Option Crop) (orientation : Orientation) (display? : Option (Nat × Nat)) (mastering? : Option Mastering) (light? : Option LightLevel)
```

These come with their requirements, and this section then follows the code in the same commit:

```lean
/-- FR9. -/
inductive Cap where | butt | round | square
inductive Join where | miter | round | bevel
structure Stroke where (width : Rat) (cap : Cap) (join : Join) (miterLimit : Rat) (dashes : List Rat) (dashOffset : Rat)

/-- FR5. What CSS Color 4 and 5 and CSS Color HDR call a color space: that of a picture, or one that only colors have. -/
inductive ColorSpace where
  | rgb (space : Space) | xyzD50 | xyzD65 | lab | lch | oklab | oklch | hsl | hwb | ictcp | jzazbz | jzczhz
/-- `none` is a missing component. -/
structure Color where (space : ColorSpace) (components : List (Option Rat)) (alpha : Option Rat)
/-- A color of one space in another: exact where the formulas are rational, and an interval that closes with `n` elsewhere. -/
def Color.to (space : ColorSpace) (n : Nat) (c : Color) : Interval Color

/-- FR3. -/
inductive Operator where
  | clear | copy | destination | sourceOver | destinationOver | sourceIn | destinationIn | sourceOut | destinationOut
  | sourceAtop | destinationAtop | xor | lighter | plusLighter | plusDarker
inductive BlendMode where
  | normal | multiply | screen | overlay | darken | lighten | colorDodge | colorBurn | hardLight | softLight
  | difference | exclusion | hue | saturation | color | luminosity

/-- FR8. An angle is exact in the unit its standard gives it in. -/
inductive Angle where | turns (t : Rat) | radians (r : Rat)
structure Stop where (offset : Rat) (color : Color) (hint : Option Rat := none)
inductive Extend where | pad | repeat | reflect
inductive GradientShape where
  | linear (a b : Point) | radial (c₀ : Point) (r₀ : Rat) (c₁ : Point) (r₁ : Rat) | conic (c : Point) (from to : Angle)
/-- `transform` comes after the shape: the color at a point is the shape's at the inverse point. -/
structure Gradient where
  (shape : GradientShape) (stops : List Stop) (extend : Extend) (space : ColorSpace) (hue : HueMethod) (premultiplied : Bool)
  (transform : Transform)
inductive Paint where | solid (c : Color) | gradient (g : Gradient) | pattern (p : Pattern)
/-- What is drawn: `COLR`'s graphs of paints, groups of SVG and CSS, and layers of a canvas are of this type. -/
inductive Drawing where
  | paint (p : Paint) | clip (path : Path) (rule : FillRule) (child : Drawing) | transform (t : Transform) (child : Drawing)
  | layers (children : List Drawing) | composite (op : Operator) (blend : BlendMode) (backdrop source : Drawing)
  | opacity (alpha : Rat) (child : Drawing) | filter (f : Filter) (child : Drawing) | mask (m : Mask) (child : Drawing)

/-- FR12. The exact answers are a profile too. -/
structure Profile where …
def Profile.exact : Profile
```

## Requirements

- **FR1 — Geometry.**
  - *Paths* of lines, quadratic and cubic Béziers MUST be exact, with elliptical arcs, circles, ellipses, rectangles and rounded rectangles as closing rational bounds where they are irrational. These MUST be built as their standards define: HTML's `moveTo`, `closePath`, `lineTo`, `quadraticCurveTo`, `bezierCurveTo`, `arcTo`, `arc`, `ellipse`, `rect`, `roundRect` (negative sizes, one to four radii, the common scale of overlapping corners) and `Path2D` with `addPath` and SVG path data; SVG's path data (`M`, `L`, `H`, `V`, `C`, `S`, `Q`, `T`, `A`, `Z`, relative and absolute), with its correction of out-of-range arcs, its reflected control points, and its rule that a path with an error is drawn up to the error; SVG's basic shapes as their equivalent paths, `rx` and `ry` with `auto` included; CSS's basic shapes `inset()`, `xywh()`, `rect()`, `circle()`, `ellipse()`, `polygon()`, `path()` and `shape()`; and rounded and shaped corners with their reduction.
  - *Transforms* MUST be exact: affine ones, 3D matrices with perspective and the clipping of what is behind the viewer, `viewBox` with `preserveAspectRatio`, and `vector-effect` (`non-scaling-stroke`, `non-scaling-size`, `non-rotation`, `fixed-position`).
  - *Measures* MUST be given: a path's length and the point and direction at a distance (`getTotalLength`, `getPointAtLength`, `pathLength`, `offset-path`, text on a path), the vertices and angles of markers, and SVG's bounding boxes (fill, stroke, markers, clipped).
  - *Flattening*, and any other approximation of a curve, conic or arc by an engine, MUST be the profile's.
- **FR2 — Coverage.** Filling with the nonzero and even-odd rules MUST give each pixel its exact coverage and, per profile, its engine rasterizer's coverage (analytic or supersampled anti-aliasing, the engine's fixed-point precision, its choice of algorithm by the size and shape of the path, its limits on coordinates), written as spec 003 FR14 allows; a closed rasterizer MUST be an allowed set within the profile's stated tolerance. Filling without anti-aliasing (`shape-rendering`, and where an engine turns it off) MUST decide each pixel by the engine's sampling point and rule for ties. Theorems MUST state that every coverage is between 0 and 1, that exact coverage is the area, and that the coverages of disjoint regions add. `isPointInPath`, `isPointInFill` and hit testing on shapes MUST answer by the winding number, points on the outline being inside.
- **FR3 — Compositing and blending.** On exact values and in each profile's working arithmetic, with its rounding to the stored precision, these MUST be computed by their formulas:
  - the operators clear, copy, destination, source over, destination over, source in, destination in, source out, destination out, source atop, destination atop, xor, lighter, plus-lighter and plus-darker;
  - the separable modes normal, multiply, screen, overlay, darken, lighten, color-dodge, color-burn, hard-light, soft-light, difference and exclusion, and the non-separable modes hue, saturation, color and luminosity with their `Lum`, `Sat`, `ClipColor`, `SetLum` and `SetSat`, each with its cases at 0 and 1;
  - blending and compositing together over a backdrop with alpha, premultiplication and its undoing, coverage as a factor of the source, isolated and non-isolated groups, group opacity, the root element's group, and `mix-blend-mode`, `background-blend-mode` and `isolation`;
  - which pixels an operator changes: the whole clip for the operators that change what the source does not cover.

  Theorems MUST state that alpha stays between 0 and 1 and premultiplied colors within it, and that a group with normal mode and opacity 1 can be flattened (§8.1); a theorem SHOULD state that source-over is associative on exact values.
- **FR4 — Filters and shadows.** By their formulas, and in each profile's arithmetic and approximation:
  - *The filter region and the graph*: `filterUnits`, `primitiveUnits`, each primitive's subregion and its default, `in`, `in2` and `result`, the inputs `SourceGraphic`, `SourceAlpha`, `BackgroundImage`, `BackgroundAlpha`, `FillPaint` and `StrokePaint`, an unknown reference, an empty graph, `color-interpolation-filters`, the filter's scale on a transformed element, and tainted inputs.
  - *The primitives* with every attribute: `feBlend`; `feColorMatrix` (`matrix`, `saturate`, `hueRotate`, `luminanceToAlpha`); `feComponentTransfer` (`identity`, `table`, `discrete`, `linear`, `gamma`); `feComposite` (the operators and `arithmetic`); `feConvolveMatrix` (`order`, `kernelMatrix`, `divisor`, `bias`, `targetX`, `targetY`, `edgeMode`, `kernelUnitLength`, `preserveAlpha`); `feDiffuseLighting` and `feSpecularLighting` with `feDistantLight`, `fePointLight` and `feSpotLight` and the standard's normals at edges and corners; `feDisplacementMap`; `feDropShadow`; `feFlood`; `feGaussianBlur` with its two deviations and `edgeMode`; `feImage`; `feMerge`; `feMorphology`; `feOffset`; `feTile`; `feTurbulence`, whose reference code is part of the standard. Values that a standard calls an error, or that disable a primitive, MUST do what it says.
  - *The filter functions* `blur()`, `brightness()`, `contrast()`, `drop-shadow()`, `grayscale()`, `hue-rotate()`, `invert()`, `opacity()`, `saturate()`, `sepia()` and `url()`, as lists, interpolated (§14), in `filter`, `backdrop-filter` with its backdrop root, the image `filter()` and the canvas.
  - *Shadows*: the canvas's (deviation half of `shadowBlur`, drawn before the shape with the same operator, not drawn with `copy`), `box-shadow` with spread and `inset`, and `text-shadow`.
  - A Gaussian blur MUST be exact as closing bounds of its formula. Where the standard allows an approximation (three box blurs from a deviation of 2.0 on), the profile MUST pin its engine's: kernels, window sizes, downscaling, the largest deviation, the order of passes, rounding.
- **FR5 — Color.** Exactly on rationals where the formulas allow, as closing bounds where they have roots, powers, logarithms or angles, and in each profile's working arithmetic:
  - *Spaces and conversions*: sRGB and linear sRGB, display-p3 and its linear form, a98-rgb, prophoto-rgb, rec2020, xyz-d50, xyz-d65, lab, lch, oklab, oklch, hsl, hwb, rec2100-pq, rec2100-hlg, rec2100-linear, ICtCp, Jzazbz, JzCzhz; the matrices and transfer functions, extended to negative values where the standard extends them; the Bradford adaptation between D50 and D65; H.273's primaries, transfer functions and matrix coefficients in full and narrow range.
  - *Values*: the named colors, the system colors as the profile gives them, `none` and powerless components, clamping, `calc()` in relative colors, percentages.
  - *Operations*: comparison; interpolation in every space with analogous components, missing components, premultiplied alpha and the hue methods `shorter`, `longer`, `increasing` and `decreasing`; `color-mix()` with any number of colors and its normalization of percentages; relative colors; `contrast-color()`; `light-dark()`; `device-cmyk()` with its naive conversion; `hdr-color()` and headroom; the differences ΔE2000, ΔE~OK~, ΔE~OK~2, ΔE~OKr~2 and ΔE~ITP~.
  - *Gamut mapping*: clipping and the three algorithms of CSS Color 4 (§14.2: binary search with local MINDE, EdgeSeeker, ray trace), the profile saying which one its browser uses, and where.
  - The conversion to the output device's color space, and tone mapping of what is brighter than it shows, MUST be the profile's. Theorems MUST state that each pair of conversions undoes the other, on exact values or within the bounds.
- **FR6 — Resampling.** Drawing an image scaled or transformed MUST be exact for the profile's filter: nearest, bilinear, bicubic (each kernel by its two parameters), Lanczos and other windowed kernels, and mipmaps with how each level is made. The profile MUST pin which filter `imageSmoothingEnabled` and `imageSmoothingQuality` select, `resizeQuality` of `createImageBitmap`, and `image-rendering`'s `auto`, `smooth`, `high-quality`, `crisp-edges` and `pixelated` (nearest to the closest integer multiple, then smooth); the sampling position, what is read outside the image or outside the source rectangle, whether colors are premultiplied and linear while they are filtered, and the snapping of positions. `drawImage`'s clipping of the source rectangle, its negative sizes and its zero sizes, `object-fit`, `object-position`, `preserveAspectRatio`, orientation (spec 066 FR7) and perspective MUST place each sample as their standards say.
- **FR7 — Conformance.** The formulas MUST reproduce every worked example and every sample table of the standards, and the values of the standards' sample code. `cargo xtask differential <browser> --raster` MUST compare generated drawings with each browser's software rendering under its profile. These WPT directories run through spec 023 FR18 and spec 022 FR22, and their results count for the requirements named:

  | Directory | For |
  |---|---|
  | `html/canvas/element/` and `html/canvas/offscreen/`: `path-objects`, `line-styles`, `transformations`, `drawing-rectangles-to-the-canvas` | FR1, FR9 |
  | the same: `fill-and-stroke-styles`, `compositing`, `shadows`, `filters`, `layers`, `drawing-images-to-the-canvas`, `pixel-manipulation`, `color-type`, `wide-gamut-canvas`, `manual` | FR3, FR4, FR6, FR8, FR11 |
  | `svg/path`, `svg/shapes`, `svg/geometry`, `svg/coordinate-systems`, `svg/painting`, `svg/pservers`, `svg/render`, `svg/struct` | FR1, FR2, FR8, FR9 |
  | `css/compositing` | FR3 |
  | `css/filter-effects` | FR4 |
  | `css/css-color`, `css/css-color-hdr` | FR5, FR14 |
  | `css/css-images` (with `gradient`, `image-orientation`, `image-set`) | FR6, FR8 |
  | `css/css-masking`, `css/css-shapes` | FR10 |
  | `css/css-backgrounds`, `css/css-borders`, `css/css-transforms` | FR1, FR4 |

  The profiles that skcms publishes with their expected values (`profiles/color.org`, `misc`, `mobile`) MUST be read and transformed as skcms does, and its `fuzz` profiles refused or read as it does (FR14).
- **FR8 — Paints.** What a shape is filled or stroked with MUST have its color at each point as the standards define it:
  - *Gradients*: linear, radial (two circles, with the cone they make, focal points inside, on and outside, and equal radii) and conic; HTML's canvas (offsets in the order added, a gradient without stops, equal end points, equal circles, a singular transform), CSS (angles, sides and corners, shapes and sizes, degenerate sizes, positions, repeating gradients, repeating ones of length zero), SVG (`gradientUnits`, `gradientTransform`, `spreadMethod`, `fx`, `fy`, `fr`, templates through `href`, clamped and ordered offsets, one stop, `stop-color` and `stop-opacity`), and `COLR` version 1 (`pad`, `repeat` and `reflect` over offsets in any range, three-point linear gradients, negative radii, sweeps, lines whose stops all have one offset).
  - *Color stops*: fix-up of positions, color hints with their exponent, the interpolation space and hue method, premultiplication, `color-interpolation`.
  - *Patterns and images*: `createPattern` with its four repetitions and `setTransform`; SVG's `pattern` with its units, `viewBox` and templates; CSS's tiled images with `background-repeat`'s rounding and spacing; `cross-fade()`, `image()`, `stripes()`, `element()`; `context-fill` and `context-stroke`; `fill-opacity`, `stroke-opacity` and `globalAlpha`.
  - Where an engine computes a paint approximately (tables of colors, single-precision stops, dithering, a conic by polynomial), the profile MUST give its engine's values.
- **FR9 — Strokes.** The outline of a stroke MUST be exact by its definition, points being decided by their distance from the path and their place along it: HTML's "trace a path" (zero-length lines pruned, subpaths of one point dropped, dashes, caps, joins, miter limit, closed subpaths, zero-length dashes with caps) and SVG's stroke shape (dash positions, cap and join shapes, zero-length subpaths, `pathLength`, percentages), which differ and are kept apart; widths of zero, dash lists of odd length, all zero or negative, and offsets of either sign included. Per profile, the outline MUST be the engine's: its approximation of offset curves, joins, caps and cusps, its rules for thin lines (Skia draws a stroke thinner than a pixel as a line without width whose alpha is reduced), its dashing, and its fast paths for lines, rectangles and circles. `isPointInStroke` MUST answer from the profile's outline.
- **FR10 — Clips and masks.** The region that `clip()`, `clip-path` (basic shapes, reference boxes, `clipPath` elements with `clipPathUnits`, the union of their children and their own `clip-path`, `clip-rule`), `clip` and `overflow` with rounded corners leave MUST be exact, and combined as the profile's engine combines anti-aliased clips. Masks MUST give each point the mask value of their standard: alpha or luminance (`mask-mode`, `mask-type`, with the coefficients and the color space of `color-interpolation`), mask layers positioned like backgrounds and combined by `add`, `subtract`, `intersect` and `exclude`, `mask` elements with their units, `mask-border`, and an image that is missing or empty.
- **FR11 — Bitmaps and the order of drawing.** Bitmaps MUST have the formats, alpha storage and color spaces that the canvas (`unorm8` and `float16`; `srgb`, `srgb-linear`, `display-p3`, `display-p3-linear`; with and without alpha), `ImageData` (`rgba-unorm8`, `rgba-float16`), `ImageBitmap` and the engine's own surfaces use. Drawing MUST follow HTML's drawing model (§4.12.5.1.22) and SVG's and CSS's order of operations (filter, then clip, then mask, then opacity, then blending). Reading pixels back MUST undo premultiplication and convert color as the profile does, and writing them with `putImageData` MUST ignore state as HTML says.
- **FR12 — Profiles.** `Raster.Profile` MUST hold everything that the requirements above leave to the engine. Each of `chromium`, `firefox` and `webkit` MUST state for its pinned browser (spec 003 FR7):

  | What | For example |
  |---|---|
  | the rasterizer, its revision and its build options | Skia at the revision in Chromium's `DEPS`, with the switches of `SkUserConfig.h` |
  | the processor features it dispatches on | the raster pipeline with or without fused multiply-add gives different last bits |
  | when it draws in software or on the GPU, and what the GPU is | a canvas read back often; a headless browser without a GPU |
  | anti-aliasing: algorithm, precision, snapping, limits | analytic coverage in 16.16 fixed point, heights at quarters of a pixel |
  | curves, conics, arcs and strokes: how they are approximated | tolerances, the number of parts |
  | the arithmetic of each composite and blend, and the rule that picks it | 8-bit tables, 16-bit fixed point, binary32 |
  | paints: tables, dithering, precision | |
  | filters: kernels, limits, scale | the largest deviation of a shadow |
  | resampling: filter for each hint and scale, mipmaps | |
  | the color module, output color space, gamut and tone mapping | skcms, qcms, Little CMS |
  | device pixel ratio, tiles, and what it draws at a tile's edge | |
  | the largest canvas and bitmap | |

  A profile MUST name, for each entry, the file and function of the engine it follows, or say that it was measured, on which version, and how. What is not known MUST be an allowed set with a stated tolerance.
- **FR13 — Total, with limits.** Every definition MUST be total. Arguments that are not finite, matrices without inverse, empty and enormous paths, and coordinates beyond what an engine represents MUST do what the standard says and, per profile, what the engine does. The number of segments, dashes, flattened parts and pixels MUST be named limits (spec 011 FR8), and an engine's own limits (coordinates, sizes, deviations) MUST be in its profile.
- **FR14 — ICC profiles.** Profiles of ICC.1 versions 2 and 4 MUST be read whole and their transforms computed: the header with all its fields, the tag table, the classes input, display, output, device link, color space, abstract and named color; matrices with curves (`curv`, `para` with its five functions), `mft1`, `mft2`, `mAB `, `mBA ` and `mpet`; the connection spaces XYZ and Lab in both versions' encodings; the four rendering intents with the order in which their tags are used (§8.10); media-relative and absolute colorimetry; chromatic adaptation and `chad`; `cicp`. A profile that is truncated, that has a tag out of bounds, overlapping, missing or of the wrong type, or that is of version 5, MUST be refused or read as the profile's color module does. Interpolation in tables, approximation of curves by formulas, black point compensation and rounding MUST be the color module's of each profile. `@color-profile` and images' embedded profiles (spec 066 FR7) use these.
- **FR15 — Readings.** *(review)* Where a standard's text is plainly wrong, contradicts itself or another standard, or says nothing, the reading this project takes MUST be on the project's pages (spec 004 FR26) with the sentence it reads, what each engine does, and the test that shows it: `docs/open-points.md` for what a text leaves open, `docs/disagreements.md` for what an engine does otherwise, `docs/spec-issues/` and `DIFFERENCES.md` for a correction. An example: SVG 2 §13.5.7 puts in a dash the points within `stroke-width` of the path, where half of it is meant.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO path_building_cases`; `TODO path_data_cases`; `TODO arcs_cases`; `TODO path_length_cases`; for Skia `Raster.Skia.Test.whole_shapes`, `Raster.Skia.Test.arcs_and_conics`, `Raster.Skia.Test.matrices`, `Raster.Skia.Test.directions_and_cuts`; for a canvas in Chromium `Raster.Blink.Test.arcs`, `Raster.Blink.Test.arcs_that_are_points`, `Raster.Blink.Test.ellipses`, `Raster.Blink.Test.arcs_between_lines`, `Raster.Blink.Test.rectangles`, `Raster.Blink.Test.round_rectangles`, `Raster.Blink.Test.matrices`, `Raster.Blink.CanvasTest.matrices_in_mid_path` and `xtask differential raster/chromium` | unit, differential |
| FR2 | `theorem Raster.coverage_between_0_and_1`, `theorem Raster.exact_coverage_is_area`, `theorem Raster.IsArea.eq_coverage`, `theorem Raster.coverage_adds`; for paths with curves `theorem Raster.curved_coverage_between_0_and_1`, `theorem Raster.curved_coverage_is_area`, `theorem Raster.coverage_bounds_close`, `theorem Raster.curved_coverage_adds`; wrong ones: `theorem Raster.RegionTest.middleOnly_is_wrong`, `theorem Raster.RegionTest.byCorners_is_wrong`, `theorem Raster.RegionTest.wholePixels_is_wrong`, `theorem Raster.RegionTest.chordsOnly_is_wrong`, `theorem Raster.RegionTest.uncut_is_wrong`, `theorem Raster.RegionTest.fromNothingToAll_is_wrong`, `theorem Raster.RegionTest.wholeOnes_is_wrong`; `Raster.CoverageTest.coverage_cases`, `Raster.CoverageTest.fill_rule_cases`, `Raster.CoverageTest.curve_cases`; for Skia `Raster.Skia.Test.small_shapes`, `Raster.Skia.Test.rectangles`, `Raster.Skia.Test.curves`, `Raster.Skia.Test.clipped_shapes`, `Raster.Skia.Test.wide_shapes`, `Raster.Skia.Test.wide_clips`, `Raster.Skia.Test.aliased_shapes`, `Raster.Skia.Test.rejected_shapes`, `Raster.Skia.Test.turned_shapes`, `Raster.Skia.Test.large_bitmaps_are_tiled`, `Raster.Skia.Test.inverses`, `Raster.Skia.Test.equal_edges_in_skias_order`, `Raster.Skia.Test.masks_of_glyphs`, `Raster.Skia.Test.lines_on_large_bitmaps`, `Raster.Skia.Test.pieces_on_the_second_tile`; for Chromium `Raster.Blink.CanvasTest.crisp_strokes`, `Raster.Blink.CanvasTest.convex_before_the_matrix`, `Raster.Blink.CanvasTest.flat_paths_are_left_out` and `xtask differential raster/chromium`; `TODO points_in_paths` | proof, unit, differential |
| FR3 | `TODO theorem Raster.source_over_associative`; `TODO theorem Raster.composite_in_range`; `TODO theorem Raster.group_flattens`; `TODO blend_modes_examples`; `TODO composites_match_profile`; for what a canvas of Chromium clears `Raster.Blink.CanvasTest.clearing` | proof, unit, differential |
| FR4 | `TODO filter_examples`; `TODO turbulence_reference_code`; `TODO theorem Raster.blur_bounds_close`; `TODO filters_match_profile`; `TODO suite wpt/css/filter-effects` | unit, proof, differential, conformance |
| FR5 | `theorem Raster.Real.Interval.Has.mul`, `theorem Raster.Real.Interval.Has.div`, `theorem Raster.Real.Interval.less_says`, `theorem Raster.Real.Interval.same_says`, `theorem Raster.Real.expSmall_has`, `theorem Raster.Real.oddSum_has`, `theorem Raster.Real.waveSum_has`, `theorem Raster.Real.exp_has`, `theorem Raster.Real.sqrt_says`, `theorem Raster.Real.Interval.sqrt_has` (bounds keep the number); `Raster.Real.Test.known_values`, `Raster.Real.Test.exact_values`, `Raster.Real.Test.nearest_numbers_agree`, `Raster.Real.Test.digits_agree`, `Raster.Real.Test.exponentials_keep_the_number`, `Raster.Real.Test.few_digits_are_enough`, `Raster.Real.Test.quotients_have_both_signs`, `Raster.Real.Test.turns_are_counted`, `Raster.Real.Test.intervals_have_their_values`, `Raster.Real.Test.boxes_have_their_angles`, `Raster.Real.Test.comparisons_say_when_they_know`, `Raster.Real.Test.rounding_goes_outwards`, `Raster.Real.Test.formats_have_their_bits`; `theorem Raster.Real.ln_has`, `theorem Raster.Real.sinCos_has`, `theorem Raster.Real.arctan_has`, `theorem Raster.Real.pi_has` (the argument that the series gets is the one that belongs to the number, which only tests say today); light and samples: `suite raster/examples` (all matrices of ITU-T H.273), `Raster.SignalsTest.black_and_white_have_no_color`, `Raster.SignalsTest.planes_have_depths_of_their_own`, `Raster.SignalsTest.colors_come_back`, `Raster.SignalsTest.whole_numbers_come_back`, `Raster.SignalsTest.signals_end_at_one`, `Raster.SignalsTest.light_outside_has_its_number`, `theorem Raster.Signals.reversible_comes_back`; `TODO color_conversion_examples`; `TODO theorem Raster.conversions_undo`; `TODO gamut_mapping_examples`; `TODO suite wpt/css/css-color` | unit, proof, conformance |
| FR6 | `TODO resampling_kernels_cases`; `TODO resampling_matches_profile` | unit, differential |
| FR7 | `suite raster/skcms-profiles` (every profile that skcms publishes, with all that its tool prints of it); `numbers_are_printed_as_c_prints_them`, `another_digit_is_noticed`; `xtask differential raster/chromium` (so far black fills and strokes of paths, arcs, lines and rectangles, `clearRect`, matrices, and filled and stroked shapes of SVG with both kinds of `shape-rendering`); `scenes_are_read_as_they_are_written`, `seeds_give_the_same_shapes`, `scenes_get_smaller` | differential, unit |
| FR8 | `TODO gradient_cases`; `TODO pattern_cases`; `TODO paints_match_profile` | unit, differential |
| FR9 | `TODO stroke_outlines_cases`; `TODO dash_positions_cases`; `theorem Raster.stroke_of_a_line`; for Chromium `Raster.Blink.CanvasTest.joins`, `Raster.Blink.CanvasTest.caps`, `Raster.Blink.CanvasTest.curves`, `Raster.Blink.CanvasTest.arcs`, `Raster.Blink.CanvasTest.points`, `Raster.Blink.CanvasTest.thin_lines`, `Raster.Blink.CanvasTest.dashes`, `Raster.Blink.CanvasTest.rectangles`, `Raster.Blink.CanvasTest.pens_that_stay`, `Raster.Blink.CanvasTest.crisp_strokes`, `Raster.Blink.CanvasTest.thin_crisp_strokes`, `Raster.Blink.CanvasTest.strokes_at_the_limits`, `Raster.Skia.Test.outlines_have_a_limit`, `Raster.Skia.Test.strokes_that_fill`, `Raster.Skia.Test.hairlines`, `Raster.Skia.Test.lines_that_are_cut`, `Raster.Skia.Test.parts_of_a_path`, `Raster.Skia.Test.long_hairlines`, `Raster.Skia.Test.turns_of_strokes`, `Raster.Skia.Test.pieces_on_the_second_tile`, `Raster.Skia.Test.edges_of_strokes`, `Raster.Skia.Test.steps_of_large_strokes`, `Raster.Skia.Test.last_points_change`, `Raster.Skia.Test.lines_on_large_bitmaps`, `Raster.Skia.Test.lines_with_too_many_dashes` and `xtask differential raster/chromium` | unit, proof, differential |
| FR10 | `TODO clip_and_mask_cases`; `TODO suite wpt/css/css-masking` | unit, conformance |
| FR11 | `theorem Raster.PixelFormat.unpack_pack`, `theorem Raster.Plane.numbers_of_build`, `theorem Raster.Orientation.shownAt_place`, `theorem Raster.Orientation.place_shownAt`; `Raster.BitmapTest.image_data_is_read`, `Raster.BitmapTest.packed_formats_are_read`, `Raster.BitmapTest.formats_are_valid`, `Raster.BitmapTest.planes_of_video_frames`, `Raster.BitmapTest.channels_have_their_order`, `Raster.BitmapTest.samples_of_a_picture`, `Raster.BitmapTest.factors_across_and_down`, `Raster.BitmapTest.pictures_are_turned_and_flipped`, `Raster.BitmapTest.the_lowest_byte_is_first`; a wrong one: `theorem Raster.BitmapTest.by_columns_is_wrong`; `TODO drawing_model_order`; `TODO pixels_read_back_match_profile` | proof, unit, differential |
| FR12 | `TODO every_profile_entry_names_its_source`; for Chromium `theorem Raster.widen_eq`, `theorem Raster.narrow_eq`; wrong ones: `theorem Raster.ConversionTest.widenAll_is_wrong`, `theorem Raster.ConversionTest.narrowCut_is_wrong`; `Raster.Skia.Test.conversions`, `Raster.Libm.Test.known_values`, `Raster.Libm.Test.not_always_the_nearest`, `Raster.Libm.Test.variants`, `Raster.Libm.Test.powers_known`, `Raster.Libm.Test.arccosines_known`, `Raster.Libm.Test.arccosines_that_differ`, `Raster.Libm.Test.numbers`, `Raster.EnginesTest.powers_are_those_of_linux`, `Raster.Elementary.Test.known_values`, `Raster.Blink.Test.convexity_is_remembered`, `Raster.Blink.Test.slow_paths_are_counted`, `Raster.Blink.CanvasTest.joins`, `Raster.Blink.CanvasTest.caps`, `Raster.Blink.CanvasTest.curves`, `Raster.Blink.CanvasTest.arcs`, `Raster.Blink.CanvasTest.points`, `Raster.Blink.CanvasTest.thin_lines`, `Raster.Blink.CanvasTest.dashes`, `Raster.Blink.CanvasTest.rectangles`, `Raster.Blink.CanvasTest.clearing`, `Raster.Blink.CanvasTest.matrices_in_mid_path`, `Raster.Blink.CanvasTest.crisp_strokes`, `Raster.Blink.CanvasTest.thin_crisp_strokes`, `Raster.Blink.CanvasTest.strokes_at_the_limits`, `Raster.Blink.CanvasTest.convex_before_the_matrix`, `Raster.Blink.CanvasTest.flat_paths_are_left_out`, `Raster.Blink.CanvasTest.lines_after_paths`, `Raster.Blink.CanvasTest.dashed_lines_that_are_slow`, `Raster.Blink.CanvasTest.shapes_that_are_slow`, `Raster.Blink.CanvasTest.pixels_that_are_read`, `Raster.Skia.Test.directions_and_cuts`, `Raster.Skia.Test.strokes_that_fill`, `Raster.Skia.Test.masks_of_glyphs`, `Raster.Skia.Test.hairlines`, `Raster.Skia.Test.lines_that_are_cut`, `Raster.Skia.Test.parts_of_a_path`, `Raster.Skia.Test.long_hairlines`, `Raster.Skia.Test.turns_of_strokes`, `Raster.Skia.Test.first_directions`, `Raster.Skia.Test.pieces_on_the_second_tile`, `Raster.Skia.Test.edges_of_strokes`, `Raster.Skia.Test.steps_of_large_strokes`, `Raster.Skia.Test.lines_with_too_many_dashes` | proof, unit |
| FR13 | `TODO not_finite_and_degenerate_cases`; `TODO enormous_paths_stop_at_a_limit`; for Chromium `Raster.Blink.Test.calls_that_do_nothing`, `Raster.Blink.Test.matrices_without_inverse`, `Raster.Blink.Test.far_last_moves`, `Raster.Skia.Test.roundings`, `Raster.Skia.Test.wide_clips`, `Raster.Skia.Test.answers_for_every_path`, `Raster.Skia.Test.outlines_have_a_limit`, `Raster.Skia.Test.lines_with_too_many_dashes`, `Raster.Skia.Test.numbers_that_are_not_finite`, `Raster.Blink.CanvasTest.points`, `Raster.Blink.CanvasTest.rectangles`, `Raster.Blink.CanvasTest.matrices_that_lose_their_inverse`, `Raster.Blink.CanvasTest.pens_that_stay`, `Raster.Blink.CanvasTest.convex_before_the_matrix`, `Raster.Blink.CanvasTest.flat_paths_are_left_out` | unit |
| FR14 | `Raster.IccTest.profiles_are_read_whole`, `Raster.IccTest.problems_are_named`, `Raster.IccTest.spaces_have_their_channels`, `Raster.IccTest.curves_have_their_values`, `Raster.IccTest.curves_are_inverted`, `Raster.IccTest.older_tables_have_four_steps`, `Raster.IccTest.newer_tables_have_up_to_five_steps`, `Raster.IccTest.elements_come_in_any_order`, `Raster.IccTest.connection_spaces_are_one`, `Raster.IccTest.intents_choose_their_tags`, `Raster.IccTest.colors_go_from_device_to_device`, `Raster.IccTest.black_is_scaled_between_versions`, `Raster.IccTest.other_tags_are_read`, `Raster.IccTest.contents_are_looked_at`, `Raster.IccTest.wrong_elements_are_read_all_the_same`, `Raster.IccTest.curves_go_from_segment_to_segment`; `suite raster/examples` (what sentences of both versions ask for, each on either side of where the answer changes), `a_profile_is_written_by_what_is_said_of_it`, `data_are_words`, `colors_are_said_in_parts`; `xtask gen --check` (the tags, types and required tags of both versions); `suite raster/skcms-profiles`; the modules of the browsers: `Raster.EnginesTest.profiles_give_the_colors_of_each_browser`, `Raster.EnginesTest.profiles_for_gray_have_one_curve`, `Raster.EnginesTest.broken_profiles_are_refused_as_by_each_browser`, `Raster.EnginesTest.tables_are_near_a_formula`, `Raster.EnginesTest.gains_are_read`, `Raster.EnginesTest.bright_lights_are_made_darker`; `TODO malformed_profiles_match_profile` | unit, review, conformance, differential |
| FR15 | `review: every reading names its sentence, the engines' behavior and its test` | review |

## Decision log

### DEC-1 — Pixels in the stack

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 023 had pixels as choices until a late rasterizer; rasterization is now part of the stack, so that frames, canvas read-back and screenshots can be checked. Coordinator's decision, Dec 28 2026.

### DEC-2 — The standards' formulas exact, each engine's latitude as its profile

Where a standard gives a formula, the formula is the semantics. Where it leaves room (anti-aliasing, resampling, precision), each profile pins its engine's choice, written from the engine's documentation and source where its license allows (spec 003 FR14), and a closed engine is compared within a tolerance. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive, by the standards' tables of contents

vjeux, Dec 28 2026: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." The table of standards names every section with a computation and the requirement that has it, so what is missing can be seen. Strokes, clips and masks, bitmaps, profiles, limits, ICC profiles and readings became requirements of their own (FR9 to FR15); the numbers of FR1 to FR8 did not change.

### DEC-4 — What is no fraction has bounds, in one place for all sub-projects

Colors have logarithms and roots, strokes and arcs have angles, PDF's functions have all of them, and WGSL's results are allowed to be so far from the exact one. All of these ask where a real number is, and none for the nearest number that some library would give. So `Raster.Real` has them once, as two fractions with a power of two below the line: its series cost the same at every step, and its theorems say of each step that the number stays between the bounds. Lean's library has no real numbers, so the theorems about a series speak of its sums, all of which are between the bounds from some number of terms on. `Raster.Elementary` stays for programs that go on with the nearest binary64 number. A library of its own would be used by the same sub-projects, all of which import `Raster` already (spec 003 FR2). The coordinator's decision, Dec 30 2026, when three lanes had written the same.

### DEC-5 — What is left out of the texts about SVG, masks, filters and colors

**The rule** (spec 006 DEC-16). A section counts when one of the three pinned browsers does what it says with its default settings, also when only one of them does, or when a text that counts asks for it. What none of them does is left out, and so is what another text of ours defines once more. `subprojects/raster/spec-data/scope.txt` has this section by section, each line with its reason. Any line can go again: all of these texts are among the inputs.

**How it was asked.** On Dec 30 2026 pages of ours (`tests/profiles/svg/`) asked Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 for each element, attribute, property, interface and member of SVG 1.1, and for what comes out in the end where a name alone says little: what is drawn, how wide a text is, what an object answers. The answers of each are beside the pages. "No engine" below says that all three refused it. In doubt a section counts.

**What stays of SVG 1.1**, which no newer text has: SVG fonts and `tref`, which WebKit draws; `SVGPoint`, `SVGRect` and `SVGMatrix`, which all three have as interfaces of their own; views in a fragment (`#svgView(…)`) and `zoomAndPan`; `xlink:show="new"`, which opens another window; `currentView` and `glyph-orientation-vertical` in WebKit, `nearestViewportElement` and `color-rendering` in Chromium, and a few keywords and events that one engine still has. That is 721 of its 9,395 sentences.

**What no engine has:**

| Technology | What it is | Looked for, and found | Texts | Sentences |
|---|---|---|---|---|
| Path segments as objects | JavaScript that reads and changes a path command by command | `pathSegList`, `SVGPathSeg` and its twenty kinds, `createSVGPathSegLinetoAbs()`: no engine | SVG 1.1 | 608 |
| Features by name | A file that says which parts of SVG it needs, by some sixty long names | `requiredFeatures`: every engine draws an element whose feature nobody has | SVG 1.1 | 253 |
| Color profiles, and colors as objects | Colors that the profile of a printer or a screen defines; the value of `fill` as an object | `color-profile`, `icc-color()`, `SVGColor`, `SVGPaint`: no engine | SVG 1.1 | 237 |
| Another glyph for a letter | A certain glyph of a font in the place of the usual one | `altGlyph`, `glyphRef`: no engine draws its text | SVG 1.1 | 159 |
| The document type | The grammar of a file, for programs that check files | no engine reads it | SVG 1.1 | 106 |
| The copies that `use` makes, as objects | | `instanceRoot`, `SVGElementInstance`: no engine. What they are drawn like is SVG 2's | SVG 1.1 | 35 |
| A picture as the mouse pointer | An element with a picture and the point that clicks. `cursor: url(…)` of CSS is in | `cursor` as an element: no engine reads it | SVG 1.1 | 35 |
| Interfaces for the elements of a font | | `SVGFontElement` and ten more: no engine, WebKit too has only `SVGElement` | SVG 1.1 | 34 |
| An element for animated colors | `animate` does the same | `animateColor`: changes nothing in any engine | SVG 1.1 | 30 |
| Millimeters of the screen, and the language of all scripts | | `pixelUnitToMillimeterX`, `viewport`, `contentScriptType`, `contentStyleType`: no engine | SVG 1.1 | 29 |
| What is behind an element, for its filter | `backdrop-filter` does that now, and is in | `enable-background`: no engine; `BackgroundImage` isn't the background in any | SVG 1.1 | 28 |
| Events for zooming and for activating | | `onzoom`, `onactivate`, `SVGZoomEvent`: no engine | SVG 1.1 | 27 |
| Two methods | The matrix from one element to another, and an attribute as a value of CSS | `getTransformToElement()`, `getPresentationAttribute()`: no engine | SVG 1.1 | 24 |
| Waiting for all files | A file that isn't drawn before all that it names has come | `externalResourcesRequired`: every engine draws at once | SVG 1.1 | 17 |
| Turned letters in a horizontal line | | `glyph-orientation-horizontal`: no engine | SVG 1.1 | 6 |
| Single names | | `xmllang`, `xmlspace`, `SVGException`, `version`, `svg:transform`, and how Java calls all of this: no engine | SVG 1.1 | 58 |
| Colors of inks | A page that names how much of each ink a printer uses, with the profile of that printer | `device-cmyk()`, `@color-profile`, `color(--own …)`: no engine | CSS Color 5, a part | 98 |
| Colors brighter than white | Colors for screens that can shine brighter than paper. `dynamic-range-limit`, which says how bright a page may be, is in Chromium and counts | `color-hdr()`, `ictcp()`, `jzazbz()`, `jzczhz()`, `color(rec2100-pq …)` and its two companions: no engine | CSS Color HDR 1, the rest | 96 |
| The nearest color that a screen has | Three ways to find it that keep the hue, and how far two colors are from each other. Cutting off each component, which engines do, is in | `color(display-p3 1 0 0)`, `oklch(0.7 0.4 150)` and eleven more on a canvas and as the `fill` of a picture: every engine cuts off | CSS Color 4, a part | 47 |
| A clock that starts early or runs only forward | | `timelinebegin`, `playbackorder`: no engine | SVG Animations 2, a part | 15 |
| Curves through points, and commands that turn the others | | `R` and `B` in a path: every engine ends the path there | SVG Paths, a part | 13 |
| How a border's mask is read | | `mask-border-mode`: no engine. The other `mask-border` properties are in WebKit | CSS Masking 1, a part | 8 |
| Text that breaks its own lines | A width or a shape that lines of a `text` element have to fit in, and what is cut off | `inline-size`, `shape-inside`, `text-overflow`: the picture is the same without them in every engine | SVG 2, a part | 40 |
| Shapes that keep their size or their place | A map whose marks don't grow with it. A stroke that keeps its width (`non-scaling-stroke`) is in | `vector-effect: non-scaling-size`, `fixed-position`: no engine takes them | SVG 2, a part | 14 |
| The animations of the copies that `use` makes, as objects | | `ShadowAnimation`: no engine, and `shadowRoot` of a `use` is null in all three | SVG 2, a part | 5 |
| What an SVG font says beside its outlines | Pictures as glyphs, and numbers for a renderer that isn't there | WebKit draws the `d` of a glyph and none of its children; `panose-1`, `stemv`, `bbox`, `widths`, the baselines and the lines under and over a text change nothing | SVG 1.1 | 50 |

**What another text of ours has**, which is where it is written:

| What | Texts | Sentences |
|---|---|---|
| The other chapters of SVG 1.1, in SVG 2, Filter Effects, SVG Animations, CSS Masking, CSS's modules, HTML and Web IDL | SVG 1.1 | 6,538 |
| Paths once more, in SVG 2. What is new and one engine has, path data as a list, counts | SVG Paths | 139 |
| Which documents run scripts, move, load files and take input, in SVG 2, OpenType and CSS Images 4 | SVG Integration | 71 |
| The last chapter of each module, on what conforms to it. CSS Values 4 has it for all | Filter Effects 1 and 2, CSS Masking 1, Compositing 1, CSS Color 4 and 5, CSS Color HDR 1 | 106 |
| `color-rendering`, and the table of events, in SVG 2 | SVG 1.1 | 5 |
| The media type `image/svg+xml`, in HTML and MIME Sniffing | SVG 2 | 52 |

**What asks for nothing:** introductions, indexes and lists of references (424 sentences of SVG 1.1 and 8 of SVG Paths), and advice for people who write files (26 of SVG 1.1).

That was 9,275 of the 13,140 sentences of these eleven texts on Dec 30, without SVG 2, of whose 4,392 units 111 are left out since Dec 31 (the four lines above that name it).
