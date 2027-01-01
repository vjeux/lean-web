# Plan: 2D rasterization, compositing and color (spec 065)

Lane: raster. Everything is in `subprojects/raster/`; the library is `Raster` and imports nothing but Lean's own.

## Files

| File in `lean/Raster/` | Holds |
|---|---|
| `Geometry.lean` | points, affine transforms, paths of lines and quadratic and cubic Bézier curves |
| `Winding.lean` | sides of a path, the winding number of a point, the two fill rules |
| `Integral.lean` | exact integrals of functions made of straight lines, and what they mean as limits of means |
| `Coverage.lean` | the exact coverage of a pixel by a region with straight edges |
| `Curve.lean` | flattening by exact halving, and the bounds of a pixel's coverage by a path with curves |
| `Area.lean`, `Triangle.lean`, `Halving.lean`, `Region.lean` | the proofs that these numbers are the area |
| `Arc.lean`, `Stroke.lean` | arcs, ellipses and rounded rectangles; strokes with joins, caps, miter limits and dashes |
| `Bitmap.lean`, `Space.lean` | pictures in memory: planes, formats of pixels, alpha, and what a picture says of its colors |
| `Real/` | bounds of real numbers: roots, angles, exponentials and logarithms |
| `Composite.lean`, `Blend.lean`, `Group.lean` | the operators and blend modes on exact values, and isolated groups |
| `Color/` | color spaces, conversions, interpolation, gamut mapping, ICC profiles |
| `Paint/` | solid colors, gradients, patterns |
| `Filter/` | one file for each primitive of Filter Effects |
| `Resample.lean` | drawing an image scaled or transformed |
| `Binary.lean`, `Elementary.lean`, `Libm.lean` | conversions of binary floating point; elementary functions to the nearest number; sines and cosines as the C library of Linux has them |
| `Skia/` | what Skia computes, in its own numbers: matrices, paths and their edges, coverage and fills without it, strokes, blitters, the raster pipeline |
| `Blink/` | what Chromium computes between a script and Skia: numbers, matrices, the path of a canvas |
| `Profile.lean` | what each engine does where the standards leave it open: which of the above it uses |

`crates/raster-tests/` generates drawings, runs them in a browser and on the semantics, and compares.

## The texts and their units

Counted from the texts themselves on Dec 29 2026. "Done" is what has its Lean and its check; for a browser that means as Chromium computes it, bit for bit.

| Text | Units | Done |
|---|---|---|
| HTML §4.12.5.1.4 to 4.12.5.1.22, the canvas | 49 algorithms of 287 steps | 19, as Chromium computes them; none is transcribed yet (step 1) |
| Compositing 1 and 2 | 15 operators and 16 blend modes | `source-over` with black, and `clear`, as Skia computes them |
| Filter Effects 1 and 2 | 17 primitives, 3 light sources, 10 shorthands | 0 |
| CSS Color 4, 5 and HDR | 71 functions of sample code, 148 named colors | 0 |
| ICC.1, versions 4 and 2 | 51 tags, 30 types | 0 |
| the other CSS texts, and 7 chapters of SVG 2, with the three above | 114 algorithms of 752 steps, which notation transcribes | 0 |
| Skia's raster pipeline | 233 stages, 107 of them also in low precision, and 292 for its shading language | 0 |
| skcms | 79 stages | 0 |

## Steps, in the order of what they unlock

1. **The canvas's algorithms**, all 49 at once (FR1, FR3, FR6, FR8, FR9, FR10, FR11): HTML's steps as notation reads them, in `spec-data/html/<version>/phrasebook-canvas.txt`, and beside them the exact functions that they call by name: arcs and ellipses as closing bounds, "trace a path" with its joins, caps and dashes, what is inside of a path. Shown by `path_building_cases`, `arcs_cases`, `stroke_outlines_cases`, `dash_positions_cases`, `points_in_paths` and `theorem Raster.stroke_of_a_line`.
2. **Skia's stages**, 312 at once (FR3, FR5, FR6, FR8, FR12): a reader for the C++ of `SkRasterPipeline_opts.h` and skcms' `Transform_inl.h`, which writes them as Lean, with fused products and without, and in low precision; then the rules by which Skia puts them together. Every paint, blend mode, gradient, image filter and conversion of color goes through them. Shown by `composites_match_profile`, `paints_match_profile` and `resampling_matches_profile`, and by `cargo xtask differential raster/skia`, against Skia itself.
3. **The formulas of the standards** (FR3, FR4, FR5, FR8): a reader for sample code and for formulas in markup: 31 operators and modes, 71 functions of color, 17 primitives with 3 light sources, the shorthands, the gradients of CSS, SVG and `COLR`. Shown by `blend_modes_examples`, `color_conversion_examples`, `filter_examples`, `gradient_cases` and `turbulence_reference_code`, and by `theorem Raster.source_over_associative`, `theorem Raster.composite_in_range` and `theorem Raster.conversions_undo`.
4. **ICC's tables of fields** (FR14), which the lane images writes, for its formats carry profiles (since Jan 1 2027): one reader for tables of tags and types, 81 at once, which spec 066 uses for the chunks, blocks, headers and segments of images; then the transforms between profiles. Both texts are written since Jan 1 2027 (`Raster.Icc`), shown by `Raster.IccTest`, and so are the color modules of the three browsers: skcms with Skia's color spaces and Chromium's way with bright lights (`Raster.Skcms`, `Raster.Skia`, `Raster.Blink`), qcms (`Raster.Qcms`) and Little CMS (`Raster.Lcms`), from their sources. skcms publishes 90 profiles, and all that its tool prints of them is the same here (`suite raster/skcms-profiles`), and PNG files with these profiles are shown as in the three browsers (spec 066 FR13). What is left: a comparison with profiles that nobody wrote, and the callers of other parts: `@color-profile` of CSS Color 5, and `ICCBased` of PDF.
5. **Path data, shapes and measures** (FR1): SVG 2's grammar of path data and CSS's shapes, bounding boxes, lengths, markers, 3D matrices with perspective. Shown by `path_data_cases` and `path_length_cases`.
6. **Clips, masks and groups** (FR3, FR10, FR11): regions, mask layers, isolated groups, the drawing model, as exact regions and as Skia combines antialiased clips. Shown by `clip_and_mask_cases` and `drawing_model_order`.
7. **What Skia approximates** (FR4, FR6): Gaussian blurs by three boxes and by kernels, mipmaps, bicubic and other filters. Shown by `filters_match_profile` and by `theorem Raster.blur_bounds_close`.
8. **Firefox and WebKit** (FR12, for FR2 to FR11). Both draw a software canvas with their own copies of Skia, in Playwright's build of WebKit too, so their profiles are parameters of the same definitions where the copies differ. Shown by `cargo xtask differential raster/firefox` and `raster/webkit`.

## What is done

- **Pictures in memory** (the formats of FR11): planes of pixels in every format of a canvas, `ImageData`, video frames and Skia, with what a file says of its colors.
- **Exact coverage** (FR2, and the paths of FR1), with its theorems; the interface that the fonts lane codes against.
- **Skia's coverage of fills** (FR2), with antialiasing and without, for a canvas and for the mask of a glyph; the tiles of a bitmap beyond 8191 pixels.
- **Skia's strokes** (FR9): the outline of a pen with every cap, join and miter limit, of lines, quadratic, cubic and conic curves; dashes; lines of a pixel's width or less, which have no outline; frames of rectangles; pens that also fill, which make glyphs bolder. An outline of more than a million steps stops at a named limit (FR13).
- **What Chromium makes of a canvas's calls** (FR1, FR3, FR12, FR13): the paths, matrices, `save` and `restore`, line styles, `fill`, `stroke`, `fillRect`, `strokeRect` and `clearRect`, in black. And the shapes of SVG images, filled and stroked, also with `shape-rendering: crispEdges`.
- **The comparison** (FR7): `cargo xtask differential raster/chromium` generates drawings from a seed and makes each difference small. What it does not reach, it cannot find: so a bug that a reader finds is put back once, and the shapes are widened until it is found. Where no browser reaches a part of Skia, such as the mask of a glyph or a pen that also fills, it was compared with Skia itself, built by hand from the pinned source with Chromium's compiler and settings. Step 2 makes that a comparison of its own, `raster/skia`, because no page can show what a stage computes.

**Left in what is done:** whether a point is in a path or a stroke; `Path2D`; SVG's path data; clips; `globalAlpha`, `globalCompositeOperation`, `filter` and shadows; a recording of more than 2 MB, which Chromium draws before it is asked; and colors, which come with step 2.

## Decisions

- **Coordinates are rational numbers, in pixels, y down.** The Numbers of a canvas, CSS lengths and font units are all rational, so geometry is exact without a second number type. What is not rational (a square root in a normal, a sine in an arc, a power in a transfer function) is a pair of rational bounds that close as fast as one asks, with the theorem that they do.
- **Area is defined by counting.** Lean's own library has no measure theory. The area of a region in a pixel is what the share of points inside comes to on finer and finer grids, with every point decided exactly by its winding number. So the theorems about coverage say something about the definition of inside and nothing about how the number was computed, and `coverage` can be replaced by a faster function that is proved equal to it.
- **A region with curves is what its flattenings agree on.** A point that is not on a curve is on one side of all chords from some halving on. This needs no algebraic numbers, and it is the definition the theorems use.
- **Engine arithmetic is Lean's own `Float32`.** Since Lean 4.37 it has a logical model, IEEE 754's binary32 on the bits, and compiled code uses the hardware. So Skia's float code can be written as it is, runs fast, and can be proved about, with no override to list (spec 005 FR5).
- **What is taken from Skia says so.** Its files name the function they follow, and `spec-data/skia/` has its license (BSD-3-Clause) for the revision that the pinned Chromium is built from.
- **Skia draws pieces, not coverage.** Its scan converter calls the device for a row, a column, a rectangle or a mask at a time. Two of them can touch one pixel, and each has its own rounding. So `Path.fill` gives the list of pieces, and a device makes pixels of it: one of 32 bits for a canvas, one of 8 for the mask of a glyph.
- **Elementary functions are the nearest number, or the C library's.** Skia asks its C library for a cosine or a cube root, whose last bit differs from one library to the next. `Raster.Elementary` computes with 256 bits and rounds once, which is what they all aim at. In binary64 that is enough. It matters where a cubic curve is cut at the edge of the area: `cbrt` of glibc 2.39 misses the nearest number for about every second argument, by up to 3 units in the last place, but the points of the two parts are rounded to binary32 then, and the height of the cut becomes that of the edge. Of 1,379,440,642 cuts of random curves in an area of 140 by 140 pixels, made by Skia's own code with both, 221 have another number besides that height, one in six million. In binary32 it is not enough: `sinf` of Linux misses the nearest number for one angle in eighty, and the ends of an arc move with it. So `Raster.Libm` computes `sinf`, `cosf`, `powf` and `acosf` as the library does. `acosf`, which Skia calls to stroke a cubic curve, has three variants, by the version of the library and how it was compiled: the comparison finds out which one a machine has, and says so to the semantics.
- **Conversions are proved, not assumed.** Lean's conversions between binary32 and binary64 are calls of C that nothing is known about, so `widen` and `narrow` are defined by Lean's model of floating point, which computes with integers of any size. Compiled code takes the few operations on the bits that `theorem Raster.widen_eq` and `theorem Raster.narrow_eq` prove equal for every number (`docs/compiled-overrides.md`): 4,000 stroked arcs take 0.5 s in the place of 2.5 s.
- **A machine's memory is the last limit.** Every walk along a path or a row of pixels keeps what it has in an accumulator, and needs no stack for its length. Arrays grow in place, because whatever holds one lets go of it before it grows.
- **A profile is data.** `Raster.Profile` picks, for each thing a standard leaves open, one of the definitions here. The exact answers are a profile too, so a test can ask for them.

## Measurements

The proofs about exact coverage are 2,900 lines and build in 12 seconds on 3 processors. The exact coverage of all 400 pixels of a circle of radius 10, as four cubics in 32 parts each, takes 0.5 s in Lean's interpreter.

Skia's scan converter, compiled, fills 12,000 shapes of up to 100 by 100 pixels in 9.4 s on one processor, with reading and writing them as JSON. Chromium has the same pixels.

On a bitmap of 64 by 64 pixels, 16,000 strokes of an arc with a pen 3 pixels wide take 2.0 s, of a cubic curve 2.5 s, and of a line 0.7 s, each the middle one of three runs.

## What others get

- **Fonts** (spec 064 FR8): `Path`, `FillRule`, `coverage`, `Path.coverage` and their theorems; Skia's coverage of an outline, `Raster.Skia.Path.glyph`; paints, transforms and composites for `COLR` after steps 2 and 3; a pen that also fills, `Raster.Skia.Pen.isFilled`, which is how Skia makes a glyph bolder.
- **Images** (spec 066) and **codecs** (spec 068): `Picture` and what it says of its colors, which are there; the reader for tables of fields with step 4; color spaces and ICC transforms with steps 3 and 4.
- **Canvas, SVG and frames** (spec 023), **codecs** (spec 068 FR4) and **shaders** (spec 067): the same definitions, through one profile.

## What this needs

- From the **graphics** lane, later: WPT's `css/compositing`, `css/filter-effects`, `css/css-color` and `html/canvas` run through its bindings (spec 023 FR18); until then the formulas are held to the standards' worked examples and to the comparison.

## In every step

- Bitmaps and the order of drawing (FR11) grow with steps 2, 3 and 6: each brings the formats and the steps of the drawing model it needs.
- What the profile pins (FR12) lands with the definition that has the choice, with the file and function of the engine it follows.
- Arguments that are not finite, degenerate shapes and limits (FR13) are cases of each step's tests, not a step at the end.
- A sentence of a standard that cannot be followed as it is written goes on the project's pages (FR15) in the commit that reads it: `docs/open-points.md` for what a text leaves open, `docs/disagreements.md` for what a browser does otherwise, with its case in `tests/profiles/<text>/`.

## Not yet

- Rasterization on a GPU: it varies with the hardware, so it is an allowed set within a tolerance (spec 023 DEC-2), after the software profiles.
- Closed rasterizers (Core Graphics, Direct2D): compared within a tolerance once a machine to compare on exists.
- Everything about glyph masks after their coverage: gamma, contrast and subpixels are the fonts lane's.
