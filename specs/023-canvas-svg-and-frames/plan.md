# Plan: canvas, SVG and frames (spec 023)

The drawings of the web platform: the steps of SVG 2, SVG 1.1, SVG Paths, SMIL and SVG Animations, of Geometry Interfaces, and of HTML's canvas, by the raster-images agent, together with the texts of [spec 065](../../subprojects/raster/specs/065-raster-and-color/plan.md) that say what a color, a filter, a mask and a blending mode do. A text is written whole before it is run (spec 006 DEC-15); then a script asks each of its operations, beside three browsers.

## Files

| File | Holds |
|---|---|
| `spec-data/svg2/`, `svg11/`, `svg-paths/`, `svg-animations/`, `smil-animation/`, `geometry/` and the canvas in `spec-data/html/` | the operations of the texts, with their tables, marks, corrections and readings (`docs/notation.md`) |
| `spec-data/css-color/`, `compositing/`, `filter-effects/`, `filter-effects-2/`, `css-masking/` | the same for the texts of spec 065 |
| `lean/Web/Gen/` | what is generated from them |
| `lean/Run/Operations.lean`, `lean/Run/OperationsCss.lean` | a realm with a document, its elements and their style, for the operations of these texts: what they ask DOM, CSS and Fetch for, and no text here gives, is there as far as the runs need it, and is named so |
| `lean/Run/OperationsText.lean` | the lines of a text in Ahem, which SVG 2 asks a “CSS-based text renderer” for: white space, line ends, letters that are turned around, spacing and baselines. It goes when the texts of CSS lay lines out |
| `lean/Run/OperationsMain.lean` | the program `lean-web-operations`: it runs the cases of a script, and says of each operation whether a case entered it and whether it stopped there |
| `tests/operations/` | the scripts, what the browsers show for them, and the page that asks them |
| `crates/operations-tests/` | the suite `operations`, which holds ours against theirs |
| `lean/Run/DrawingTest.lean`, `StrokesTest.lean`, `ArcsTest.lean`, `TransformsTest.lean`, `VerticesTest.lean` | what is drawn on a canvas and where a path has vertices, beside the bytes that engines gave, with steps that are wrong on purpose; the program answers for each by its name, `held/…` in the suite |
| `lean/Run/TextPlacesTest.lean` | where the letters of 1,152 texts stand by the layout algorithm of SVG 2, beside what the description of its attributes says, in the same way |
| `lean/Run/ViewsTest.lean` | 5,743 places and times in the address of a drawing beside the grammar of Media Fragments URI 1.0, and 1,008 sizes of a picture beside CSS Images 3's algorithm in fractions, in the same way |
| `lean/Web/Html/CanvasTest.lean`, `lean/Web/CompositingTest.lean` | small runs of the same operations, while Lean builds |
| `tests/profiles/svg/`, `tests/profiles/canvas/` | the questions that were asked before anything ran, with the answers of the three |

## How a drawing is made

An element gives a layer: a shape with its paint, a group of layers, a picture. A layer has a color at each point, and a picture has at each pixel the mean of its points, by the exact area where a shape covers a part of it. So nothing in the steps is an engine's: how an engine smooths an edge, and in which precision it calculates, is a profile's (spec 065 FR12), and none is written yet.

- **Colors** are Records with the space, three components, the opacity, and the form in which they were written; blending and compositing take the four numbers with the color not multiplied by the opacity.
- **Shapes** are paths with a rule, each with an own clip where a `clipPath` gives one. Curves are cut in lines that are near enough for the pixel (`ThePointsAlong`).
- **Filters** take pictures of whole pixels and give such.
- **Numbers** are exact, and roots, sines and powers are real numbers of the machine; a Number of JavaScript comes only from an interface.

## The order of work (FR17)

1. What draws: shapes, strokes, markers, paints, clips, masks, filters, blending, colors, geometry, a canvas. Written, read, run.
2. The documents. Animation runs, with its clock, events, methods and the instances of a `use`, and so does text, with its layout, its methods and how it is painted and hit. Links, views, pictures in an `image`, scripts, conditional processing and the interfaces run, too. Of SVG 1.1, what SVG 2 left out is written, to be run.
3. Text, files and media of a canvas, then the suites of WPT (FR18), comparisons on random drawings, and mutations.
4. Frames (FR15), and each profile's arithmetic (spec 065 FR12).
