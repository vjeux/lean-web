# How far the background of a shading pattern goes

**Clause**: ISO 32000-2:2020 with its corrections, table 77 (`Background`, sentence 13, and `BBox`, sentence 17) and 11.6.7 (sentence 12).

**What the text says.** Before the shading is painted its background fills all of the area that the shading leaves out. The box of a shading clips the shading.

**The problem.** The text is clear, and both viewers cut the background to the box as well. Without a box they have ways of their own:

| Shading | `standard`, as the text says | Chromium | Firefox |
|---|---|---|---|
| By a function | everywhere | everywhere | nowhere |
| Along an axis or between circles | everywhere | nowhere, where Skia has such a gradient, and otherwise everywhere | everywhere |
| Triangles and patches | everywhere | everywhere, and the light of a patch is added to that of the background | in the least rectangle around their points |

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) no profile has a background outside of the box, and for all else each viewer's way is in its profile (`Pdf.Shading.behind?`, `Pdf.Render.patternAt`).
Skia has a gradient for a shading in red, green and blue whose function is one line, a row of lines, or a table of as many samples as its bits can count (`Pdf.Shading.isGradient`).

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown the pages of `background-outside-of-a-box.case`, `background-of-a-gradient.case` and `background-of-a-mesh.case` in `tests/profiles/iso32000-2/` on Jan 1 2027. The
rectangle around the points of a mesh is that in whole numbers in Firefox's viewer. In PDFium it is `CPDF_RenderShading::Draw` and `CFX_SkiaDeviceDriver::DrawShading`, and in pdf.js `RadialAxialShadingPattern` and `MeshShadingPattern`.

**A report would say.** Table 77 could say whether the background is clipped to `BBox`.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
