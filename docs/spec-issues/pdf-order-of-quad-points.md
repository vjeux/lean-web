# In which order the four points of a quadrilateral stand

**Clause**: ISO 32000-2:2020 with its corrections, tables 176, 182 and 195, `QuadPoints`, and Figure 84.

**What the text says.** Links, marks on a text and redactions have quadrilaterals. Their four points go around each of them, against the clock, and the first two are the edge below the text.

**The problem.** Programs write the points in two rows, `bottom left, bottom right, top left, top right` or with both upper ones first, and files have other orders still. Read as the text says, such points are a bow tie.
pdf.js says so in a comment of its `getQuadPoints`, with the order that Adobe's own programs write.

**What the transcription does.** `Pdf.Annotation.corners`, by profile:

- `standard` takes the four points as the text has them. Where the figure would cross itself the points stand in two rows, and the row that lies lower on the page is the edge below the text. Both viewers show all of the rectangle
  for such a file, and so this profile does, too, by the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md).
- `firefox` takes the upright rectangle around all four points.
- `chromium` takes the upright rectangle whose corners are the second and the third point. In the order of the text these are both on the right, so that the rectangle has no width.

**What viewers do.** Both were shown the files of four cases on Jan 1 2027 (`tests/profiles/iso32000-2/quad-points-of-the-text.case`, `quad-points-on-a-corner.case`, `quad-points-across.case` and `link-beside-its-quad-points.case`): Chromium
159.0.8154.112 and Firefox 162.0.2 show what the three rules say. A highlight in the order of the text is a line as thin as it can be in Chromium. In PDFium it is `CPDF_Annot::RectFromQuadPointsArray`, and for a link `CPDF_Link::GetRect`, which doesn't look at the
quadrilaterals; in pdf.js it is `getQuadPoints`.

**A report would say.** The order that files have could be the text's, or a reader could be told to take the quadrilateral that has all four points.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
