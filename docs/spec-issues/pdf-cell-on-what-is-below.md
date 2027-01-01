# Whether the cell of a pattern meets what is below it

**Clause**: ISO 32000-2:2020 with its corrections, 11.6.7 (sentence 4).

**What the text says.** The cell of a tiling pattern is a group that isn't isolated. So an object in it that multiplies its color meets what is on the page below the pattern.

**The problem.** The text is clear. Firefox's viewer paints every cell on a canvas of its own, where nothing is below. Chromium's does so only for a cell that is no wider and no higher than what it is painted on, and paints a larger one onto
the page itself.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) a cell that is no larger than what it is painted on stands alone on every screen, and a larger one does so in `firefox` only (`Pdf.Layer.standsAlone`).
The size is that in whole pixels. On a device that prints no cell does.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 show the page of `tests/profiles/iso32000-2/cell-on-what-is-below.case` in green, and that of `cell-larger-than-what-it-fills.case` in black and in green (Jan 1 2027). In PDFium it is
`CPDF_RenderTiling::Draw`, and in pdf.js `TilingPattern`.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
