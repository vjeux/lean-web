# The opacity around the text and the glyphs of a Type 3 font

**Clause**: ISO 32000-2:2020 with its corrections, 9.6.4, beside 11.6.4.4.

**What the text says.** The stream of a glyph begins with the graphics state of the text, but for the transformation. So the opacity for strokes and for everything else counts for what the glyph paints, also where it sets a color of its own.

**The problem.** In both viewers a glyph behind `d0` begins opaque. Chromium's keeps the opacity of the text only for what is painted in the text's own color, and that one for strokes as well. Firefox's forgets it for the whole glyph.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every screen has what a glyph paints in a color of its own opaque, and strokes behind the opacity for strokes too (`Pdf.Machine.glyphRun?`, `Pdf.Color.opacity`). For what is painted in
the color of the text the two differ, and there the text counts. On a device that prints it counts alone.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown nine pages with an opacity around the text or in the glyph, and three with a blend mode, which counts as the text has it in Firefox's, on Jan 2 2027.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
