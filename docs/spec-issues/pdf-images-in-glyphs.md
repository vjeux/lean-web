# Images in a glyph without a color of its own

**Clause**: ISO 32000-2:2020 with its corrections, 8.6.8, beside 9.6.4 and table 111.

**What the text says.** A glyph behind `d1` is only a shape, and has the color of the text. So images in it say nothing, but for image masks, which are shapes as well.

**The problem.** Both viewers show an image there, in its own colors.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every screen shows it, too (`Pdf.Machine.paintImage`). On a device that prints it is left out. A gray image that is all of a glyph is shown by Firefox's viewer alone, for PDFium takes it
for a mask that is painted and has nothing to paint (`Pdf.Machine.shownOfGlyph`), and so is a shading by Chromium's alone. In a pattern without a color of its own the two differ, and the text counts.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown the example `iso32000-2/table_111/16/2` and eight other pages with a glyph behind `d1` on Jan 2 2027: with images in RGB, in CMYK, of a table of colors and in gray, a mask, and a shading.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
