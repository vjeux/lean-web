# A character of a composite font without a glyph

**Clause**: ISO 32000-2:2020 with its corrections, 9.7.6.2 and 9.7.6.3, beside 9.7.5.4 and 9.2.2.

**What the text says.** Where a code leads to a character that the font has no glyph for, the CMap is asked for a character of its own for that, and if that one has no glyph either, or there is none, glyph 0 is shown.

**The problem.** Both viewers show nothing for such a character, and never ask the CMap for the other one. They only move on by its width.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) no screen shows anything for it (`Pdf.Font.glyphsOf`). On a device that prints it is as the text says. A code that the CMap has no character for is another thing, and there the viewers
differ.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown the example `iso32000-2/9.2.2/28/3` and 14 others of 9.7 and table 115, on Jan 2 2027.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
