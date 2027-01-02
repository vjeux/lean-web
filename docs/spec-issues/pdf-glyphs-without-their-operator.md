# Glyph descriptions without `d0` or `d1`, and with them elsewhere

**Clause**: ISO 32000-2:2020 with its corrections, 9.6.4 and table 111.

**What the text says.** The content stream of a glyph in a Type 3 font begins with `d0` or `d1`, before anything is painted. Both stand nowhere else, the height of the glyph that they say is 0, and their width is that of the font's dictionary.

**The problem.** Nothing says what a glyph looks like whose stream lacks them or has them behind a path, or whose numbers are others, or what these operators do on a page.

**What the transcription does.** By spec 070 DEC-12 every profile shows what both viewers show: such a stream is painted as it stands, `Widths` counts and not the width in the glyph, the height counts for nothing, and on a page both operators do nothing (`Pdf.Machine.glyphBeginning?`,
`Pdf.Machine.glyphOperator`).

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown the examples of 9.6.4 and table 111 in `subprojects/pdf/spec-data/iso32000-2/2020-ec3/examples.txt` on Jan 2 2027.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
