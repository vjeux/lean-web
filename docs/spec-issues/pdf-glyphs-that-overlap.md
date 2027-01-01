# Glyphs that lie on each other

**Clause**: ISO 32000-2:2020 with its corrections, 9.3.8.

**What the text says.** A text object is a knockout group: where two of its glyphs overlap, the later one takes the place of the other. Only with `TK` *false* are they painted on each other.

**The problem.** The text is clear, and both viewers always paint each glyph by itself. So where two glyphs that let something through overlap, a page is darker than the text has it.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every screen does so, too (`Pdf.Machine.endText`). On a device that prints `TK` counts.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 show both glyphs in the fourth column of `tests/profiles/iso32000-2/glyphs-that-overlap.case`, and the same with fonts that are no Type 3 and with `TK` *true* (Jan 1 2027). PDFium reads
`TK` and never asks for it, and pdf.js says that it is an unknown operator for it.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
