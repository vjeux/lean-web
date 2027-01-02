# Text in a Type 3 font in mode 7

**Clause**: ISO 32000-2:2020 with its corrections, 9.3.6 and table 104, beside 9.2.3.

**What the text says.** In mode 7 text is only for the clip, and in mode 3 it is for nothing. So glyphs of a Type 3 font are shown in neither. They have no outlines for a clip, either.

**The problem.** Both viewers show such glyphs in mode 7, as if it were mode 0.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every screen shows them, too (`Pdf.Machine.glyphRun?`). On a device that prints nothing of them is there. Nothing is clipped by them on either.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown the examples `iso32000-2/9.2.3/7/3` and `iso32000-2/9.3.6/18/2` on Jan 2 2027.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
