# The end of a line in a literal string

**Clause**: ISO 32000-2:2020 with its corrections, 7.3.4.2, beside 9.4.3.

**What the text says.** An end of a line that stands in a literal string without a backslash before it is one LINE FEED, whether it is written as CARRIAGE RETURN, as LINE FEED or as both.

**The problem.** Both viewers keep the bytes that are there. So a string that is broken with CARRIAGE RETURN and LINE FEED shows two codes more, and not one. In an `Indexed` color space whose table is such a string all colors move by a byte.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every profile keeps the bytes (`Pdf.literal`), in the objects of a file as well as in content streams. A backslash before the end of a line takes both away, as the text says.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown the example `iso32000-2/9.4.3/11/1`, the same with CARRIAGE RETURN alone, and a table of colors with both, on Jan 2 2027.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
