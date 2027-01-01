# The flag `Print` of an annotation without an appearance

**Clause**: ISO 32000-2:2020 with its corrections, table 167, `Print` (sentence 7).

**What the text says.** An annotation is printed if its flag `Print` is set, and never if it isn't. For one without any appearance the flag is to be ignored, so that it is printed like all the rest of its page.

**The problem.** The text is clear, and both viewers look at the flag in any case. Most of such annotations are links, which print nothing by themselves, but also squares, lines and texts for which a viewer makes an appearance.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) only an annotation with the flag is printed in every profile (`Pdf.Annotation.isShown`).

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 printed the page of `tests/profiles/iso32000-2/printed-without-an-appearance.case` to a PDF (Jan 1 2027): in both the square without the flag and without an appearance is missing. In PDFium it is
`CPDF_AnnotList::DisplayPass`, and in pdf.js `_isPrintable`.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
