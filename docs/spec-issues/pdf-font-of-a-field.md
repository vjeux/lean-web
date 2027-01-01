# The font of a field that nobody has

**Clause**: ISO 32000-2:2020 with its corrections, 12.7.4.3 (sentences 18 and 19), and `DA` in tables 224 and 228.

**What the text says.** The string `DA` of a field has at least the operator `Tf` with a font and a size. The font is the name of a resource in the entry `Font` of the form's `DR`.

**The problem.** Many files name `/Helv` or `/Helvetica` and have no such resource, or no `DR` at all, and some have no `DA`. By the text there is no font for such a field, and nothing says what to show.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every profile does what both viewers do. Helvetica stands in for a font that isn't there (`Pdf.withFont`), a string without `Tf` has it in a size that fits, and a field without `DA`
is set in black (`Pdf.Field.textAppearance`). The same holds for a text that stands on a page by itself and for the text over what a redaction took out.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 show a text in Helvetica for a font that isn't in `DR`, for a form without `DR`, for a `DR` without fonts, for a font that is null, and for a field with no `DA` or with one that has no `Tf`, and both take what a user types
into such fields (Jan 1 2027, `tests/profiles/iso32000-2/font-of-a-field-that-is-not-there.case`). In PDFium it is `GetFontFromDrFontDictOrGenerateFallback`, and in pdf.js `fallbackFontDict`.

**A report would say.** The clause could name the font that stands in for one that isn't there.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
