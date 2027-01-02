# What the author of a document lets a user do with it

**Clause**: ISO 32000-2:2020 with its corrections, 12.8.2.2.1, 12.8.6 and table 263.

**What the text says.** A signature with the method `DocMDP` says which changes its author allows: none, filling in and signing, or annotations as well. Where the entry `DocMDP` of the document's permissions leads to it, these changes
are to be prevented, and whoever shows the document has to keep to what `P` says.

**The problem.** The text is clear, and both viewers do otherwise.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) a user can fill in such a form in every profile (`Pdf.Session.clicked`, `Pdf.Session.types`). Whether the signature still holds afterwards is by the
text: it doesn't (`Pdf.Signature.verify`), and `Pdf.File.permitsChange` says what the author allows to whoever wants to keep to it.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 were given the file of `form-that-its-author-has-closed.case` in `tests/profiles/iso32000-2/`, and a click at its check box, on Jan 2 2027, once each: it changes in both, also in the same file
without the permissions. PDFium (its revision in that Chromium) reads `DocMDP` only in `fpdf_signature.cpp`, for other programs, and the worker of pdf.js doesn't have the word.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
