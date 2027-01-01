# What an entry of a cross-reference stream is that does not say its type

**Clause**: ISO 32000-2:2020 with its corrections, 7.5.8.2, table 17, and 7.5.8.3, table 18.

**What the text says.** Each entry of a cross-reference stream has three fields, and `W` says how many bytes each has. The first one is the type: 0 for a free object, 1 for one that stands in the file by itself, 2 for
one in an object stream.

**The problem.** By table 17 the first number of `W` can be 0. Then no entry has a type, and each is of type 1. Table 18 gives 0 as the default value of this field, in the row for free objects. Both can't be: with the
second one every object of such a file is free, so it has none at all, and nobody could write such a stream for a reason.

**What the transcription does.** `Pdf.rowsAt` takes the type 1, as table 17 says. `Pdf.FileTest.entries_without_a_type` has such a file.

**What viewers do.** Both take 1, by their sources: `CPDF_Parser::ProcessCrossRefStreamEntry` of PDFium's branch for Chromium 159, whose comment names table 17, and `readXRefStream` of pdf.js in Firefox 162.0.2.

**A report would say.** The default value in the first row of table 18 should go: for an entry of type 0 the field has to be there.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
