# Whether a `Form` element can have a width and a height

**Clause**: ISO 32000-2:2020 with its corrections, table 379, `Width` and `Height` (sentences 35 and 38), beside 14.8.5.4.6 (sentences 2 and 4).

**What the text says.** The attributes `Width` and `Height` are for the structure types Figure, Formula, Table, TH and TD only. By 14.8.5.4.6 a Figure, a Form or a Formula that is placed as a block has to have a `Height` with a number, and one that is
placed in a line a `Width` with a number.

**The problem.** A Form can't have both an attribute that isn't for it and one that it has to have.

**What the transcription does.** `Pdf.Structure.Tree.layout` takes both attributes for a Form, too: that is the only reading by which the rule of 14.8.5.4.6 can be kept, and nothing else is said of a Form that would depend on the list in the
table.

**What viewers do.** Neither PDFium nor pdf.js lays out the elements of the structure.

**A report would say.** Form is missing in the lists of both rows of table 379.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
