# An update of a file that has both kinds of sections

**Clause**: ISO 32000-2:2020 with its corrections, 7.5.6, beside 7.5.8.4.

**What the text says.** When a file is updated, a new section and a new trailer are put behind it. This trailer has all entries of the one before it except `Prev`, changed or not. A file for older programs can have
a table and beside it a stream with more entries, to which `XRefStm` in the trailer leads; who looks for an object looks in the table, then in this stream, and then in the section before.

**The problem.** If the new trailer repeats `XRefStm`, as 7.5.6 asks, the old stream comes before every section that lies between. What an earlier update has changed of its objects is then the old thing again:

1. a file has the object 5 in its stream, with the value 3;
2. an update writes the object 5 anew, with the value 7, and its table says where it stands;
3. a second update changes another object, and its trailer has `XRefStm` again: 5 is not in its table, and the stream that comes next says that 5 is 3.

**What the transcription does.** `Pdf.Write.update?` leaves `XRefStm` out of the new trailer. The section before still has it, so nothing is hidden. `Pdf.WriteTest.updates_of_hybrid_files` has both: without the entry
the object 5 is 7, and with it 3. Whoever wants a stream of their own in an update can name it.

**What viewers do.** Chromium's viewer leaves the entry out when it writes a file (`CPDF_Creator::WriteDoc_Stage4` of PDFium's branch for Chromium 159), and pdf.js puts only `Size`, `Prev`, `Root`, `Info`, `ID` and
`Encrypt` into the trailer of an update (`getTrailerDict` in Firefox 162.0.2). Both were read, and not run.

**A report would say.** 7.5.6 should name `XRefStm` beside `Prev` among the entries that the new trailer does not take from the one before.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
