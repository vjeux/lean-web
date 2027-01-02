# Operators that are wrong

**Clause**: ISO 32000-2:2020 with its corrections, 6.2, 7.8.2, 8.2, 9.2.2, 9.4.1 to 9.4.3, and the tables of operators, such as 103, 105 and 107.

**What the text says.** Each operator has operands of a certain number and kind, and stands where the text allows it: those that show text in a text object, those that build a path outside of it, `Tr` not back to a mode without a clip in a text object that has one.
`q` with `Q` and marked content are pairs that are nested. All of these are rules for files.

**The problem.** A file can break them, and nothing says what whoever shows it does then. Both viewers go on. For many such operators they show the same, and for the others each has a way of its own.

**What the transcription does.** By spec 070 DEC-12 every profile shows what both viewers show (`Pdf.Amiss`, `Pdf.Machine.taken`):

- Of too many operands the last ones count. An operator without a resource of its name, one at another place than the text allows, and a word that is no operator are left out or done as they stand.
- Text that is shown outside of a text object is shown, a text object in another one begins anew, and paths, colors and `cm` in a text object do what they do elsewhere.
- `Q`, `EMC`, `ET` and `EX` without their other half do nothing, what is open at the end is closed there, and `q` … `Q` can cross marked content.
- `Tr` back to a mode that doesn't clip, before the text object has shown a glyph, is as if the other mode had never been there.

Where the viewers differ, `standard` refuses the page by the operator. That is so for most operators with too few operands, or with operands of another kind, and for a mode that is taken back behind a glyph (9.3.6).

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, on Jan 1 and 2 2027, with the examples of 9.2 to 9.4 in `subprojects/pdf/spec-data/iso32000-2/2020-ec3/examples.txt` and about 400 other pages, one for each thing that can be wrong. PDFium counts its
operands from the last one, and one that isn't there is 0 or nothing. pdf.js keeps what an operator has too much of for the next one that has too few, and leaves out an operator that still has too few.

**A report would say.** Nothing is wrong in the text. It could say that a processor shows as much of such a page as it can, and how.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
