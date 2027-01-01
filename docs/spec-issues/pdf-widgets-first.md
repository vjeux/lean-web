# In which order the others come behind the widgets

**Clause**: ISO 32000-2:2020 with its corrections, 12.5.1, beside 7.7.3.3, table 31, `Tabs`.

**What the text says.** `Tabs` of a page says in which order a key goes from one annotation to the next. With `W` the widgets come first, in the order of the page's array.

**The problem.** For the annotations behind them the two places say different things. By 12.5.1 they come in rows, and a sentence of its own there leads to where rows are described. By table 31 there are two passes
through the array, so they come in the order of the array.

**What the transcription does.** `Pdf.Annotation.visited` has them in rows. The table names clause 12.5 for the meaning of the entry, and only the clause says what has to be done. `Pdf.EntriesTest.annotations_are_visited_in_order`
has a page on which the two differ.

**What viewers do.** Neither has the order `W`. Chromium's viewer has rows and columns, and takes the array's order for everything else (`CPDFSDK_AnnotIterator::GetTabOrder` of PDFium's branch for Chromium 159); pdf.js in
Firefox 162.0.2 does not read `Tabs`. Both were read, and not run.

**A report would say.** One of the two places should follow the other: table 31 could say that the second pass is in row order.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
