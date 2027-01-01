# Whether the opacity of an annotation counts beside its appearance

**Clause**: ISO 32000-2:2020 with its corrections, 12.5.5, beside table 166.

**What the text says.** An annotation with an appearance stream is a transparency group, and 12.5.5 composites it with the entries `BM`, `ca` and `CA` of the annotation. Table 166 says of `ca`, and again of `CA`, that it is not
used when there is an appearance stream, for that one says all about transparency. Of `BM` it says only that it holds when the annotation is painted.

**The problem.** The two sentences about opacity are against each other. Table 166 has the longer one with the reason, twice.

**What the transcription does.** `Pdf.Annotation.marks` uses none of the three beside an appearance stream, in every profile: of the two readings of `ca` and `CA` it is the one of both viewers, and no viewer knows `BM`. Without an
appearance stream `ca` and `CA` count for what is drawn (`Pdf.Annotation.drawnMarks`), as in both viewers.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 show an annotation with `BM` `Multiply`, and one with a `ca` and a `CA` of 0, just like one without them (Jan 1 2027,
`tests/profiles/iso32000-2/opacity-beside-an-appearance.case`). Neither PDFium's nor pdf.js's source reads `BM` of an annotation.

**A report would say.** 12.5.5 could name `BM` alone.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
