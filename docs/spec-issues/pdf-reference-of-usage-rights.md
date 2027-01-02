# What `Reference` is in a signature that gives usage rights

**Clause**: ISO 32000-2:2020 with its corrections, 12.8.1 (sentence 35), table 255 (`Reference`) and table 263 (`UR3`).

**What the text says.** A signature dictionary can have an entry `Reference`, which says how changes of the document are found. Table 255 gives it the type array, and its elements are signature reference dictionaries. Table 263 asks for an
array again, with at least one element, where it describes the author's signature (`DocMDP`).

**The problem.** For a signature that gives usage rights, sentence 35 of 12.8.1 and the row `UR3` of table 263 make the value of the entry a signature reference dictionary itself. Both can't be: the signature dictionary is the one of table 255
in every case, and the sentence says nothing of an exception.

**What the transcription does.** The value is an array (`Pdf.Signature.references`), as table 255 says, and the row for `DocMDP` beside it. A dictionary in its place gives no right, so a file that has one can be changed less than its author
meant, and never more.

**What viewers do.** Nothing: the worker of pdf.js in Firefox 162.0.2 (`pdf.worker.mjs`) and the program of Chromium 159.0.8154.112 have neither the word `TransformMethod` nor `DocMDP` in them, so neither reads the entry (Jan 2 2027).

**A report would say.** Sentence 35 and the row `UR3` should ask for an array, one element of which is for the method `UR`, as the row `DocMDP` does for its own method.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
