# A field that has no characters at most

**Clause**: ISO 32000-2:2020 with its corrections, table 232, `MaxLen`.

**What the text says.** `MaxLen` is the greatest number of characters that the text of a field has, a number from 0 on.

**The problem.** By the text nobody can write anything into a field with 0. Both viewers take 0 for a field without a limit.

**What the transcription does.** `Pdf.Field.mostCharacters?` takes 0 for no limit, in every profile, by the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md).

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 took six characters for such a field, and two for one that says 2 (Jan 1 2027, `tests/profiles/iso32000-2/no-characters-at-most.case`). In PDFium it is
`CFFL_TextField::NewPWLWindow`, which sets a limit only for a number above 0, and in pdf.js `maxLen` of a text field, which counts only where it is not 0.

**A report would say.** The entry could begin with 1, or say that 0 is no limit.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
