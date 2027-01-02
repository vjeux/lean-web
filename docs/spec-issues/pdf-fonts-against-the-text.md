# Simple fonts and font programs as both viewers read them

**Clause**: ISO 32000-2:2020 with its corrections, 9.2.2, 9.2.4, 9.5, 9.6.4, 9.6.5.1 to 9.6.5.4, 9.8.1, 9.9.1, and tables 109, 110, 112, 120, 124 and 125.

**What the text says.** What a font's dictionary, its encoding, its widths and its program have to be, and by which of them a code finds its glyph. In particular:

- A Type 1 font without an `Encoding` has the encoding of its program, and what `Differences` doesn't name is that of the program as well, unless the font isn't in the file and isn't symbolic.
- The names of a Type 3 font come from its `Encoding` alone.
- `Widths` has an element for each code from `FirstChar` to `LastChar`, and all others have `MissingWidth`, or 0 in a Type 3 font.
- How large the glyphs of a CFF program are is said by its matrix, and 1000 units are an em without one.
- A font program stands under the key for its format, for the fonts that table 124 names beside it, with all of its tables, and only one program is there.

**The problem.** Both viewers depart from this in the same way, also for files that keep to the text, and show files that the text refuses.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) and by spec 070 DEC-12 every screen does what both do. `Pdf.LooseFont` and `Pdf.Program.onScreen` have each viewer's way, `Pdf.byViewers` takes the one that both agree on, and where they
differ `standard` has the text's answer, or refuses the file. On a device that prints the text alone counts. What both do:

- A font program in a Type 1 font that isn't flagged as symbolic has `StandardEncoding`, whatever encoding it has itself (9.6.5.1, 9.6.5.2, tables 109 and 112). That is so in files that keep to the text.
- A code of a Type 3 font that `Differences` doesn't name has the name that `StandardEncoding` has for it, or the encoding that is named (9.6.4, 9.6.5.3).
- Of two sequences in `Differences` that overlap the last one counts (9.6.5.1).
- `LastChar` doesn't count: `Widths` goes on as long as it is, in a Type 3 font as well. Codes that it has no number for have `MissingWidth` or 0 (tables 109 and 110).
- A TrueType font with the flags for both kinds of fonts isn't symbolic if it has `Differences` (9.8.2).
- Names such as `uni03B1` and `u03B1` are the characters that they spell.
- A font whose `Subtype` nobody knows, and one without `BaseFont`, is shown with its program (9.5, 9.2.2).
- A font program is what its first bytes say, under whatever key and `Subtype` it stands, and of several programs the first one counts, in the order of table 120 (9.8.1, 9.9.1, tables 120, 124 and 125). One without `hhea` or `hmtx` is no program for them, and the
  text of a composite font with such a one isn't there.
- An em of a CFF program has as many units as its matrix says, also where the text's own reading would give another size (9.2.4).

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, on Jan 2 2027, with the examples of these sections in `subprojects/pdf/spec-data/iso32000-2/2020-ec3/examples.txt`, each with what both show, and with other pages around them.

**A report would say.** Nothing is wrong in the text. A file whose Type 1 program has an encoding of its own looks other than it should in both viewers, unless the font is flagged as symbolic.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
