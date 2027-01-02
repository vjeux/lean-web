# Two operators of `CFF2` with the code 0x1b

**Clause**: OpenType 1.9.1, [“CFF2”](https://learn.microsoft.com/en-us/typography/opentype/spec/cff2), “Path operators that draw curves”.

**What the text says.** The table of `vvcurveto` has “0x1b (27)” for its encoding, and so does the table of `hhcurveto` above it. The list of all operators in the page's section “CharString operator summary” has 0x1b for `hhcurveto` and 0x1a for `vvcurveto`.

**The problem.** With one code for both no reader could tell them apart.

**An example.** The bytes `8C 8D 8E 8F 1A` in a CharString: the numbers 1, 2, 3 and 4 and then 0x1a. By the list that is a curve that begins and ends upright. By the table no operator has the code 0x1a, and the CharString is broken.

**What the transcription does.** 0x1a is `vvcurveto`, as in the list (`Fonts.Cff.CharString` takes the codes from there) and in Adobe's Technical Note #5177, which the `CFF ` table goes by.

**What engines do.** FreeType 2.15.0, HarfBuzz 15.2.0 and skrifa 0.49.0 have 26 for `vvcurveto` and 27 for `hhcurveto` (*read*).

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
