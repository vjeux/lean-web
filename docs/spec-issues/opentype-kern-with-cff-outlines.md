# Whether `kern` counts in a font with the outlines of `CFF `

**Clause**: OpenType 1.9.1, [“kern”](https://learn.microsoft.com/en-us/typography/opentype/spec/kern), its second sentence, and [“Recommendations for OpenType fonts”](https://learn.microsoft.com/en-us/typography/opentype/spec/recom), “'kern' table”.

**What the text says.** The page about the table: “Fonts containing CFF outlines are not supported by the 'kern' table and require use of the GPOS table to provide kerning.” The recommendations: “The OpenType specification allows fonts with CFF outlines to express their kerning in a 'kern' table. Many OpenType text layout engines support this.”

**The problem.** The two say the opposite of each other.

**An example.** A font with `CFF `, without `GPOS`, and with a `kern` of format 0 that has -50 for the glyphs of T and o. By the first page “To” has the widths of its two glyphs, and by the other one it is 50 units shorter.

**What the transcription does.** The table counts, whatever the outlines are (`Fonts.Layout.Shaping.usesKernTable`). The sentence of the recommendations says what the specification allows, and a font that has the table says nothing else with it.

**What engines do.** HarfBuzz 15.2.0 uses the table in every font whose `GPOS` has no kerning, and never asks what its outlines are (*read*: `hb-ot-shape.cc`); all three browsers shape with it. FreeType 2.15.0 says of a font with `CFF ` that it has kerning when it has the table (*read*: `cffobjs.c`).

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
