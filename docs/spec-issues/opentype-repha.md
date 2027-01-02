# Whether the Universal Shaping Engine moves a letter of the class `REPHA`

**Clause**: OpenType 1.9.1, [“Creating and supporting OpenType fonts for the Universal Shaping Engine”](https://learn.microsoft.com/en-us/typography/script-development/use), “Property-based reordering”.

**What the text says.** The table of the section: “Pre-base REPHA is reordered by USE after a following full base as if the 'rphf' feature has been applied.” The list under it: “Note that the category REPHA is not currently supported by USE.”

**The problem.** The class has members: the table of classes in the same page gives it every character with the syllabic category `Consonant_Preceding_Repha` or `Consonant_Prefixed`, and Unicode 18.0 has such ones in Tulu-Tigalari, Dives Akuru, Soyombo, Masaram Gondi, Kawi and Sharada. Either they move, or they don't.

**An example.** U+11D46 and U+11D0C, the repha and the letter KA of Masaram Gondi, in a font whose two glyphs for them are 1 and 2. By the table the line is 2, 1, and by the note 1, 2.

**What the transcription does.** The repha goes behind the base (`Fonts.Script.Universal.moveReph`). The clusters of the page begin with “[< R | CS >]” and a base behind it, which would be for nothing with the note.

**What engines do.** HarfBuzz 15.2.0 has both categories in its class `R` and moves it behind the base (*read*: `gen-use-table.py`, `hb-ot-shaper-use.cc`). All three browsers shape with it.

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
