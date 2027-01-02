# Slips in UAX #44

**Clause**: UAX #44, version 18.0.0; the places are in the table, by the heading and the number of the sentence or the table under it.

These places say of the data of the same version what it doesn't have; the last two are examples of an older version. The words of the text are not here (spec 003 FR14).

| Place | What it has | What the data gives |
|---|---|---|
| §4.2.9.1/prose-3 | The default of Line_Break is ID for all code points from U+1F000 to U+1FAFF that are not assigned, which the header of `LineBreak.txt` has too | `DerivedLineBreak.txt` has no such line for the block from U+1F800 to U+1F8FF, so 85 code points there have XX: U+1F80C to U+1F80F, U+1F848 to U+1F84F, U+1F85A to U+1F85F, U+1F888 to U+1F88F, U+1F8AE, U+1F8AF, U+1F8BC to U+1F8BF, U+1F8C2 to U+1F8CF and U+1F8D9 to U+1F8FF. Both files were so in 17.0.0 |
| §4.2.3/data-2 | The last ideograph of the block from U+4E00 is U+9FEF | `UnicodeData.txt` has U+9FFF, and did so in 17.0.0 |
| §5.7.6/data-2 and §5.7.6/prose-3 | U+0640 is used with eight scripts | `ScriptExtensions.txt` has a ninth one, Old Uyghur, and had it in 17.0.0 |
| §5.8/prose-3 | The names of properties and of their values have only letters, digits and underscores | The long name of a block is `Arabic_Presentation_Forms-A`, and the short names of ages have a dot, as `18.0` |
| §5.14/prose-7 | All noncharacters of the first plane have the age 1.1 | U+FDD0 to U+FDEF, which are 32 of its 34, have 3.1. The two at its end have 1.1 |

**What the transcription does.** The values are those of the files. Where the two about line breaks differ, it takes `DerivedLineBreak.txt`, which the annex calls the full listing in the sentence after that one. ICU 78 has the same: its `u_getIntPropertyValue` gives XX for U+1F80C, U+1F848 and U+1F8D9, and ID for U+1F7DC and U+1FAFF. `Unicode.DefaultsTest.defaults_of_line_break` and `values_of_ranges`, `Unicode.PropertyNamesTest.names_are_identifiers` and `sets_of_scripts`, and `Unicode.DerivedPropertiesTest.ages_of_special_code_points` have the characters.

**What engines do.** A program of JavaScript can ask only for the scripts of a character, with `\p{scx=…}`, and a browser for where it breaks lines: what one does at U+1F80C isn't measured.

**Known elsewhere.** Not searched yet.
