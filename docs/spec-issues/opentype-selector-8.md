# What selector 8 of `GETINFO` asks for

**Clause**: OpenType 1.9.1, [“TrueType Instruction Set”](https://learn.microsoft.com/en-us/typography/opentype/spec/tt_instructions), `GETINFO`, and [“TrueType and ClearType”](https://learn.microsoft.com/en-us/typography/opentype/spec/cleartype).

**What the text says.** In the prose of `GETINFO`: “Selector bit 8 indicates that symmetrical smoothing ClearType is enabled”, and of what it gives: “Bit 15 is set to 1 if ClearType symmetrical smoothing is being used”. “TrueType and ClearType” has a section “Symmetrically Smoothed ClearType (Selector bit 8, Return bit 15)”. The table of the same instruction has in the row of selector 8 and bit 15 “ClearType Horizontal LCD stripe orientation”.

**The problem.** Whether glyphs are smoothed up and down and whether the stripes of a screen lie are two questions. A screen can have either without the other.

**An example.** `tests/profiles/opentype/stripes-above-each-other.case`: a program asks with selector 8 on a screen whose stripes lie, without smoothing up and down. By the three places it gets 0, and by the table 0x8000.

**What the transcription does.** The three places count: bit 15 says whether glyphs are smoothed up and down (`Fonts.TrueType.Instruction.run`).

**What engines do.** FreeType 2.15.0 in version 40 and skrifa 0.49.0 set bit 15 when the stripes lie (*seen*).

**Known elsewhere.** The specification's list of errata has not been searched yet. We have reported nothing.
