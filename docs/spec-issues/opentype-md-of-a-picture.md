# Which outline `MD[0]` measures

**Clause**: OpenType 1.9.1, [“TrueType Instruction Set”](https://learn.microsoft.com/en-us/typography/opentype/spec/tt_instructions), `MD`.

**What the text says.** The table of the instruction has “0: measure distance in grid-fitted outline” and “1: measure distance in original outline”. The description of the picture under it says: “For MD[0], the distance is determined from the original positions of p1 and p2. For MD[1], the distance is determined for p1 and p2 fitted to the grid.”

**The problem.** The two say the opposite of each other.

**An example.** A point at 100 in the original outline that a program has moved to 128, and one at 0: `MD[0]` is 128 by the table and 100 by the description of the picture.

**What the transcription does.** The table counts. The paragraph after the picture is for it, too: “MD[1] between points 25 and 31 will return a smaller value than MD[0]”, which is “due to the effects of grid-fitting which, at this size, stretches out the counter”. So `MD[0]` has the distance that grid-fitting made larger (`Fonts.TrueType.Instruction.run`).

**What engines do.** FreeType 2.15.0 and skrifa 0.49.0 go by the table (*read*: `Ins_MD` and `op_md`): 0x49 measures the grid-fitted outline. A comment in FreeType calls that “inverted”, by Apple's manual.

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
