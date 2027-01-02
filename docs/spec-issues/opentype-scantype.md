# What 0, 1 and 2 mean for `SCANTYPE`

**Clause**: OpenType 1.9.1, [“TrueType Instruction Set”](https://learn.microsoft.com/en-us/typography/opentype/spec/tt_instructions), `SCANTYPE`.

**What the text says.** First in prose: “If the value of the argument is 0, the fast scan converter will be used. If the value of the integer is 1 or 2, simple dropout control will be used.” Then, with the words “More specifically,” a list: “if n=0 rules 1, 2, and 3 are invoked (simple dropout control scan conversion including stubs)”, “if n=1 rules 1, 2, and 4 are invoked (simple dropout control scan conversion excluding stubs)” and “if n=2 rules 1 and 2 only are invoked (fast scan conversion; dropout control turned off)”.

**The problem.** For 0 and for 2 the prose has the opposite of the list: 0 is the fast scan converter in the one and dropout control in the other, and 2 the other way round. Both agree for 1, 4 and 5.

**An example.** A stem that goes through between the centers of two columns of pixels, in a glyph whose program has `SCANCTRL` with 0x1FF and `SCANTYPE` with 0. By the list one of the two columns is on. By the prose the stem is not there.

**What the transcription does.** The list counts, which says more, names the rules and has all eight numbers: `Fonts.TrueType.Scan.dropout?`. 0 is also what the number is before any `SCANTYPE`, and a font that only says with `SCANCTRL` that it wants dropout control gets some by the list and none by the prose.

**What engines do.** FreeType 2.15.0 goes by the list (*read*: `TT_Load_Glyph` in `src/truetype/ttgload.c`). skrifa draws no pixels.

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
