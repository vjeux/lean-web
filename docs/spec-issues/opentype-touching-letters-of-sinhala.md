# The order of `U+200D` and the virama between touching letters of Sinhala

**Clause**: OpenType 1.9.1, [“Developing OpenType Fonts for Sinhala Script”](https://learn.microsoft.com/en-us/typography/script-development/sinhala), “Terms”, “Analyzing the characters” and “Feature tag: 'akhn'”.

**What the text says.** The term “Ligature” has as its example “the touching-letter sequence of *alpapraana kayanna* and *vayanna* (U+0D9A, U+0DCA, U+200D, U+0DC0)”. The clusters are “{C + H + ZWJ }” for “semivowel and ligature clusters” and “{C + ZWJ + H}” for “clusters of touching letters”, and the section about `akhn` says: “Touching consonants that are used in Pali and Sanskrit are encoded with the sequence ZWJ Halant (U+200D U+0DCA) between the two components that are to be joined.”

**The problem.** The example has the virama first, which is the sequence of a ligature, and calls its letters touching.

**An example.** The same four characters: by the table of clusters and by `akhn` a ligature, and by the term two letters that touch.

**What the transcription does.** U+0DCA before U+200D makes a ligature, and U+200D before U+0DCA touching letters (`Fonts.Script.Sinhala.kinds`). Both are one cluster, in which `akhn` is on for all glyphs, so that the font has the last word.

**What engines do.** HarfBuzz 15.2.0 shapes Sinhala with its model of the Universal engine, in which `U+200D` stands on either side of a virama without ending a cluster (*read*). No engine gives the two a name.

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
