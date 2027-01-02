# Letters of Myanmar among the classes of Javanese

**Clause**: OpenType 1.9.1, [“Developing OpenType Fonts for Javanese Script”](https://learn.microsoft.com/en-us/typography/script-development/javanese), “Analyzing the characters”.

**What the text says.** The table of classes ends with the rows of the page about Myanmar: “X+” is “Below base dependent vowel (102F, 1030, 1058, 1059)”, and then come “VPre”, “Pre base dependent vowel (1031, 1084)”, and “VPst”, “Post base dependent vowel (102B, 102C, 1056, 1057, 1062, 1067, 1068, 1083)”, each for the second time. On the page about Myanmar “X+” has the words “sequence of one or more occurrences of X”.

**The problem.** These are letters of Myanmar, and no text in Javanese has them. “X+” is a part of the notation and no class, and its meaning is lost.

**An example.** U+A98F with U+102F, in one run of text: by the row it is a cluster with a vowel sign below the base.

**What the transcription does.** `VPre` and `VPst` have both rows, as they stand there, and the row of “X+” makes no class (`Fonts.Scripts.Javanese.classes`). A client cuts a text by its scripts before it is shaped, so the Myanmar ones never come.

**What engines do.** HarfBuzz 15.2.0 shapes Javanese with its model of the Universal engine, whose classes come from Unicode's properties (*read*). The page itself sends its reader there, too.

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
