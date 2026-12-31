# The steps of `SROUND` and the example beside them

**Clause**: OpenType 1.9.1, [“TrueType Instruction Set”](https://learn.microsoft.com/en-us/typography/opentype/spec/tt_instructions), `SROUND`.

**What the text says.** A value is rounded in seven steps: add the engine compensation, subtract the phase, add the threshold, truncate to the next lowest periodic value, add the phase back, and “if rounding caused a positive number to become negative, set *n* to the positive round value closest to 0”, with the same for negative numbers.

**The problem.** The example under the table of thresholds says: “SROUND(01:01:1000) maps numbers into the values 0.25, 1.25, 2.25, The numbers from -0.25 to 0.75 are mapped into 0.25.” With this byte the period is 1, the phase 1/4 and the threshold 1/2. By the steps the numbers from -0.25 up to 0.75 have the value 0.25 before the last step, and the last step then takes -0.25 to a value that is not positive: “if rounding caused a negative number of become positive, set *n* to the negative round value closest to 0”. The negative round value that is closest to 0 is -0.75, or -0.25 when values below 0 are rounded like those above it. So the example is right for the numbers from 0 on, and for those below 0 it contradicts the seventh step.

There are two more slips in the same section: the name of the third part of the byte, `threshold = period -1`, takes 1/64 of a pixel for its unit without saying so, where all others are parts of the period, and the seventh step has “of become” for “to become”.

**An example.** `SROUND` with the byte 0x58, then `ROUND` of -8, which is -1/8 of a pixel: 16 (1/4 of a pixel) by the example, and -16 by the seventh step.

**What the transcription does.** The steps count: `Rounding.apply` in `subprojects/fonts/lean/Fonts/Interpreter/State.lean` rounds a value below 0 like the one above 0 at the same distance.

**What engines do.** FreeType and skrifa do the same, for every state of rounding.

**Known elsewhere.** The specification's list of errata has nothing about it. We have reported nothing.
