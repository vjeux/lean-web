# Numbers below 0 that are “padded with zeroes”

**Clause**: OpenType 1.9.1, [“TrueType Instruction Set”](https://learn.microsoft.com/en-us/typography/opentype/spec/tt_instructions), `GPV`, `GFV` and `GETVARIATION`.

**What the text says.** `GPV` pushes the “x component of projection_vector (2.14 fixed point number padded with zeroes)”, and `GFV` the same of the freedom vector. `GETVARIATION` pushes “2.14 fixed-point numbers padded with zeroes in the upper 16 bits”. An element of the stack has 32 bits.

**The problem.** A number of 2.14 below 0 has another value when its upper 16 bits are zeros: -1 is 0xC000, and with zeros above it 0x0000C000, which is 49152 and not -16384. The examples on the same page have the numbers with their signs: `GFV` pushes “-11596 and 11565” for a vector that points down, and the definition for `GETVARIATION` in an instance font has “-16384, 0” behind `NPUSHW`, which fills the upper bits with the sign, and “provides the equivalent of GETVARIATION returning -1.0 for the first axis”.

**An example.** A font at the lowest place of its only axis, with the program `GETVARIATION PUSHB[000] 0 LT`: 1 by the examples, and 0 by the words about the upper bits.

**What the transcription does.** The examples count: the numbers have their signs (`Instruction.run` in `subprojects/fonts/lean/Fonts/Interpreter/Run.lean`).

**What engines do.** FreeType and skrifa push them with their signs. For taking a vector from the stack all agree that only the lower 16 bits count.

**Known elsewhere.** The specification's list of errata has nothing about it. We have reported nothing.
