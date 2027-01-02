# Whether `LT` and the others beside it compare numbers with a sign

**Clause**: OpenType 1.9.1, [“TrueType Instruction Set”](https://learn.microsoft.com/en-us/typography/opentype/spec/tt_instructions), “Logical functions”.

**What the text says.** “The logical functions compare 32-bit values (uint32) and return a Boolean value to the top of the stack.” The tables of `LT`, `LTEQ`, `GT`, `GTEQ`, `EQ` and `NEQ` have “stack element (uint32)” for both numbers as well. The section about the stack on the same page says: “All values on the stack are signed.”

**The problem.** The order of two numbers of 32 bits is another one with a sign than without it, where one of them is below 0. The examples of `EQ` and `NEQ` compare 20 and -12, for which both give the same.

**An example.** `PUSHW[001] -1 0 LT`: whether -1 is less than 0. With signs it is, so 1 is pushed. Without them -1 is 4,294,967,295, and 0 is pushed.

**What the transcription does.** The numbers have their signs (`Fonts.TrueType.Instruction.run`). Programs of fonts compare distances, which can be below 0.

**What engines do.** FreeType 2.15.0 and skrifa 0.49.0 compare them with their signs (*read*: `Ins_LT` and `op_lt`).

**Known elsewhere.** Not in the specification's list of errata. Not searched elsewhere yet.
