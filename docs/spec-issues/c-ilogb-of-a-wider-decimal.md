# `ilogbdN` is declared with the parameter of another function

**Clause**: ISO/IEC 9899:2024 (C23) H.11.3, paragraph 1, the declarations that are added to those of 7.12.7. It is cited by its number only.

**What the text says.** For each function of 7.12.7 there are four more: for `_FloatN`, `_FloatNx`, `_DecimalN` and `_DecimalNx`, and the last letters of the name say for which. `ilogbdN` is the one for `_DecimalN`, but its parameter has the type `_DecimalNx`. That is the type of `ilogbdNx`, which stands beside it.

**The problem.** For a width that has no such extended type, as 128, the declaration names a type that doesn't exist. For 64 it has another meaning than the function of 7.12.7.8, which is called `ilogbd64` there and has the parameter `_Decimal64`.

**What is read.** `_DecimalN`, as in every other function of the list and as 7.12.7.8 has it for 32, 64 and 128.

**What compilers do.** Not run: GCC and Clang have none of the functions of this annex for decimal types wider than 128.

**What the transcription does.** `Prototype.instances` in `subprojects/c-cpp/lean/IsoC/Headers/Own.lean` gives the parameter the type of the name.

**Known elsewhere.** Not searched yet. We did not report it.
