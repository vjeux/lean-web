# A digit too many in an example of key wrap

**Clause**: RFC 3394, 4.5, "Wrap 192 bits of Key Data with a 256-bit KEK", step 17.

**What the text says.** The register A after the step number was added:

> XorT 39128CE5E4325F3B1 F6E6F4FBE30E71E4 769C8B80A32CB895 C490C33642717146

**The problem.** A has 64 bits, and this has 17 digits. Step 18 begins with 39128CE5E435F3B1, which is also what the line before gives: 39128CE5E435F3A0 with 17 added modulo 2, and what the unwrapping has at the same place. So the 2 behind E43 is too many.

**What the library does.** `Crypto.KeyWrap` gives every other number of the example, with 39128CE5E435F3B1 here (`Crypto.Test.Examples.KeyWrap.wrap_4_5`).

**Known elsewhere.** None of the seven errata of the RFC is about it (the list of Dec 28 2026). It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
