# The last hexadecimal digit of a string of bits

**Clause**: FIPS 202, August 2015, B.1, Algorithm 10, step 1.

**What the text says.** The input is a string H of 2m hexadecimal digits, and step 1 names them:

> For each integer i such that 0 ≤ i < 2m-1, let H_i be the i^{th} hexadecimal digit in H: H=H_0 H_1 H_2 H_3 … H_{2m-2} H_{2m-1.}

**The problem.** The range ends at 2m - 2, so that H_{2m-1} has no meaning. The same sentence writes it as the last digit of H, and step 2a needs it for i = m - 1: “h_i =16⋅ H_{2i} +H_{2i+1}”.

**What the library does.** Its strings are of bytes, so no digit is left out. `Crypto.Test.Examples.Keccak.digits_and_bits` reads the text's example with all of its digits, and gets the bits that the text prints for it.

**What programs do.** NIST's own vectors, which `crypto/cavp` runs, are written with all digits.

**Known elsewhere.** Not looked for yet. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
