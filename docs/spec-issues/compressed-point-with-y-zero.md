# A compressed point with y = 0 and the bit 1, by SEC 1

**Clause**: SEC 1, version 2.0, May 21 2009, 2.3.4, step 2.4.1, beside SP 800-186, D.2.1, step 2.3.

**What the text says.** On a curve over a prime field the bit beside x says which of two square roots y is:

> set y_P = β if β ≡ ỹ_P (mod 2), and set y_P = p − β if β ≢ ỹ_P (mod 2).

**The problem.** Where x³ + a x + b is 0 there is one root, 0. With the bit 1 the step gives y = p, and that is no element of the field: its elements are the numbers from 0 to p − 1 (2.1.1). NIST's text has a step for it:

> 2.3 If y = 0 and t = 1, output INVALID.

None of the curves that the newer texts name has such a point, for their orders are odd. `secp112r2` and `secp128r2` have one.

**What programs do.** Node 26.15.1 (OpenSSL 3.5.10) reads `02` and the x of that point of `secp112r2` and of `secp128r2`, and refuses `03` with the same x (`sec1/2.3.4/21/4` to `/7` in the suite `crypto/examples`).

**What the library does.** `Crypto.Ec.Domain.withX` has no point then, as NIST says and as Node does.

**Known elsewhere.** Not looked for yet. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
