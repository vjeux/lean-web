# Points of the order two in SM2's rules

**Clause**: GB/T 32918.1, as published in English on July 24 2018, 3.2.3.1, rule e), and 3.2.3.2, rules c) and e).

**What the text says**, in our words, for its own may not be here.

- Over a prime field, a point is doubled by a formula that is given for points whose x-coordinate isn't 0.
- Over a binary field, the inverse of a point has the opposite y-coordinate, and doubling is given for points whose y-coordinate isn't 0.

**The problem.** The formula over a prime field divides by twice the y-coordinate, so it is y that may not be 0; a point with x = 0 can be doubled. Over a binary field the inverse of (x, y) is (x, x + y); since y and -y are the same there, the rule as it stands would make each point its own inverse. And that formula divides by x, so it is x that may not be 0. The conditions of the two sections stand in each other's place. SEC 1, 2.2.1 and 2.2.2, has them right.

**What the library does.** `Crypto.Ec.Domain.neg` and `add` have the rules of SEC 1. NIST's vectors, for curves of both kinds, pass with them (`crypto/cavp` and `crypto/acvp`).

**Known elsewhere.** Not looked for yet. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
