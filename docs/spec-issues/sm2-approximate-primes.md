# A prime below the bound, by SM2's search for approximate primes

**Clause**: GB/T 32918.1, as published in English on July 24 2018, B.1.11.

**What the text says**, in our words, for its own may not be here.

- A number is an approximate prime when it is a prime not below a bound r_min, times a number whose prime factors are all small.
- The algorithm takes the small factors out one after the other, and ends with "no" when what is left is below the bound. It looks at the bound only behind such a division.

**The problem.** A prime that is itself below the bound has no small factor to take out. So the algorithm never looks at the bound, finds a probable prime at its end, and says that the number is an approximate prime, which by the definition it isn't: 1009 with the bound 1010 and small factors up to 7.

**What the library does.** `Crypto.Number.nearlyPrime` goes by the definition and looks at the bound after each small number, whether it divides or not.

**Known elsewhere.** Not looked for yet. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
