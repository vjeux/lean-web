# A key in NIST's `KeyGen_186-3.rsp` that is none

**Case**: `rsa/KeyGen_186-3/462` of `crypto/cavp`, in the file `KeyGen_186-3.rsp` of NIST's `186-3rsatestvectors.zip`, lines 3793 to 3798: `[PrimeMethod = ProvRP]`, `[mod = 3072]`, `[hash = SHA384]`, `e = 5a789f`.

**What the text says.** The modulus of a valid public key is a product of distinct odd primes, and e has no common divisor with λ(n) (RFC 8017, section 3.1); d is an inverse of e modulo λ(n) (3.2; FIPS 186-5, A.1.1).

**What the file has.** Its q, `e732e202969cfaa1…7a949ec838e44569`, is no prime: it is 3 · 5² · 31 · 79 times a number of 1,519 bits. e and q - 1 have the common divisor 7, so e has no inverse modulo the least common multiple of p - 1 and q - 1, and the file's d has e d ≡ 7 there. The key does not work: 2, encrypted with e and decrypted with d, does not come back. n is p q, and p is a prime.

The other 2,669 keys of NIST's four files that give p and q have n = p q and d = 1/e modulo λ(n), and all of them pass.

**What this library does.** `Rsa.ofPrimes` gives no key, since e has no inverse. The case asks for the file's n and d, so it stands as a failure in the suite's expectations.

**How it was checked.** With PARI/GP 2.19.1 (`isprime`, `factor`) and with a program of a few lines over integers, on Dec 28 2026. It has not been reported to NIST.
