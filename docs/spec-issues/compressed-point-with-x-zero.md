# A compressed point with x = 0 and the bit 1

**Clause**: SP 800-186, February 2023, D.2.2, beside SEC 1 version 2.0, 2.3.4, and RFC 5480, 2.2.

**What the texts say.** On a curve over a binary field one point has the x-coordinate 0, and the bit for its y is 0 when it is written. For a reader SP 800-186 says:

> If x = 0, perform the following steps: 2.1.1 If t = 1, output INVALID.

SEC 1, 2.3.4, step 2.4.2, doesn't look at the bit there:

> If q = 2^m and x_P = 0, output y_P = b^{2^{m−1}} in F_{2^m}.

**The problem.** The two texts give other answers for the same string of bytes: `03` and zeros. Certificates and keys go by SEC 1 (RFC 5480, 2.2).

**What programs do.** Node 26.15.1 (OpenSSL 3.5.10) reads the point, `ECDH.convertKey("03" + "00".repeat(21), "sect163k1", "hex", "hex")` on Dec 31 2026, and refuses the hybrid form `07` with the same x.

**What the library does.** `Crypto.Ec.Domain.decode` reads it as SEC 1 says and as Node does, and refuses that hybrid form, whose bit it compares.

**Known elsewhere.** Not looked for yet. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
