# Two places of the guidance on RSA

**Clause**: draft-irtf-cfrg-rsa-guidance-10, 7 and 7.1, beside RFC 8017, 7.1.2.

## The first octet of OAEP

**What the text says.** Of RSA-OAEP the draft says:

> The depadding operation MUST ignore the value of the very first octet of padding and process the remaining bytes as if that first octet was equal to zero.

**The problem.** RFC 8017, 7.1.2, step 3.g asks for the opposite, of the same operation:

> If there is no octet with hexadecimal value 0x01 to separate PS from M, if lHash does not equal lHash', or if Y is nonzero, output "decryption error" and stop.

Y is that first octet. The sentence before the draft's says that “the depadding operation needs to follow the standard algorithm”. So it can only mean that nobody may see whether it was this octet or another one that was wrong, which the note behind RFC 8017's steps says too.

**What programs do.** Node 26.15.1 (OpenSSL 3.5.10) decrypts a ciphertext with Y = 0 and refuses the one with Y = 1 and all else the same (`rfc8017/7.1.2/33/1` and `/2` in the suite `crypto/examples`). Wycheproof has such a ciphertext in its files for OAEP, “First byte is 1”, and expects an error.

**What the library does.** `Crypto.Rsa.oaepDecode` refuses it, as RFC 8017 says, and gives the same answer for every wrong padding.

## How long IRPRF goes on

**What the text says.** Step 4 of 7.1:

> The HMAC is iterated until the concatenated output is shorter than length

**The problem.** At the beginning the output is shorter, so that nothing would be computed. Step 5 takes as many octets as were asked for from it.

**What programs do.** OpenSSL goes on while it is shorter, and the 48 examples of the draft's appendix B come out so.

**What the library does.** `Crypto.Rsa.irprf` does that, too.

**Known elsewhere.** Not looked for yet. Both are kept for the batch that goes out when the port is complete (spec 002 DEC-5).
