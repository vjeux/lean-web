# NIST's codes of KMAC for keys that are no whole number of bytes

**Cases**: 438 of `KMAC-128-1.0` and 450 of `KMAC-256-1.0` in `crypto/acvp`, from the files `internalProjection.json` of NIST's ACVP server.

**What the text says.** A key can have any number of bits. KMAC takes `bytepad(encode_string(K), 168)` or the same with 136 before the message (SP 800-185, 4.3). `encode_string` puts the bits of the key behind their number (2.3.2), and `bytepad` fills with zeros *behind* them, first up to a whole byte and then up to the width (2.3.3). In bytes the bits of a string stand lowest first (FIPS 202, B.1), so the last byte of a key of 13 bits has its five bits at the bottom and three zeros above.

**What the file has.** Its strings have the bits of their last byte at the top, and zeros below. For messages, outputs and the strings of cSHAKE it moves them down before it hashes: those cases pass. For the key it does not. The codes are those of a string with the zeros *before* the last bits of the key.

**What this library does.** It follows the text. All cases whose key has whole bytes pass, whatever the lengths of the message and the code, and so do the others in which both readings give the same byte.

**How it was checked.** A few lines of Lean that put the key's last byte in as the file has it give the file's code in all 1,037 cases with such a key that are not meant to be wrong, on Jan 1 2027. It has not been reported to NIST.
