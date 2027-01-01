# CCM decrypts a message that has no payload

**Section.** NIST SP 800-38C (May 2004, with the corrections of July 20 2007), 6.2, step 1, beside 5.3.

## What the text says

"The payload may also be empty, in which case the specification degenerates to an authentication mode on the associated data" (5.3, in its second footnote). The ciphertext of an empty payload is the encrypted MAC alone, so its length Clen is Tlen (6.1, step 8).

Decryption begins with "If Clen≤Tlen, then return INVALID" (6.2, step 1).

## The problem

By step 1 nobody can decrypt, and so check, what 6.1 makes of an empty payload. With `<` in place of `≤` the two processes fit together: a purported ciphertext that is shorter than its MAC is none.

## An example

The first group of `DVPT128.rsp` in NIST's own `ccmtestvectors.zip` has `Plen = 0` and `Tlen = 4`, a ciphertext `02209f55` of four bytes, and `Result = Pass`. RFC 5116, 5.3 defines AEAD_AES_128_CCM by this text and lets a plaintext have "between zero and P_MAX octets" (4).

## What implementations do

Node 26.15.1 (OpenSSL 3.5.10) decrypts a CCM message without a payload, in `crypto.createDecipheriv("aes-128-ccm", …)`, when the tag is right. So does this library: `Crypto.Ccm.decrypt` refuses what is shorter than the tag.
