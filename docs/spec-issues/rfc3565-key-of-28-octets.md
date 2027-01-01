# A key of 32 octets that is printed with 28

**Clause**: RFC 3565, section 2.3.1.2, "Example 2".

**What the text says.** The example derives a key for the key wrap of AES-256 by the rules of RFC 2631, 2.1.2, and begins with

> The key wrap algorithm is AES-256 key wrap, so we need 256 bits (32 bytes) of keying material.

It prints the two digests, of 20 octets each, and behind "Consequently," the key:

```
K = 88 90 58 5C 4E 28 1A 5C 11 67 CA A5 30 BE D5 9B
    32 30 D8 93 CB A8 F9 22 BD 1B 56 A0
```

**The problem.** These are 28 octets. The key is the first 32 of the two digests behind each other, and so goes on with `71 C9 6F 90`, which the second digest has where the key stops. The first example, 2.3.1.1, announces "the output is the 32 bytes" and prints the 20 that SHA-1 gives.

**What the library does.** `Crypto.Cms.keyMaterial` gives all 32 octets. `suite crypto/printed` (`rfc3565/2.3.1.2`) asks for both strings that are hashed and for the key as the digests give it, and its reader compares the 28 octets that are printed with the beginning of it.

**What programs do.** The length of the key is part of what is hashed (`suppPubInfo`), 256 bits here, and AES-256 takes no key of 28 octets. OpenSSL 3.5.9 opens what this library writes with this wrap, and the other way round.

**Known elsewhere.** The RFC Editor's list of errata, in the version that is pinned, has one for this text, 8088, about its module. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
