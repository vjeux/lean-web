# The length of a salt that is left out

**Clause**: RFC 8017, A.2.3, `RSASSA-PSS-params`, beside RFC 4055, 3.1.

**What the text says.** The type gives the length of the salt a default, which a field that is absent has:

> saltLength [2] INTEGER DEFAULT 20,

and a sentence below it gives it another one:

> For a given hashAlgorithm, the default value of saltLength is the octet length of the hash value.

**The problem.** The two agree for SHA-1 alone. With SHA-256 a field that is absent means 20 octets by the type and 32 by the sentence, and a signature with a salt of the one length is none for the other. RFC 4055, 3.1, which certificates go by, has the same type, and says only that the hash's length is “the recommended value”.

**What programs do.** OpenSSL 3.5.9 leaves the field out for SHA-256 with a salt of 20 octets (`openssl genpkey -algorithm RSA-PSS` with `rsa_pss_keygen_saltlen:20`), and says of such a key “Minimum Salt Length: 20 (default)”. Seen on Jan 1 2027.

**What the library does.** 20, as the type says: `Crypto.Pkix.PssParameters`.

**Known elsewhere.** The RFC Editor's list has one erratum for A.2.3, 5111, which is about another sentence. Not searched further. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
