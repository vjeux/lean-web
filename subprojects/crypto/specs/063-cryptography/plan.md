# Plan: cryptography

Lane: crypto. Each task below names the requirements it serves and the test that shows it, and is handed over with the vectors of its algorithms, a case on each side of each of its limits (FR15) and its names off the list of what is `unsupported` (FR18).

## Order of work

By the texts, since Dec 29 2026 (spec 006 DEC-9, spec 060 FR12; decided with the coordinator): one piece is complete before the next one begins. A piece is complete when `cargo xtask coverage Cryptography` has every unit of its texts transcribed and closed, or left out by a decision; when what the texts have formally (pseudocode, tables, structures, modules of ASN.1) is generated from them and prints them back; when no paragraph is left that nobody has looked at; and when every case of its suites passes, or is explained where the project keeps its departures (spec 004 FR26). Lean that was written by hand before is held to the text again, and what is generated replaces it.

The units and paragraphs are what `coverage` counts on Dec 30 2026, and the cases are those of the pinned suites that nothing reads yet.

| | Piece | Tasks | Units, and done | Paragraphs | Cases |
|---|---|---|---|---|---|
| 1 | **ASN.1 and DER**: a reader of the texts that are PDFs; X.680 to X.683 and X.690; the 73 modules that the texts of all pieces print, with their errata, as Lean | 11 | 1,502, 3 | 6 | 7,256 |
| 2 | **ML-KEM, ML-DSA and SLH-DSA** from the 95 algorithms of FIPS 203, 204 and 205 | 10, 18 | 257, 73 | 37 | 2,940 |
| 3 | **Curves and RSA**: every curve, X448, Ed448, SM2, and the schemes on them | 6 to 9, 18, 20 | 1,472, 37 | 102 | 31,237, and 5,399 that are skipped |
| 4 | **Ciphers**, each with every mode | 4, 5, 18, 20 | 573, 36 | 52 | 82,852 |
| 5 | **Hashes, codes and derivation of keys** | 1, 2, 18, 20 | 472, 42 | 63 | 26,378 |
| 6 | **Keys, certificates, paths, revocation**, JOSE and COSE | 12 to 16 | 2,731, 2 | 256 | 11,538, x509-limbo's 9,810 and PKITS |
| 7 | **What several specs share**: HPKE, TLS, QUIC, SRTP, Web Push, WebAuthn, encrypted media, and what Web Crypto's drafts ask for | 17 | 817, 0 | 341 | about 670 |
| 8 | **The rest of Node**: DSA, Diffie-Hellman, primality | 20 | those of 3 | | about 4,100 |
| 9 | **Profiles** | 19 | | | with the browsers |

The suites (task 3) grow with each piece.

## Tasks

1. **Bytes, words and hash functions** (FR1, FR5): SHA-1 and the SHA-2 family, the SHA-3 family with SHAKE128 and SHAKE256, for messages of any number of bits, and MD5 and MD4. Shown by examples that the kernel computes, by theorems that every table of constants is what its standard computes, and by `suite crypto/cavp` (the slices `sha`, `sha3` and `shake`, with the 100,000 digests of each Monte Carlo test).
2. **HMAC, HKDF and PBKDF2** (FR1). Shown by the examples of RFC 4231, RFC 5869 and RFC 6070, `suite crypto/cavp` and `suite crypto/wycheproof`.
3. **The suites** (FR6): the readers of NIST's response files, of its newer JSON files and of Wycheproof's, the pins in `external.toml`, and the Lean program that answers. Shown by `suite crypto/cavp`, `suite crypto/wycheproof` and `every_file_of_a_suite_is_read_or_listed`.
4. **AES** (FR2, FR5) and its modes: CBC, CTR, GCM, key wrap. Shown by the examples of the standards, both suites, and `theorem Crypto.Aes.invCipher_cipher` with the same for every mode.
5. **ChaCha20-Poly1305** (FR2, FR5). Shown the same way. And RC4, for PDF: `theorem Crypto.Rc4.apply_apply` and `Crypto.Test.Rc4.rfc6229_vectors`.
6. **Prime fields** (FR5): numbers modulo a prime, inverses, square roots, powers. The primes of the curves and the orders of their groups are proved prime from certificates that the kernel checks (Pocklington's criterion). Shown by `theorem Crypto.Prime.pocklington`, `theorem Crypto.Field.mul_inv`.
7. **P-256, P-384 and P-521** (FR3, FR5, FR14): points and their addition, the encodings of points, ECDH and ECDSA. Shown by `theorem Crypto.Point.add_on_curve` and `theorem Crypto.Point.double_on_curve`, `suite crypto/cavp` and `suite crypto/wycheproof`; then the group's laws, and `theorem Crypto.Ecdsa.verify_sign`.
8. **X25519 and Ed25519** (FR3, FR5), with the rules of verification as an argument. Shown by `theorem Crypto.Edwards.add_on_curve` and `suite crypto/wycheproof`.
9. **RSA** (FR3, FR5, FR14): the primitives, OAEP, PSS and PKCS #1 v1.5, for signatures and for encryption. Shown by `theorem Crypto.Rsa.dp_ep`, `theorem Crypto.Rsa.pkcs1Verify_iff`, `theorem Crypto.Rsa.pssVerify_iff` and the three suites.
10. **ML-KEM and ML-DSA** (FR7, FR5, FR14), and X25519MLKEM768 and MLKEM768-X25519. ML-KEM comes first, with the transform that both use. Shown by `theorem Crypto.MlKem.ntt_eq`, `theorem Crypto.MlKem.decaps_encaps_of_small`, `theorem Crypto.MlDsa.verify_sign`, `suite crypto/acvp` and `suite crypto/wycheproof`.
11. **ASN.1 and DER** (FR8, FR5): the notation, read by its own grammar, and BER, CER and DER for every type. Shown by `Crypto.Test.Asn1.der_refuses_what_is_not_canonical` and `theorem Crypto.Ber.write_read` (what is read is written back, so nothing has two encodings). The 73 modules that the texts print are Lean, with their errata, and `suite crypto/modules` holds each to its text and to the others. To come with the suites: that what is written is read back, on the examples of the texts and with values made at random.
12. **Keys** (FR9): SubjectPublicKeyInfo, PKCS #8, JWK, raw, COSE and PEM for every algorithm so far. Shown by `suite crypto/wycheproof` (the vectors whose keys are in these formats, each read and written back), `suite crypto/printed` (the keys that the texts print) and `suite crypto/held`. Done but for the keys of ML-KEM with a curve, which come with FR7's combinations.
13. **Certificates** (FR10): every field and extension, read and written. Shown by `certificate_extensions_cases` and `suite crypto/x509`.
14. **Path validation** (FR4). Shown by `certificate_paths_cases` and `suite crypto/x509`: x509-limbo's 9,810 cases and NIST's PKITS.
15. **Finding a path, and names** (FR11, FR12). Shown by `suite crypto/x509` (`limbo/bettertls`), `theorem Crypto.Pkix.findPath_complete`, `path_search_cases` and `server_names_cases`.
16. **Revocation and transparency** (FR12): revocation lists, OCSP, timestamps and Merkle trees. Shown by the cases of `suite crypto/x509` that have lists, `revocation_cases`, `status_responses_cases` and `timestamps_cases`.
17. **What several specs share** (FR13): HPKE, the key derivation of TLS, QUIC and SRTP, Web Push, signatures over HTTP messages, UUIDs, WebAuthn's `prf`, and the schemes of encrypted media. Each comes earlier when the lane that needs it asks. Shown by `suite crypto/examples` and the slices of the other suites.
18. **What Web Crypto names and no pinned browser ships** (FR1, FR2, FR3, FR7): cSHAKE, KMAC, TurboSHAKE, KT128 and KT256, Argon2, OCB, X448, Ed448, the other two combinations with ML-KEM, SLH-DSA. Shown by `suite crypto/acvp`, `suite crypto/wycheproof` and the examples of their standards.
19. **Profiles** (FR16): the parameters of each browser, its anchors as data, and the comparison with the browsers themselves. The parameters of an algorithm come with its task; the comparison starts with Web Crypto, whose results a browser gives without a network. Shown by `xtask differential <browser> --crypto`. Together with the lane of spec 069 for connections.
20. **What Node reaches** (FR19), with spec 021's phase 3 and in the order that it needs them: the hashes, ciphers and modes, the prime and binary curves, SM2, DSA, Diffie-Hellman, scrypt, the formats of Annex B, and TLS's suites with PSK and SRP. Shown by `node_reaches_what_annex_b_lists`, the suites' files that FR19's row names, and the comparison with Node of spec 021.
21. **Messages** (FR20): CMS whole, with the algorithms of its neighbours, RC2 and X9.42's derivation among them, and what PDF's envelopes need. Shown by `suite crypto/printed` (`rfc4134`), `suite crypto/x509` (`pkits/smime`), the `cms_…` tests of `suite crypto/held`, and `Crypto.Cms.Inverse`, which proves that what is encrypted comes back.

## Decisions

- **Definitions run as they are.** Words are `UInt32` and `UInt64`, whose addition is the one modulo 2^w of the standards, numbers of any size are `Nat`, and strings of bytes are `ByteArray`. Compiled code is quick with all three (SHA-256 of 100 MB takes a second), and the kernel computes with them too, so every algorithm has examples that are theorems. No `implemented_by`, no `extern`.
- **A definition follows its standard step by step** and says where each step is. Where the standard gives a table that it also defines, the table is used and a theorem says that it is the one defined: the S-box of AES, the constants of SHA-3, the initial values of SHA-512/t.
- **One definition for what differs in numbers only.** SHA-256 and SHA-512 are one definition over the size of a word; the three curves are one over their parameters; modes of operation are over any block cipher with blocks of 128 bits; ML-KEM and ML-DSA are one each over their parameter sets.
- **A faster way is a theorem.** Where a definition is too slow for the suites, a second function is proved equal to it and a `@[csimp]` theorem gives it to compiled code. Nothing is only tested. Points of curves need none of this: with the inverse from `Nat.extendedGcd` of Lean's own library, which comes with its theorem and is quick in compiled code and in the kernel, the addition rule of SEC 1 as it is written multiplies a point of P-256 in 2 ms and one of P-521 in 7 ms (measured on Dec 28 2026), so there are no projective coordinates.
- **Randomness is an argument** (FR14), and each operation that takes some has a function that says whether a result is one of those it can give.
- **Time is an argument** (FR4): validity is checked against the time that the environment gives, which draws it as a choice.
- **How names are compared is an argument** (OQ1). Strings of ASCII are compared here as RFC 5280, 7.1 says; anything else stops with its name until a profile gives more.

## Needed from other lanes

- **check** (later): the binding of Web Crypto (spec 024 FR6), with `crypto.getRandomValues`, and `suite wpt/WebCryptoAPI` (FR6).
- **net** (later): what a connection asks of these functions first, so that task 17 comes in its order, and the scripted server that shows a browser certificates (FR16).
- **coordinator**: the open questions of the spec.

## Not yet

- **Merkle Tree Certificates**, until a version set has them on (DEC-6).
- **Generating primes.** Which pairs are allowed for an RSA key is defined here, and so are the five ways to them of FIPS 186-5, A.1, each with its seed or its random numbers as arguments. How each browser finds its primes is not (FR14).
- **What the spec leaves out** (DEC-3). The suites list these files with the reason.
