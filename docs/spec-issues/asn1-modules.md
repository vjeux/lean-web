# Slips in the ASN.1 that RFCs, SEC 1, PKCS #3 and EN 319 122-1 print

**Clause**: the places are in the table.

These texts define their types in ASN.1, and the library reads the modules as they are printed (spec 063 FR8). At these places what is printed is no ASN.1, or it names something that is not there.

| Place | What stands there | Why that is a slip | What runs |
|---|---|---|---|
| RFC 1320, 1; RFC 1321, 1; RFC 2315, 14; RFC 3279, 2.2.1; PKCS #3, 9 | `US(840)` | A name in an object identifier begins with a small letter (X.680, 12.3) | `us(840)`, as the modules of the same and of later texts have it |
| RFC 1321, 1 | `iso(1) member-body(2) US(840) rsadsi(113549) digestAlgorithm(2) 5}` | The brace at the beginning is missing | with it, as RFC 1320 has it for MD4 |
| RFC 3161, 2.4.2 and C (erratum 844, held for later) | no comma behind `addInfoNotAvailable (17)` | The names of bits are separated by commas (X.680, 22.1) | with it |
| RFC 3279, 2.3.5 | `ansi-X9.62` | The name is defined as `ansi-X9-62`, and none has a point | that one |
| RFC 4055, 2.1 (erratum 2724, reported) | `{{` before the arcs of the hash functions | An object identifier has one pair of braces | one |
| RFC 5639, 4.1 | `signature- algorithm(3)`, in two lines | A name goes on in the next line, which no name can | `signature-algorithm(3)` |
| RFC 5758, 3.1 | a point behind two assignments | They are in no sentence | without it |
| RFC 5911, 6, 7, 9, 10 | objects of the class `CONTENT-TYPE` without `TYPE`, and the class as another name for `TYPE-IDENTIFIER` | Erratum 2612, verified, gives the class a syntax with `TYPE`; erratum 3130 to RFC 5912, verified, says that each object needs the word then | with `TYPE` |
| RFC 5911, 6; RFC 5912, 7 | the identifier of the module AttributeCertificateVersion1-2009 below S/MIME's arc | It is below PKIX's, as the verified errata 2648, 2649 and 2665 say one after the other | the identifier of erratum 2665 |
| RFC 5911, 11 | `cea-aes192-GCM` and `cea-aes256-GCM` have the identifier of AES with 128 bits | Each has its own, which the module defines above them | `id-aes192-GCM` and `id-aes256-GCM` |
| RFC 5912, 4, 7, 10, 11, 12, 14 | what the verified errata 2839, 3130, 3259, 3692 and 4244 change | They give an example, or say in words what to change in each object of a kind | each object so |
| RFC 5958, A | the sets `PrivateKeyAlgorithms` and `KeyEncryptionAlgorithms` are of the class `ALGORITHM` | They are given where sets of `PUBLIC-KEY` and of `CONTENT-ENCRYPTION` are asked for, and a set is one of the class that governs it (X.681, 8.2; X.682, 10.4) | sets of these classes; both are empty, so no value changes |
| RFC 6960, 4.2.1; RFC 8017, C | a comment goes on in the next line without `--` | A comment ends with its line (X.680, 12.6.3) | the rest of it is a comment too; errata 6167 for the first one, verified, says the same with other words |
| RFC 7292, 4.2 | no comma behind `({PKCS12BagSet})` | Components are separated by commas (X.680, 25.1), and annex D has it | with it |
| RFC 7914, 7 and 7.1 | the type `scrypt-params` | The name of a type begins with a capital letter (X.680, 12.2) | `Scrypt-params` |
| RFC 9881, 6; RFC 9935, 6 | no comma behind the first component of `privateKeyAlgorithm`, and a parenthesis less at the end of `publicKey` | RFC 5958, 2, from which the type is taken, has both | as there |
| SEC 1, C.2 and C.8 | `-- Additional hash functions may be added in the future }` | The brace that ends the set is in the comment | the comment ends before it |
| EN 319 122-1, 5.2.5 and D | `DirectoryString` with a parameter in braces, which a comment leaves to X.683 | The parameter is the one that the type is defined with in X.520, and nothing around it gives that a value (X.683, 9.6): no type comes out | `DirectoryString` without one, as the two lines above it in the same annex have it, so that a line of an address can be as long as somebody wants |

**Other differences.** What a text prints beside its words and what its module has are not always the same. These need no correction, since both can be read: the suite `crypto/modules` has the list with a reason for each (`subprojects/crypto/crates/crypto-vectors/src/modules.rs`). Seven modules break a rule of X.680 to X.683 and are read as they are, since what is meant is clear: X.509's `AlgorithmIdentifier` and `PolicyQualifierInfo` have an open type that can be left out right before `...`, which nothing tells from an addition (X.680, 52.7.3), and a parameter of `FINGERPRINT` that nothing uses (X.683, 8.6); SEC 1 and EN 319 122-1 give `AlgorithmIdentifier` no parameters (X.683, 9.3); EN 319 122-1's second module exports `All`, which is the name of a type that it lacks, where `ALL` stands for everything (X.680, 13.13), and takes an identifier from RFC 6211's module that is called otherwise there, `id-aa-cmsAlgorithmProtect` (X.680, 13.16); RFC 5911 writes a name with its module that it imports only once (X.680, 13.20); and RFC 5280's module of 1988 defines three types with tags of the universal class (X.680, 31.2.5), which the notation of 1988 did not have yet, and RFC 3281's says in a comment only that UTF8String has to be defined so. Two more are slips of another kind: in X.509 the module of annex A calls a component of `SIGNATURE` `agorithmIdentifier`, and 6.2.1 has a brace too much at the end of `SIGNED`.

**Here.** The corrections are in `subprojects/crypto/spec-data/<text>/<version>/corrections.txt`, each with the name of this page. None of them changes which bytes a value has: they make text readable that says without a doubt what is meant. The verified errata to RFC 5911 and 5912 are here because their words are not those of the text.

**Known elsewhere.** The RFC Editor's list of errata of Dec 2026 has the ones that are named above. We have not searched further.
