/-!
# What RFC 9935 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc9935

/-- (RFC 9935, 3) -/
def section_3 : String := "    AlgorithmIdentifier{ALGORITHM-TYPE, ALGORITHM-TYPE:AlgorithmSet} ::=
      SEQUENCE {
        algorithm   ALGORITHM-TYPE.&id({AlgorithmSet}),
        parameters  ALGORITHM-TYPE.
                      &Params({AlgorithmSet}{@algorithm}) OPTIONAL
      }"

/-- (RFC 9935, 3) -/
def section_3'1.part1 : String := "     nistAlgorithms OBJECT IDENTIFIER ::= { joint-iso-ccitt(2)
       country(16) us(840) organization(1) gov(101) csor(3)
       nistAlgorithm(4) }"

/-- (RFC 9935, 3) -/
def section_3'1.part2 : String := "     kems OBJECT IDENTIFIER ::= { nistAlgorithms 4 }"

/-- (RFC 9935, 3) -/
def section_3'1.part3 : String := "     id-alg-ml-kem-512 OBJECT IDENTIFIER ::= { kems 1 }"

/-- (RFC 9935, 3) -/
def section_3'1.part4 : String := "     id-alg-ml-kem-768 OBJECT IDENTIFIER ::= { kems 2 }"

/-- (RFC 9935, 3) -/
def section_3'1.part5 : String := "     id-alg-ml-kem-1024 OBJECT IDENTIFIER ::= { kems 3 }"

/-- All of it. -/
def section_3'1 : String := "\n\n".intercalate ([section_3'1.part1, section_3'1.part2, section_3'1.part3, section_3'1.part4, section_3'1.part5])

/-- (RFC 9935, 4) -/
def section_4 : String := "     SubjectPublicKeyInfo {PUBLIC-KEY: IOSet} ::= SEQUENCE {
         algorithm        AlgorithmIdentifier {PUBLIC-KEY, {IOSet}},
         subjectPublicKey BIT STRING
     }"

/-- (RFC 9935, 4) -/
def section_4'1.part1 : String := "     pk-ml-kem-512 PUBLIC-KEY ::= {
       IDENTIFIER id-alg-ml-kem-512
       -- KEY no ASN.1 wrapping; 800 octets --
       PARAMS ARE absent
       CERT-KEY-USAGE { keyEncipherment }
       PRIVATE-KEY ML-KEM-512-PrivateKey -- defined in Section 6
       }"

/-- (RFC 9935, 4) -/
def section_4'1.part2 : String := "     pk-ml-kem-768 PUBLIC-KEY ::= {
       IDENTIFIER id-alg-ml-kem-768
       -- KEY no ASN.1 wrapping; 1184 octets --
       PARAMS ARE absent
       CERT-KEY-USAGE { keyEncipherment }
       PRIVATE-KEY ML-KEM-768-PrivateKey -- defined in Section 6
       }"

/-- (RFC 9935, 4) -/
def section_4'1.part3 : String := "     pk-ml-kem-1024 PUBLIC-KEY ::= {
       IDENTIFIER id-alg-ml-kem-1024
       -- KEY no ASN.1 wrapping; 1568 octets --
       PARAMS ARE absent
       CERT-KEY-USAGE { keyEncipherment }
       PRIVATE-KEY ML-KEM-1024-PrivateKey -- defined in Section 6
       }"

/-- (RFC 9935, 4) -/
def section_4'1.part4 : String := "     ML-KEM-512-PublicKey ::= OCTET STRING (SIZE (800))"

/-- (RFC 9935, 4) -/
def section_4'1.part5 : String := "     ML-KEM-768-PublicKey ::= OCTET STRING (SIZE (1184))"

/-- (RFC 9935, 4) -/
def section_4'1.part6 : String := "     ML-KEM-1024-PublicKey ::= OCTET STRING (SIZE (1568))"

/-- All of it. -/
def section_4'1 : String := "\n\n".intercalate ([section_4'1.part1, section_4'1.part2, section_4'1.part3, section_4'1.part4, section_4'1.part5, section_4'1.part6])

/-- (RFC 9935, 6) -/
def section_6 : String := "     OneAsymmetricKey ::= SEQUENCE {
       version                  Version,
       privateKeyAlgorithm      SEQUENCE {
       algorithm                PUBLIC-KEY.&id({PublicKeySet}),
       parameters               PUBLIC-KEY.&Params({PublicKeySet}
                                  {@privateKeyAlgorithm.algorithm})
                                     OPTIONAL},
       privateKey               OCTET STRING (CONTAINING
                                  PUBLIC-KEY.&PrivateKey({PublicKeySet}
                                    {@privateKeyAlgorithm.algorithm})),
       attributes           [0] Attributes OPTIONAL,
       ...,
       [[2: publicKey       [1] BIT STRING (CONTAINING
                                  PUBLIC-KEY.&Params({PublicKeySet}
                                    {@privateKeyAlgorithm.algorithm}))
                                    OPTIONAL ]],
       ...
     }"

/-- (RFC 9935, 6) -/
def section_6'1.part1 : String := "     ML-KEM-512-PrivateKey ::= CHOICE {
       seed [0] OCTET STRING (SIZE (64)),
       expandedKey OCTET STRING (SIZE (1632)),
       both SEQUENCE {
         seed OCTET STRING (SIZE (64)),
         expandedKey OCTET STRING (SIZE (1632))
         }
       }"

/-- (RFC 9935, 6) -/
def section_6'1.part2 : String := "     ML-KEM-768-PrivateKey ::= CHOICE {
       seed [0] OCTET STRING (SIZE (64)),
       expandedKey OCTET STRING (SIZE (2400)),
       both SEQUENCE {
         seed OCTET STRING (SIZE (64)),
         expandedKey OCTET STRING (SIZE (2400))
         }
       }"

/-- (RFC 9935, 6) -/
def section_6'1.part3 : String := "     ML-KEM-1024-PrivateKey ::= CHOICE {
       seed [0] OCTET STRING (SIZE (64)),
       expandedKey OCTET STRING (SIZE (3168)),
       both SEQUENCE {
         seed OCTET STRING (SIZE (64)),
         expandedKey OCTET STRING (SIZE (3168))
         }
       }"

/-- All of it. -/
def section_6'1 : String := "\n\n".intercalate ([section_6'1.part1, section_6'1.part2, section_6'1.part3])

end Crypto.Pieces.Rfc9935
