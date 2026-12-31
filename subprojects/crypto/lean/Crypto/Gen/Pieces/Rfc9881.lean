/-!
# What RFC 9881 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc9881

/-- (RFC 9881, 2) -/
def section_2 : String := "   AlgorithmIdentifier{ALGORITHM-TYPE, ALGORITHM-TYPE:AlgorithmSet} ::=
           SEQUENCE {
               algorithm   ALGORITHM-TYPE.&id({AlgorithmSet}),
               parameters  ALGORITHM-TYPE.
                      &Params({AlgorithmSet}{@algorithm}) OPTIONAL
           }"

/-- (RFC 9881, 2) -/
def section_2'1.part1 : String := "      id-ml-dsa-44 OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
               country(16) us(840) organization(1) gov(101) csor(3)
               nistAlgorithm(4) sigAlgs(3) id-ml-dsa-44(17) }"

/-- (RFC 9881, 2) -/
def section_2'1.part2 : String := "      id-ml-dsa-65 OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
               country(16) us(840) organization(1) gov(101) csor(3)
               nistAlgorithm(4) sigAlgs(3) id-ml-dsa-65(18) }"

/-- (RFC 9881, 2) -/
def section_2'1.part3 : String := "      id-ml-dsa-87 OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
               country(16) us(840) organization(1) gov(101) csor(3)
               nistAlgorithm(4) sigAlgs(3) id-ml-dsa-87(19) }"

/-- All of it. -/
def section_2'1 : String := "\n\n".intercalate ([section_2'1.part1, section_2'1.part2, section_2'1.part3])

/-- (RFC 9881, 3) -/
def section_3.part1 : String := "     Certificate  ::=  SIGNED{ TBSCertificate }"

/-- (RFC 9881, 3) -/
def section_3.part2 : String := "     SIGNED{ToBeSigned} ::= SEQUENCE {
        toBeSigned           ToBeSigned,
        algorithmIdentifier  SEQUENCE {
            algorithm        SIGNATURE-ALGORITHM.
                               &id({SignatureAlgorithms}),
            parameters       SIGNATURE-ALGORITHM.
                               &Params({SignatureAlgorithms}
                                 {@algorithmIdentifier.algorithm})
                                   OPTIONAL
        },
        signature BIT STRING (CONTAINING SIGNATURE-ALGORITHM.&Value(
                                 {SignatureAlgorithms}
                                 {@algorithmIdentifier.algorithm}))
     }"

/-- All of it. -/
def section_3 : String := "\n\n".intercalate ([section_3.part1, section_3.part2])

/-- (RFC 9881, 3) -/
def section_3'1 : String := "      CertificateList  ::=  SIGNED{ TBSCertList }"

/-- (RFC 9881, 3) -/
def section_3'2.part1 : String := "     sa-ml-dsa-44 SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-ml-dsa-44
       PARAMS ARE absent
       PUBLIC-KEYS { pk-ml-dsa-44 }
       SMIME-CAPS { IDENTIFIED BY id-ml-dsa-44 }
       }"

/-- (RFC 9881, 3) -/
def section_3'2.part2 : String := "     sa-ml-dsa-65 SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-ml-dsa-65
       PARAMS ARE absent
       PUBLIC-KEYS { pk-ml-dsa-65 }
       SMIME-CAPS { IDENTIFIED BY id-ml-dsa-65 }
       }"

/-- (RFC 9881, 3) -/
def section_3'2.part3 : String := "     sa-ml-dsa-87 SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-ml-dsa-87
       PARAMS ARE absent
       PUBLIC-KEYS { pk-ml-dsa-87 }
       SMIME-CAPS { IDENTIFIED BY id-ml-dsa-87 }
       }"

/-- All of it. -/
def section_3'2 : String := "\n\n".intercalate ([section_3'2.part1, section_3'2.part2, section_3'2.part3])

/-- (RFC 9881, 4) -/
def section_4 : String := "     SubjectPublicKeyInfo {PUBLIC-KEY: IOSet} ::= SEQUENCE {
         algorithm        AlgorithmIdentifier {PUBLIC-KEY, {IOSet}},
         subjectPublicKey BIT STRING
     }"

/-- (RFC 9881, 4) -/
def section_4'1.part1 : String := "     pk-ml-dsa-44 PUBLIC-KEY ::= {
       IDENTIFIER id-ml-dsa-44
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       PRIVATE-KEY ML-DSA-44-PrivateKey }  -- defined in Section 6"

/-- (RFC 9881, 4) -/
def section_4'1.part2 : String := "     pk-ml-dsa-65 PUBLIC-KEY ::= {
       IDENTIFIER id-ml-dsa-65
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       PRIVATE-KEY ML-DSA-65-PrivateKey }  -- defined in Section 6"

/-- (RFC 9881, 4) -/
def section_4'1.part3 : String := "     pk-ml-dsa-87 PUBLIC-KEY ::= {
       IDENTIFIER id-ml-dsa-87
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       PRIVATE-KEY ML-DSA-87-PrivateKey }  -- defined in Section 6"

/-- (RFC 9881, 4) -/
def section_4'1.part4 : String := "     ML-DSA-44-PublicKey ::= OCTET STRING (SIZE (1312))"

/-- (RFC 9881, 4) -/
def section_4'1.part5 : String := "     ML-DSA-65-PublicKey ::= OCTET STRING (SIZE (1952))"

/-- (RFC 9881, 4) -/
def section_4'1.part6 : String := "     ML-DSA-87-PublicKey ::= OCTET STRING (SIZE (2592))"

/-- All of it. -/
def section_4'1 : String := "\n\n".intercalate ([section_4'1.part1, section_4'1.part2, section_4'1.part3, section_4'1.part4, section_4'1.part5, section_4'1.part6])

/-- (RFC 9881, 6) -/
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

/-- (RFC 9881, 6) -/
def section_6'1.part1 : String := "   ML-DSA-44-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (32)),
     expandedKey OCTET STRING (SIZE (2560)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (32)),
         expandedKey OCTET STRING (SIZE (2560))
         }
     }"

/-- (RFC 9881, 6) -/
def section_6'1.part2 : String := "   ML-DSA-65-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (32)),
     expandedKey OCTET STRING (SIZE (4032)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (32)),
         expandedKey OCTET STRING (SIZE (4032))
         }
     }"

/-- (RFC 9881, 6) -/
def section_6'1.part3 : String := "   ML-DSA-87-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (32)),
     expandedKey OCTET STRING (SIZE (4896)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (32)),
         expandedKey OCTET STRING (SIZE (4896))
         }
     }"

/-- All of it. -/
def section_6'1 : String := "\n\n".intercalate ([section_6'1.part1, section_6'1.part2, section_6'1.part3])

end Crypto.Pieces.Rfc9881
