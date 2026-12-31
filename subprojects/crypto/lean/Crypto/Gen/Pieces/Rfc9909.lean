/-!
# What RFC 9909 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc9909

/-- (RFC 9909, 3) -/
def section_3 : String := "   AlgorithmIdentifier{ALGORITHM-TYPE, ALGORITHM-TYPE:AlgorithmSet} ::=
           SEQUENCE {
               algorithm   ALGORITHM-TYPE.&id({AlgorithmSet}),
               parameters  ALGORITHM-TYPE.
                      &Params({AlgorithmSet}{@algorithm}) OPTIONAL
           }"

/-- (RFC 9909, 3) -/
def section_3'1.part1 : String := "      nistAlgorithms OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
        country(16) us(840) organization(1) gov(101) csor(3) 4 }"

/-- (RFC 9909, 3) -/
def section_3'1.part2 : String := "      sigAlgs OBJECT IDENTIFIER ::= { nistAlgorithms 3 }"

/-- (RFC 9909, 3) -/
def section_3'1.part3 : String := "      id-slh-dsa-sha2-128s OBJECT IDENTIFIER ::= { sigAlgs 20 }"

/-- (RFC 9909, 3) -/
def section_3'1.part4 : String := "      id-slh-dsa-sha2-128f OBJECT IDENTIFIER ::= { sigAlgs 21 }"

/-- (RFC 9909, 3) -/
def section_3'1.part5 : String := "      id-slh-dsa-sha2-192s OBJECT IDENTIFIER ::= { sigAlgs 22 }"

/-- (RFC 9909, 3) -/
def section_3'1.part6 : String := "      id-slh-dsa-sha2-192f OBJECT IDENTIFIER ::= { sigAlgs 23 }"

/-- (RFC 9909, 3) -/
def section_3'1.part7 : String := "      id-slh-dsa-sha2-256s OBJECT IDENTIFIER ::= { sigAlgs 24 }"

/-- (RFC 9909, 3) -/
def section_3'1.part8 : String := "      id-slh-dsa-sha2-256f OBJECT IDENTIFIER ::= { sigAlgs 25 }"

/-- (RFC 9909, 3) -/
def section_3'1.part9 : String := "      id-slh-dsa-shake-128s OBJECT IDENTIFIER ::= { sigAlgs 26 }"

/-- (RFC 9909, 3) -/
def section_3'1.part10 : String := "      id-slh-dsa-shake-128f OBJECT IDENTIFIER ::= { sigAlgs 27 }"

/-- (RFC 9909, 3) -/
def section_3'1.part11 : String := "      id-slh-dsa-shake-192s OBJECT IDENTIFIER ::= { sigAlgs 28 }"

/-- (RFC 9909, 3) -/
def section_3'1.part12 : String := "      id-slh-dsa-shake-192f OBJECT IDENTIFIER ::= { sigAlgs 29 }"

/-- (RFC 9909, 3) -/
def section_3'1.part13 : String := "      id-slh-dsa-shake-256s OBJECT IDENTIFIER ::= { sigAlgs 30 }"

/-- (RFC 9909, 3) -/
def section_3'1.part14 : String := "      id-slh-dsa-shake-256f OBJECT IDENTIFIER ::= { sigAlgs 31 }"

/-- All of it. -/
def section_3'1 : String := "\n\n".intercalate ([section_3'1.part1, section_3'1.part2, section_3'1.part3, section_3'1.part4, section_3'1.part5, section_3'1.part6, section_3'1.part7, section_3'1.part8, section_3'1.part9, section_3'1.part10, section_3'1.part11, section_3'1.part12, section_3'1.part13, section_3'1.part14])

/-- (RFC 9909, 3) -/
def section_3'2.part1 : String := "      nistAlgorithms OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
        country(16) us(840) organization(1) gov(101) csor(3) 4 }"

/-- (RFC 9909, 3) -/
def section_3'2.part2 : String := "      sigAlgs OBJECT IDENTIFIER ::= { nistAlgorithms 3 }"

/-- (RFC 9909, 3) -/
def section_3'2.part3 : String := "      id-hash-slh-dsa-sha2-128s-with-sha256 OBJECT IDENTIFIER ::= {
         sigAlgs 35 }"

/-- (RFC 9909, 3) -/
def section_3'2.part4 : String := "      id-hash-slh-dsa-sha2-128f-with-sha256 OBJECT IDENTIFIER ::= {
         sigAlgs 36 }"

/-- (RFC 9909, 3) -/
def section_3'2.part5 : String := "      id-hash-slh-dsa-sha2-192s-with-sha512 OBJECT IDENTIFIER ::= {
         sigAlgs 37 }"

/-- (RFC 9909, 3) -/
def section_3'2.part6 : String := "      id-hash-slh-dsa-sha2-192f-with-sha512 OBJECT IDENTIFIER ::= {
         sigAlgs 38 }"

/-- (RFC 9909, 3) -/
def section_3'2.part7 : String := "      id-hash-slh-dsa-sha2-256s-with-sha512 OBJECT IDENTIFIER ::= {
         sigAlgs 39 }"

/-- (RFC 9909, 3) -/
def section_3'2.part8 : String := "      id-hash-slh-dsa-sha2-256f-with-sha512 OBJECT IDENTIFIER ::= {
         sigAlgs 40 }"

/-- (RFC 9909, 3) -/
def section_3'2.part9 : String := "      id-hash-slh-dsa-shake-128s-with-shake128 OBJECT IDENTIFIER ::= {
         sigAlgs 41 }"

/-- (RFC 9909, 3) -/
def section_3'2.part10 : String := "      id-hash-slh-dsa-shake-128f-with-shake128 OBJECT IDENTIFIER ::= {
         sigAlgs 42 }"

/-- (RFC 9909, 3) -/
def section_3'2.part11 : String := "      id-hash-slh-dsa-shake-192s-with-shake256 OBJECT IDENTIFIER ::= {
         sigAlgs 43 }"

/-- (RFC 9909, 3) -/
def section_3'2.part12 : String := "      id-hash-slh-dsa-shake-192f-with-shake256 OBJECT IDENTIFIER ::= {
         sigAlgs 44 }"

/-- (RFC 9909, 3) -/
def section_3'2.part13 : String := "      id-hash-slh-dsa-shake-256s-with-shake256 OBJECT IDENTIFIER ::= {
         sigAlgs 45 }"

/-- (RFC 9909, 3) -/
def section_3'2.part14 : String := "      id-hash-slh-dsa-shake-256f-with-shake256 OBJECT IDENTIFIER ::= {
         sigAlgs 46 }"

/-- All of it. -/
def section_3'2 : String := "\n\n".intercalate ([section_3'2.part1, section_3'2.part2, section_3'2.part3, section_3'2.part4, section_3'2.part5, section_3'2.part6, section_3'2.part7, section_3'2.part8, section_3'2.part9, section_3'2.part10, section_3'2.part11, section_3'2.part12, section_3'2.part13, section_3'2.part14])

/-- (RFC 9909, 4) -/
def section_4.part1 : String := "     Certificate  ::=  SIGNED{ TBSCertificate }"

/-- (RFC 9909, 4) -/
def section_4.part2 : String := "     SIGNED{ToBeSigned} ::= SEQUENCE {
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
def section_4 : String := "\n\n".intercalate ([section_4.part1, section_4.part2])

/-- (RFC 9909, 5) -/
def section_5 : String := "     SubjectPublicKeyInfo {PUBLIC-KEY: IOSet} ::= SEQUENCE {
         algorithm        AlgorithmIdentifier {PUBLIC-KEY, {IOSet}},
         subjectPublicKey BIT STRING }"

/-- (RFC 9909, 5) -/
def section_5'1.part1 : String := "      pk-slh-dsa-sha2-128s PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-sha2-128s
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part2 : String := "      pk-slh-dsa-sha2-128f PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-sha2-128f
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part3 : String := "      pk-slh-dsa-sha2-192s PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-sha2-192s
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part4 : String := "      pk-slh-dsa-sha2-192f PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-sha2-192f
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part5 : String := "      pk-slh-dsa-sha2-256s PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-sha2-256s
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part6 : String := "      pk-slh-dsa-sha2-256f PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-sha2-256f
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part7 : String := "      pk-slh-dsa-shake-128s PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-shake-128s
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part8 : String := "      pk-slh-dsa-shake-128f PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-shake-128f
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part9 : String := "      pk-slh-dsa-shake-192s PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-shake-192s
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part10 : String := "      pk-slh-dsa-shake-192f PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-shake-192f
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part11 : String := "      pk-slh-dsa-shake-256s PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-shake-256s
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part12 : String := "      pk-slh-dsa-shake-256f PUBLIC-KEY ::= {
         IDENTIFIER id-slh-dsa-shake-256f
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'1.part13 : String := "      SLH-DSA-PublicKey ::= OCTET STRING"

/-- (RFC 9909, 5) -/
def section_5'1.part14 : String := "      SLH-DSA-PrivateKey ::= OCTET STRING"

/-- All of it. -/
def section_5'1 : String := "\n\n".intercalate ([section_5'1.part1, section_5'1.part2, section_5'1.part3, section_5'1.part4, section_5'1.part5, section_5'1.part6, section_5'1.part7, section_5'1.part8, section_5'1.part9, section_5'1.part10, section_5'1.part11, section_5'1.part12, section_5'1.part13, section_5'1.part14])

/-- (RFC 9909, 5) -/
def section_5'2.part1 : String := "      pk-hash-slh-dsa-sha2-128s-with-sha256 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-sha2-128s-with-sha256
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part2 : String := "      pk-hash-slh-dsa-sha2-128f-with-sha256 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-sha2-128f-with-sha256
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part3 : String := "      pk-hash-slh-dsa-sha2-192s-with-sha512 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-sha2-192s-with-sha512
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part4 : String := "      pk-hash-slh-dsa-sha2-192f-with-sha512 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-sha2-192f-with-sha512
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part5 : String := "      pk-hash-slh-dsa-sha2-256s-with-sha512 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-sha2-256s-with-sha512
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part6 : String := "      pk-hash-slh-dsa-sha2-256f-with-sha512 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-sha2-256f-with-sha512
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part7 : String := "      pk-hash-slh-dsa-shake-128s-with-shake128 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-shake-128s-with-shake128
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part8 : String := "      pk-hash-slh-dsa-shake-128f-with-shake128 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-shake-128f-with-shake128
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part9 : String := "      pk-hash-slh-dsa-shake-192s-with-shake256 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-shake-192s-with-shake256
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part10 : String := "      pk-hash-slh-dsa-shake-192f-with-shake256 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-shake-192f-with-shake256
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part11 : String := "      pk-hash-slh-dsa-shake-256s-with-shake256 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-shake-256s-with-shake256
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, 5) -/
def section_5'2.part12 : String := "      pk-hash-slh-dsa-shake-256f-with-shake256 PUBLIC-KEY ::= {
         IDENTIFIER id-hash-slh-dsa-shake-256f-with-shake256
         -- KEY no ASN.1 wrapping --
         CERT-KEY-USAGE
            { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
         -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- All of it. -/
def section_5'2 : String := "\n\n".intercalate ([section_5'2.part1, section_5'2.part2, section_5'2.part3, section_5'2.part4, section_5'2.part5, section_5'2.part6, section_5'2.part7, section_5'2.part8, section_5'2.part9, section_5'2.part10, section_5'2.part11, section_5'2.part12])

/-- (RFC 9909, 7) -/
def section_7.part1 : String := "      OneAsymmetricKey ::= SEQUENCE {
         version Version,
         privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
         privateKey PrivateKey,
         attributes [0] IMPLICIT Attributes OPTIONAL,
         ...,
         [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
         ...
      }"

/-- (RFC 9909, 7) -/
def section_7.part2 : String := "      PrivateKey ::= OCTET STRING"

/-- (RFC 9909, 7) -/
def section_7.part3 : String := "      PublicKey ::= BIT STRING"

/-- All of it. -/
def section_7 : String := "\n\n".intercalate ([section_7.part1, section_7.part2, section_7.part3])

end Crypto.Pieces.Rfc9909
