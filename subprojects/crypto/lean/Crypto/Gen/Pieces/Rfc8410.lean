/-!
# What RFC 8410 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc8410

/-- (RFC 8410, 3) -/
def section_3 : String := "   AlgorithmIdentifier  ::=  SEQUENCE  {
       algorithm   OBJECT IDENTIFIER,
       parameters  ANY DEFINED BY algorithm OPTIONAL
   }"

/-- (RFC 8410, 3) -/
def section_3'1 : String := "   id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
   id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
   id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
   id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }"

/-- (see RFC 8410, 4) -/
def section_4 : String := "   SubjectPublicKeyInfo  ::=  SEQUENCE  {
       algorithm         AlgorithmIdentifier,
       subjectPublicKey  BIT STRING
   }"

/-- (RFC 8410, 6) -/
def section_6 : String := "      Certificate  ::=  SEQUENCE  {
           tbsCertificate       TBSCertificate,
           signatureAlgorithm   AlgorithmIdentifier,
           signatureValue       BIT STRING  }"

/-- (see RFC 8410, 7, erratum 6738) -/
def section_7.part1 : String := "   OneAsymmetricKey ::= SEQUENCE {
      version Version,
      privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
      privateKey PrivateKey,
      attributes [0] Attributes OPTIONAL,
      ...,
      [[2: publicKey [1] PublicKey OPTIONAL ]],
      ...
   }"

/-- (see RFC 8410, 7, erratum 6738) -/
def section_7.part2 : String := "   PrivateKey ::= OCTET STRING"

/-- (see RFC 8410, 7, erratum 6738) -/
def section_7.part3 : String := "   PublicKey ::= BIT STRING"

/-- All of it. -/
def section_7 : String := "\n\n".intercalate ([section_7.part1, section_7.part2, section_7.part3])

/-- (see RFC 8410, 7, erratum 6738) -/
def section_7'1 : String := "   CurvePrivateKey ::= OCTET STRING"

end Crypto.Pieces.Rfc8410
