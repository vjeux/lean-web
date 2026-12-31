/-!
# What RFC 2315 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc2315

/-- (see RFC 2315, 7) -/
def section_7.part1 : String := "   ContentInfo ::= SEQUENCE {
     contentType ContentType,
     content
       [0] EXPLICIT ANY DEFINED BY contentType OPTIONAL }"

/-- (see RFC 2315, 7) -/
def section_7.part2 : String := "   ContentType ::= OBJECT IDENTIFIER"

/-- All of it. -/
def section_7 : String := "\n\n".intercalate ([section_7.part1, section_7.part2])

/-- (RFC 2315, 8) -/
def section_8 : String := "   Data ::= OCTET STRING"

/-- (see RFC 2315, 9.4) -/
def section_9_4.part1 : String := "   DigestInfo ::= SEQUENCE {
     digestAlgorithm DigestAlgorithmIdentifier,
     digest Digest }"

/-- (see RFC 2315, 9.4) -/
def section_9_4.part2 : String := "   Digest ::= OCTET STRING"

/-- All of it. -/
def section_9_4 : String := "\n\n".intercalate ([section_9_4.part1, section_9_4.part2])

/-- (RFC 2315, 13) -/
def section_13 : String := "   EncryptedData ::= SEQUENCE {
     version Version,
     encryptedContentInfo EncryptedContentInfo }"

/-- (see RFC 2315, 14) -/
def section_14 : String := "   pkcs-7 OBJECT IDENTIFIER ::=
     { iso(1) member-body(2) us(840) rsadsi(113549)
         pkcs(1) 7 }"

/-- (see RFC 2315, 14) -/
def section_14'1 : String := "   data OBJECT IDENTIFIER ::= { pkcs-7 1 }
   signedData OBJECT IDENTIFIER ::= { pkcs-7 2 }
   envelopedData OBJECT IDENTIFIER ::= { pkcs-7 3 }
   signedAndEnvelopedData OBJECT IDENTIFIER ::=
      { pkcs-7 4 }
   digestedData OBJECT IDENTIFIER ::= { pkcs-7 5 }
   encryptedData OBJECT IDENTIFIER ::= { pkcs-7 6 }"

end Crypto.Pieces.Rfc2315
