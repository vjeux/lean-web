/-!
# What RFC 5208 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5208

/-- (RFC 5208, 5, erratum 1890) -/
def section_5.part1 : String := "      PrivateKeyInfo ::= SEQUENCE {
        version                   Version,
        privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
        privateKey                PrivateKey,
        attributes           [0]  IMPLICIT Attributes OPTIONAL }"

/-- (RFC 5208, 5, erratum 1890) -/
def section_5.part2 : String := "      Version ::= INTEGER"

/-- (RFC 5208, 5, erratum 1890) -/
def section_5.part3 : String := "      PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5208, 5, erratum 1890) -/
def section_5.part4 : String := "      PrivateKey ::= OCTET STRING"

/-- (RFC 5208, 5, erratum 1890) -/
def section_5.part5 : String := "      Attributes ::= SET OF Attribute"

/-- All of it. -/
def section_5 : String := "\n\n".intercalate ([section_5.part1, section_5.part2, section_5.part3, section_5.part4, section_5.part5])

/-- (RFC 5208, 6) -/
def section_6.part1 : String := "      EncryptedPrivateKeyInfo ::= SEQUENCE {
        encryptionAlgorithm  EncryptionAlgorithmIdentifier,
        encryptedData        EncryptedData }"

/-- (RFC 5208, 6) -/
def section_6.part2 : String := "      EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5208, 6) -/
def section_6.part3 : String := "      EncryptedData ::= OCTET STRING"

/-- All of it. -/
def section_6 : String := "\n\n".intercalate ([section_6.part1, section_6.part2, section_6.part3])

end Crypto.Pieces.Rfc5208
