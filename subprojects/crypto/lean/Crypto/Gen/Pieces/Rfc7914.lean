/-!
# What RFC 7914 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc7914

/-- (RFC 7914, 7) -/
def section_7 : String := "   id-scrypt OBJECT IDENTIFIER ::= {1 3 6 1 4 1 11591 4 11}"

/-- (RFC 7914, 7) -/
def section_7'1 : String := "   Scrypt-params ::= SEQUENCE {
          salt OCTET STRING,
          costParameter INTEGER (1..MAX),
          blockSize INTEGER (1..MAX),
          parallelizationParameter INTEGER (1..MAX),
          keyLength INTEGER (1..MAX) OPTIONAL }"

/-- (RFC 7914, 7) -/
def section_7'2 : String := "      PBES2-KDFs ALGORITHM-IDENTIFIER ::=
          { {Scrypt-params IDENTIFIED BY id-scrypt}, ... }"

end Crypto.Pieces.Rfc7914
