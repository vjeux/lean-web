/-!
# What RFC 1321 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc1321

/-- (RFC 1321, 1) -/
def section_1 : String := "   md5 OBJECT IDENTIFIER ::=
     {iso(1) member-body(2) us(840) rsadsi(113549) digestAlgorithm(2) 5}"

end Crypto.Pieces.Rfc1321
