/-!
# What RFC 9925 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc9925

/-- (RFC 9925, 3.1) -/
def section_3_1 : String := "     id-alg-unsigned OBJECT IDENTIFIER ::= {1 3 6 1 5 5 7 6 36}"

/-- (see RFC 9925, 3.2) -/
def section_3_2 : String := "     id-rdna-unsigned OBJECT IDENTIFIER ::= {1 3 6 1 5 5 7 25 1}"

end Crypto.Pieces.Rfc9925
