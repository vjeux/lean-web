/-!
# What RFC 4231 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc4231

/-- (RFC 4231, 3.1) -/
def section_3_1.part1 : String := "   rsadsi OBJECT IDENTIFIER ::=
       {iso(1) member-body(2) us(840) rsadsi(113549)}"

/-- (RFC 4231, 3.1) -/
def section_3_1.part2 : String := "   digestAlgorithm   OBJECT IDENTIFIER ::= {rsadsi 2}"

/-- (RFC 4231, 3.1) -/
def section_3_1.part3 : String := "   id-hmacWithSHA224 OBJECT IDENTIFIER ::= {digestAlgorithm 8}
   id-hmacWithSHA256 OBJECT IDENTIFIER ::= {digestAlgorithm 9}
   id-hmacWithSHA384 OBJECT IDENTIFIER ::= {digestAlgorithm 10}
   id-hmacWithSHA512 OBJECT IDENTIFIER ::= {digestAlgorithm 11}"

/-- All of it. -/
def section_3_1 : String := "\n\n".intercalate ([section_3_1.part1, section_3_1.part2, section_3_1.part3])

end Crypto.Pieces.Rfc4231
