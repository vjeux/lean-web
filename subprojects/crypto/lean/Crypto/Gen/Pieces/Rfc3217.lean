/-!
# What RFC 3217 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc3217

/-- (RFC 3217, 3.3) -/
def section_3_3 : String := "      id-alg-CMS3DESwrap OBJECT IDENTIFIER ::= { iso(1) member-body(2)
         us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 6 }"

/-- (RFC 3217, 4.3) -/
def section_4_3 : String := "      id-alg-CMSRC2wrap OBJECT IDENTIFIER ::= { iso(1) member-body(2)
         us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 7 }"

/-- (RFC 3217, 4.3) -/
def section_4_3'1.part1 : String := "      RC2wrapParameter ::= RC2ParameterVersion"

/-- (RFC 3217, 4.3) -/
def section_4_3'1.part2 : String := "      RC2ParameterVersion ::= INTEGER"

/-- All of it. -/
def section_4_3'1 : String := "\n\n".intercalate ([section_4_3'1.part1, section_4_3'1.part2])

end Crypto.Pieces.Rfc3217
