/-!
# What RFC 3394 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc3394

/-- (RFC 3394, 3) -/
def section_3.part1 : String := "       aes  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2) country(16)"

/-- (RFC 3394, 3) -/
def section_3.part2 : String := "          us(840) organization(1) gov(101) csor(3) nistAlgorithm(4) 1 }"

/-- (RFC 3394, 3) -/
def section_3.part3 : String := "       id-aes128-wrap  OBJECT IDENTIFIER  ::=  { aes 5 }
       id-aes192-wrap  OBJECT IDENTIFIER  ::=  { aes 25 }
       id-aes256-wrap  OBJECT IDENTIFIER  ::=  { aes 45 }"

/-- All of it. -/
def section_3 : String := "\n\n".intercalate ([section_3.part1, section_3.part2, section_3.part3])

end Crypto.Pieces.Rfc3394
