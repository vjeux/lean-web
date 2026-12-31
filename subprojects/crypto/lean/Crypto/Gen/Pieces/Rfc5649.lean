/-!
# What RFC 5649 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5649

/-- (RFC 5649, 5) -/
def section_5.part1 : String := "      aes OBJECT IDENTIFIER ::= { joint-iso-itu-t(2) country(16)
                us(840) organization(1) gov(101) csor(3)
                nistAlgorithm(4) 1 }"

/-- (RFC 5649, 5) -/
def section_5.part2 : String := "      id-aes128-wrap     OBJECT IDENTIFIER ::= { aes 5 }
      id-aes128-wrap-pad OBJECT IDENTIFIER ::= { aes 8 }"

/-- (RFC 5649, 5) -/
def section_5.part3 : String := "      id-aes192-wrap     OBJECT IDENTIFIER ::= { aes 25 }
      id-aes192-wrap-pad OBJECT IDENTIFIER ::= { aes 28 }"

/-- (RFC 5649, 5) -/
def section_5.part4 : String := "      id-aes256-wrap     OBJECT IDENTIFIER ::= { aes 45 }
      id-aes256-wrap-pad OBJECT IDENTIFIER ::= { aes 48 }"

/-- All of it. -/
def section_5 : String := "\n\n".intercalate ([section_5.part1, section_5.part2, section_5.part3, section_5.part4])

end Crypto.Pieces.Rfc5649
