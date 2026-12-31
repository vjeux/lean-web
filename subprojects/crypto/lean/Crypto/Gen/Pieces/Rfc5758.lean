/-!
# What RFC 5758 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5758

/-- (RFC 5758, 2) -/
def section_2.part1 : String := "   id-sha224  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
        country(16) us(840) organization(1) gov(101) csor(3)
        nistalgorithm(4) hashalgs(2) 4 }"

/-- (RFC 5758, 2) -/
def section_2.part2 : String := "   id-sha256  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
        country(16) us(840) organization(1) gov(101) csor(3)
        nistalgorithm(4) hashalgs(2) 1 }"

/-- (RFC 5758, 2) -/
def section_2.part3 : String := "   id-sha384  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
        country(16) us(840) organization(1) gov(101) csor(3)
        nistalgorithm(4) hashalgs(2) 2 }"

/-- (RFC 5758, 2) -/
def section_2.part4 : String := "   id-sha512  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
        country(16) us(840) organization(1) gov(101) csor(3)
        nistalgorithm(4) hashalgs(2) 3 }"

/-- All of it. -/
def section_2 : String := "\n\n".intercalate ([section_2.part1, section_2.part2, section_2.part3, section_2.part4])

/-- (RFC 5758, 3.1) -/
def section_3_1 : String := "   id-dsa-with-sha224 OBJECT IDENTIFIER  ::=  { joint-iso-ccitt(2)
       country(16) us(840) organization(1) gov(101) csor(3)
       algorithms(4) id-dsa-with-sha2(3) 1 }"

/-- (RFC 5758, 3.1) -/
def section_3_1'1 : String := "   id-dsa-with-sha256 OBJECT IDENTIFIER  ::=  { joint-iso-ccitt(2)
       country(16) us(840) organization(1) gov(101) csor(3)
       algorithms(4) id-dsa-with-sha2(3) 2 }"

/-- (RFC 5758, 3.2) -/
def section_3_2.part1 : String := "   ecdsa-with-SHA224 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 1 }"

/-- (RFC 5758, 3.2) -/
def section_3_2.part2 : String := "   ecdsa-with-SHA256 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 2 }"

/-- (RFC 5758, 3.2) -/
def section_3_2.part3 : String := "   ecdsa-with-SHA384 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 3 }"

/-- (RFC 5758, 3.2) -/
def section_3_2.part4 : String := "   ecdsa-with-SHA512 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 4 }"

/-- All of it. -/
def section_3_2 : String := "\n\n".intercalate ([section_3_2.part1, section_3_2.part2, section_3_2.part3, section_3_2.part4])

end Crypto.Pieces.Rfc5758
