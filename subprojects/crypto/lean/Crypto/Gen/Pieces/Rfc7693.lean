/-!
# What RFC 7693 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc7693

/-- (see RFC 7693, 4) -/
def section_4.part1 : String := "          hashAlgs OBJECT IDENTIFIER ::= {
              iso(1) identified-organization(3) dod(6) internet(1)
              private(4) enterprise(1) kudelski(1722) cryptography(12) 2
          }
          macAlgs OBJECT IDENTIFIER ::= {
              iso(1) identified-organization(3) dod(6) internet(1)
              private(4) enterprise(1) kudelski(1722) cryptography(12) 3
          }"

/-- (see RFC 7693, 4) -/
def section_4.part2 : String := "          -- the two BLAKE2 variants --
          blake2b OBJECT IDENTIFIER ::= { hashAlgs 1 }
          blake2s OBJECT IDENTIFIER ::= { hashAlgs 2 }"

/-- (see RFC 7693, 4) -/
def section_4.part3 : String := "          -- BLAKE2b Identifiers --
          id-blake2b160 OBJECT IDENTIFIER ::= { blake2b 5 }
          id-blake2b256 OBJECT IDENTIFIER ::= { blake2b 8 }
          id-blake2b384 OBJECT IDENTIFIER ::= { blake2b 12 }
          id-blake2b512 OBJECT IDENTIFIER ::= { blake2b 16 }"

/-- (see RFC 7693, 4) -/
def section_4.part4 : String := "          -- BLAKE2s Identifiers --
          id-blake2s128 OBJECT IDENTIFIER ::= { blake2s 4 }
          id-blake2s160 OBJECT IDENTIFIER ::= { blake2s 5 }
          id-blake2s224 OBJECT IDENTIFIER ::= { blake2s 7 }
          id-blake2s256 OBJECT IDENTIFIER ::= { blake2s 8 }"

/-- All of it. -/
def section_4 : String := "\n\n".intercalate ([section_4.part1, section_4.part2, section_4.part3, section_4.part4])

end Crypto.Pieces.Rfc7693
