/-!
# What RFC 7633 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc7633

/-- (RFC 7633, 4) -/
def section_4.part1 : String := "   id-pe-tlsfeature OBJECT IDENTIFIER ::=  { id-pe 24 }"

/-- (RFC 7633, 4) -/
def section_4.part2 : String := "   Features ::= SEQUENCE OF INTEGER"

/-- All of it. -/
def section_4 : String := "\n\n".intercalate ([section_4.part1, section_4.part2])

end Crypto.Pieces.Rfc7633
