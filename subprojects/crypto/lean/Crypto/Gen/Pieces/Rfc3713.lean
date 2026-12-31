/-!
# What RFC 3713 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc3713

/-- (RFC 3713, 3) -/
def section_3 : String := "      id-camellia128-cbc OBJECT IDENTIFIER ::=
          { iso(1) member-body(2) 392 200011 61 security(1)
            algorithm(1) symmetric-encryption-algorithm(1)
            camellia128-cbc(2) }"

/-- (RFC 3713, 3) -/
def section_3'1 : String := "      id-camellia192-cbc OBJECT IDENTIFIER ::=
          { iso(1) member-body(2) 392 200011 61 security(1)
            algorithm(1) symmetric-encryption-algorithm(1)
            camellia192-cbc(3) }"

/-- (RFC 3713, 3) -/
def section_3'2 : String := "      id-camellia256-cbc OBJECT IDENTIFIER ::=
          { iso(1) member-body(2) 392 200011 61 security(1)
            algorithm(1) symmetric-encryption-algorithm(1)
            camellia256-cbc(4) }"

/-- (RFC 3713, 3) -/
def section_3'3.part1 : String := "      CamelliaCBCParameter ::= CamelliaIV  --  Initialization Vector"

/-- (RFC 3713, 3) -/
def section_3'3.part2 : String := "      CamelliaIV ::= OCTET STRING (SIZE(16))"

/-- All of it. -/
def section_3'3 : String := "\n\n".intercalate ([section_3'3.part1, section_3'3.part2])

end Crypto.Pieces.Rfc3713
