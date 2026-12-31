/-!
# What RFC 9598 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc9598

/-- (see RFC 9598, 3) -/
def section_3.part1 : String := "   id-on-SmtpUTF8Mailbox OBJECT IDENTIFIER ::= { id-on 9 }"

/-- (see RFC 9598, 3) -/
def section_3.part2 : String := "   SmtpUTF8Mailbox ::= UTF8String (SIZE (1..MAX))"

/-- All of it. -/
def section_3 : String := "\n\n".intercalate ([section_3.part1, section_3.part2])

end Crypto.Pieces.Rfc9598
