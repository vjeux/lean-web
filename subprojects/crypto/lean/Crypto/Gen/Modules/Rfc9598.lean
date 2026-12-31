/-!
# The modules of RFC 9598

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9598

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part1 : String := "   LAMPS-EaiAddresses-2016
   { iso(1) identified-organization(3) dod(6)
     internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
     id-mod-lamps-eai-addresses-2016(92) }"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part3 : String := "   IMPORTS
   OTHER-NAME
   FROM PKIX1Implicit-2009
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59) }"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part4 : String := "   id-pkix
   FROM PKIX1Explicit-2009
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51) } ;"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part5 : String := "   --
   -- otherName carries additional name types for subjectAltName,
   -- issuerAltName, and other uses of GeneralNames.
   --"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part6 : String := "   id-on OBJECT IDENTIFIER ::= { id-pkix 8 }"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part7 : String := "   SmtpUtf8OtherNames OTHER-NAME ::= { on-SmtpUTF8Mailbox, ... }"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part8 : String := "   on-SmtpUTF8Mailbox OTHER-NAME ::= {
       SmtpUTF8Mailbox IDENTIFIED BY id-on-SmtpUTF8Mailbox
   }"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part9 : String := "   id-on-SmtpUTF8Mailbox OBJECT IDENTIFIER ::= { id-on 9 }"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part10 : String := "   SmtpUTF8Mailbox ::= UTF8String (SIZE (1..MAX))"

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part11 : String := "   -- SmtpUTF8Mailbox conforms to Mailbox as specified
   -- in Section 3.3 of RFC 6531. Additionally, all domain
   -- labels included in the SmtpUTF8Mailbox value are
   -- encoded as LDH Labels. In particular, domain labels
   -- are not encoded as U-Labels and instead are encoded
   -- using their A-label representation."

/-- (see RFC 9598, appendix A) -/
def LAMPS_EaiAddresses_2016.part12 : String := "   END"

/-- All of it. -/
def LAMPS_EaiAddresses_2016 : String := "\n\n".intercalate ([LAMPS_EaiAddresses_2016.part1, LAMPS_EaiAddresses_2016.part2, LAMPS_EaiAddresses_2016.part3, LAMPS_EaiAddresses_2016.part4, LAMPS_EaiAddresses_2016.part5, LAMPS_EaiAddresses_2016.part6, LAMPS_EaiAddresses_2016.part7, LAMPS_EaiAddresses_2016.part8, LAMPS_EaiAddresses_2016.part9, LAMPS_EaiAddresses_2016.part10, LAMPS_EaiAddresses_2016.part11, LAMPS_EaiAddresses_2016.part12])

end Crypto.Modules.Rfc9598
