/-!
# The modules of RFC 9608

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9608

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part1 : String := "     NoRevAvailExtn
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-noRevAvail(110) }"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part2 : String := "     DEFINITIONS IMPLICIT TAGS ::=
     BEGIN"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part3 : String := "     IMPORTS
       EXTENSION
       FROM PKIX-CommonTypes-2009  -- RFC 5912
         { iso(1) identified-organization(3) dod(6) internet(1)
           security(5) mechanisms(5) pkix(7) id-mod(0)
           id-mod-pkixCommon-02(57) } ;"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part4 : String := "     -- noRevAvail Certificate Extension"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part5 : String := "     ext-noRevAvail EXTENSION ::= {
       SYNTAX NULL
       IDENTIFIED BY id-ce-noRevAvail
       CRITICALITY { FALSE } }"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part6 : String := "     -- noRevAvail Certificate Extension OID"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part7 : String := "     id-ce OBJECT IDENTIFIER ::= { joint-iso-ccitt(2) ds(5) 29 }"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part8 : String := "     id-ce-noRevAvail OBJECT IDENTIFIER ::= { id-ce 56 }"

/-- (RFC 9608, 5) -/
def NoRevAvailExtn.part9 : String := "     END"

/-- All of it. -/
def NoRevAvailExtn : String := "\n\n".intercalate ([NoRevAvailExtn.part1, NoRevAvailExtn.part2, NoRevAvailExtn.part3, NoRevAvailExtn.part4, NoRevAvailExtn.part5, NoRevAvailExtn.part6, NoRevAvailExtn.part7, NoRevAvailExtn.part8, NoRevAvailExtn.part9])

end Crypto.Modules.Rfc9608
