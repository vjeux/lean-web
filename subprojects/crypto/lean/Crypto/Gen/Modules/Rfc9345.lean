/-!
# The modules of RFC 9345

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9345

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part1 : String := "   DelegatedCredentialExtn
     { iso(1) identified-organization(3) dod(6) internet(1)
       security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-delegated-credential-extn(95) }"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part3 : String := "   -- EXPORT ALL"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part4 : String := "   IMPORTS"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part5 : String := "   EXTENSION
     FROM PKIX-CommonTypes-2009 -- From RFC 5912
     { iso(1) identified-organization(3) dod(6) internet(1)
       security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-pkixCommon-02(57) } ;"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part6 : String := "   -- OID"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part7 : String := "   id-cloudflare OBJECT IDENTIFIER ::=
     { iso(1) identified-organization(3) dod(6) internet(1) private(4)
       enterprise(1) 44363 }"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part8 : String := "   -- EXTENSION"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part9 : String := "   ext-delegationUsage EXTENSION ::=
     { SYNTAX DelegationUsage
       IDENTIFIED BY id-pe-delegationUsage }"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part10 : String := "   id-pe-delegationUsage OBJECT IDENTIFIER ::= { id-cloudflare 44 }"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part11 : String := "   DelegationUsage ::= NULL"

/-- (RFC 9345, appendix A) -/
def DelegatedCredentialExtn.part12 : String := "   END"

/-- All of it. -/
def DelegatedCredentialExtn : String := "\n\n".intercalate ([DelegatedCredentialExtn.part1, DelegatedCredentialExtn.part2, DelegatedCredentialExtn.part3, DelegatedCredentialExtn.part4, DelegatedCredentialExtn.part5, DelegatedCredentialExtn.part6, DelegatedCredentialExtn.part7, DelegatedCredentialExtn.part8, DelegatedCredentialExtn.part9, DelegatedCredentialExtn.part10, DelegatedCredentialExtn.part11, DelegatedCredentialExtn.part12])

end Crypto.Modules.Rfc9345
