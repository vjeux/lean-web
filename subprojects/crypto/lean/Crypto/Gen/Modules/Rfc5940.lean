/-!
# The modules of RFC 5940

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5940

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part1 : String := "   CMS-Other-RIs-2009-88
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-cms-otherRIs-2009-88(63)
     }"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part3 : String := "   BEGIN"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part4 : String := "   -- EXPORTS ALL
   IMPORTS"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part5 : String := "   -- FROM CMS [CMS]"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part6 : String := "   ContentInfo
     FROM CryptographicMessageSyntax2004
     { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
       smime(16) modules(0) cms-2004(24) }"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part7 : String := "   ;"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part8 : String := "   id-ri OBJECT IDENTIFIER ::= { iso(1) identified-organization(3)
     dod(6) internet(1) security(5) mechanisms(5) pkix(7) ri(16) }"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part9 : String := "   -- RevocationInfoChoice for OCSP response
   -- OID included in otherRevInfoFormat
   -- signed OCSP response included in otherRevInfo"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part10 : String := "   id-ri-ocsp-response OBJECT IDENTIFIER ::= { id-ri 2 }"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part11 : String := "   -- RevocationInfoChoice for SCVP response
   -- OID included in otherRevInfoFormat
   -- SCVPReqRes included in otherRevInfo
   id-ri-scvp OBJECT IDENTIFIER ::= { id-ri 4 }"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part12 : String := "   SCVPReqRes ::= SEQUENCE {
     request  [0] EXPLICIT ContentInfo OPTIONAL,
     response     ContentInfo }"

/-- (RFC 5940, A.1) -/
def CMS_Other_RIs_2009_88.part13 : String := "   END"

/-- All of it. -/
def CMS_Other_RIs_2009_88 : String := "\n\n".intercalate ([CMS_Other_RIs_2009_88.part1, CMS_Other_RIs_2009_88.part2, CMS_Other_RIs_2009_88.part3, CMS_Other_RIs_2009_88.part4, CMS_Other_RIs_2009_88.part5, CMS_Other_RIs_2009_88.part6, CMS_Other_RIs_2009_88.part7, CMS_Other_RIs_2009_88.part8, CMS_Other_RIs_2009_88.part9, CMS_Other_RIs_2009_88.part10, CMS_Other_RIs_2009_88.part11, CMS_Other_RIs_2009_88.part12, CMS_Other_RIs_2009_88.part13])

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part1 : String := "   CMS-Other-RIs-2009-02
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-cms-otherRIs-2009-93(64)
     }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part3 : String := "   BEGIN"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part4 : String := "   -- EXPORT ALL
   IMPORTS"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part5 : String := "   -- FROM [PROFILE-ASN]"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part6 : String := "   OCSPResponse
     FROM OCSP-2009
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-ocsp-02(48) }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part7 : String := "   -- FROM [CMS-ASN]"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part8 : String := "   ContentInfo, OTHER-REVOK-INFO
     FROM CryptographicMessageSyntax-2009
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
         smime(16) modules(0) id-mod-cms-2004-02(41) }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part9 : String := "   ;"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part10 : String := "   -- Defines OCSP and SCVP formats for RevocationInfoChoice"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part11 : String := "   SupportedOtherRevokInfo OTHER-REVOK-INFO ::= {
     ri-ocsp-response |
     ri-scvp,
     ... }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part12 : String := "   ri-ocsp-response OTHER-REVOK-INFO ::= {
     OCSPResponse IDENTIFIED BY id-ri-ocsp-response }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part13 : String := "   id-ri OBJECT IDENTIFIER ::= { iso(1) identified-organization(3)
     dod(6) internet(1) security(5) mechanisms(5) pkix(7) ri(16) }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part14 : String := "   id-ri-ocsp-response OBJECT IDENTIFIER ::= { id-ri 2 }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part15 : String := "   ri-scvp OTHER-REVOK-INFO ::= {
     SCVPReqRes IDENTIFIED BY id-ri-scvp }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part16 : String := "   id-ri-scvp OBJECT IDENTIFIER ::= { id-ri 4 }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part17 : String := "   SCVPReqRes ::= SEQUENCE {
     request  [0] EXPLICIT ContentInfo OPTIONAL,
     response     ContentInfo }"

/-- (RFC 5940, A.2) -/
def CMS_Other_RIs_2009_02.part18 : String := "   END"

/-- All of it. -/
def CMS_Other_RIs_2009_02 : String := "\n\n".intercalate ([CMS_Other_RIs_2009_02.part1, CMS_Other_RIs_2009_02.part2, CMS_Other_RIs_2009_02.part3, CMS_Other_RIs_2009_02.part4, CMS_Other_RIs_2009_02.part5, CMS_Other_RIs_2009_02.part6, CMS_Other_RIs_2009_02.part7, CMS_Other_RIs_2009_02.part8, CMS_Other_RIs_2009_02.part9, CMS_Other_RIs_2009_02.part10, CMS_Other_RIs_2009_02.part11, CMS_Other_RIs_2009_02.part12, CMS_Other_RIs_2009_02.part13, CMS_Other_RIs_2009_02.part14, CMS_Other_RIs_2009_02.part15, CMS_Other_RIs_2009_02.part16, CMS_Other_RIs_2009_02.part17, CMS_Other_RIs_2009_02.part18])

end Crypto.Modules.Rfc5940
