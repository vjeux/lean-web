/-!
# The modules of RFC 7633

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc7633

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part1 : String := "   TLS-Feature-Module-2015 {
       iso(1) identified-organization(3) dod(6) internet(1)
       security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-tls-feature-2015(86)}"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part3 : String := "       IMPORTS -- From RFC 5912"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part4 : String := "       id-pe
       FROM PKIX1Explicit-2009 {
           iso(1) identified-organization(3) dod(6) internet(1)
           security(5) mechanisms(5) pkix(7) id-mod(0)
           id-mod-pkix1-explicit-02(51)}"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part5 : String := "       EXTENSION
       FROM PKIX-CommonTypes-2009 {
           iso(1) identified-organization(3) dod(6) internet(1)
           security(5) mechanisms(5) pkix(7) id-mod(0)
           id-mod-pkixCommon-02(57)}
       ;"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part6 : String := "       CertExtensions EXTENSION ::= {
           ext-TLSFeatures, ... }"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part7 : String := "           -- TLS Features Extension"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part8 : String := "       ext-TLSFeatures EXTENSION ::= { SYNTAX
           Features IDENTIFIED BY id-pe-tlsfeature }"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part9 : String := "       id-pe-tlsfeature OBJECT IDENTIFIER ::= { id-pe 24 }"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part10 : String := "       Features ::= SEQUENCE OF INTEGER"

/-- (RFC 7633, appendix A) -/
def TLS_Feature_Module_2015.part11 : String := "   END"

/-- All of it. -/
def TLS_Feature_Module_2015 : String := "\n\n".intercalate ([TLS_Feature_Module_2015.part1, TLS_Feature_Module_2015.part2, TLS_Feature_Module_2015.part3, TLS_Feature_Module_2015.part4, TLS_Feature_Module_2015.part5, TLS_Feature_Module_2015.part6, TLS_Feature_Module_2015.part7, TLS_Feature_Module_2015.part8, TLS_Feature_Module_2015.part9, TLS_Feature_Module_2015.part10, TLS_Feature_Module_2015.part11])

end Crypto.Modules.Rfc7633
