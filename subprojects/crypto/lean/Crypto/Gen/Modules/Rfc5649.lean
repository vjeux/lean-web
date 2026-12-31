/-!
# The modules of RFC 5649

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5649

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part1 : String := "   AESKeyWrapWithPad-88 { iso(1) member-body(2) us(840) rsadsi(113549)
     pkcs(1) pkcs-9(9) smime(16) modules(0) 47 }"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::="

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part3 : String := "   BEGIN"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part4 : String := "   -- EXPORTS ALL --"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part5 : String := "   -- IMPORTS NONE --"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part6 : String := "   -- AES information object identifiers --"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part7 : String := "   aes OBJECT IDENTIFIER ::= {
     joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
     csor(3) nistAlgorithms(4) 1 }"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part8 : String := "   -- AES Key Wrap With Padding Algorithm Identifiers are to be used
   -- with the Parameter field absent"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part9 : String := "   id-aes128-wrap-pad OBJECT IDENTIFIER ::= { aes 8 }
   id-aes192-wrap-pad OBJECT IDENTIFIER ::= { aes 28 }
   id-aes256-wrap-pad OBJECT IDENTIFIER ::= { aes 48 }"

/-- (see RFC 5649, A.1) -/
def AESKeyWrapWithPad_88.part10 : String := "   END"

/-- All of it. -/
def AESKeyWrapWithPad_88 : String := "\n\n".intercalate ([AESKeyWrapWithPad_88.part1, AESKeyWrapWithPad_88.part2, AESKeyWrapWithPad_88.part3, AESKeyWrapWithPad_88.part4, AESKeyWrapWithPad_88.part5, AESKeyWrapWithPad_88.part6, AESKeyWrapWithPad_88.part7, AESKeyWrapWithPad_88.part8, AESKeyWrapWithPad_88.part9, AESKeyWrapWithPad_88.part10])

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part1 : String := "   AESKeyWrapWithPad-02 { iso(1) member-body(2) us(840) rsadsi(113549)
     pkcs(1) pkcs-9(9) smime(16) modules(0) 48 }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part3 : String := "   BEGIN"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part4 : String := "   -- EXPORTS ALL --"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part5 : String := "   IMPORTS
     AlgorithmIdentifier{}, CONTENT-ENCRYPTION, KEY-WRAP, SMIME-CAPS
     FROM AlgorithmInformation-2009  -- [CMS-ASN]
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-algorithmInformation-02(58) };"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part6 : String := "   AES-ContentEncryption CONTENT-ENCRYPTION ::= {
     cea-aes128-wrap-pad |
     cea-aes192-wrap-pad |
     cea-aes256-wrap-pad,
     ... }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part7 : String := "   AES-KeyWrap KEY-WRAP ::= {
     kwa-aes128-wrap-pad |
     kwa-aes192-wrap-pad |
     kwa-aes256-wrap-pad,
     ... }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part8 : String := "   SMimeCaps SMIME-CAPS ::= {
     cea-aes128-wrap-pad.&smimeCaps |
     cea-aes192-wrap-pad.&smimeCaps |
     cea-aes256-wrap-pad.&smimeCaps |
     kwa-aes128-wrap-pad.&smimeCaps |
     kwa-aes192-wrap-pad.&smimeCaps |
     kwa-aes256-wrap-pad.&smimeCaps,
     ... }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part9 : String := "   -- AES object identifier"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part10 : String := "   aes OBJECT IDENTIFIER ::= {
     joint-iso-itu-t(2) country(16) us(840) organization(1)
     gov(101) csor(3) nistAlgorithms(4) 1 }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part11 : String := "   -- Content Encryption Algorithms"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part12 : String := "   cea-aes128-wrap-pad CONTENT-ENCRYPTION ::= {
     IDENTIFIER id-aes128-wrap-pad
     PARAMS ARE absent
     SMIME-CAPS { IDENTIFIED BY id-aes128-wrap-pad } }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part13 : String := "   cea-aes192-wrap-pad CONTENT-ENCRYPTION ::= {
     IDENTIFIER id-aes192-wrap-pad
     PARAMS ARE absent
     SMIME-CAPS { IDENTIFIED BY id-aes192-wrap-pad } }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part14 : String := "   cea-aes256-wrap-pad CONTENT-ENCRYPTION ::= {
     IDENTIFIER id-aes256-wrap-pad
     PARAMS ARE absent
     SMIME-CAPS { IDENTIFIED BY id-aes256-wrap-pad } }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part15 : String := "   -- Key Wrap Algorithms"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part16 : String := "   kwa-aes128-wrap-pad KEY-WRAP ::= {
     IDENTIFIER id-aes128-wrap-pad
     PARAMS ARE absent
     SMIME-CAPS { IDENTIFIED BY id-aes128-wrap-pad } }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part17 : String := "   id-aes128-wrap-pad OBJECT IDENTIFIER ::= { aes 8 }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part18 : String := "   kwa-aes192-wrap-pad KEY-WRAP ::= {
     IDENTIFIER id-aes192-wrap-pad
     PARAMS ARE absent
     SMIME-CAPS { IDENTIFIED BY id-aes192-wrap-pad } }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part19 : String := "   id-aes192-wrap-pad OBJECT IDENTIFIER ::= { aes 28 }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part20 : String := "   kwa-aes256-wrap-pad KEY-WRAP ::= {
     IDENTIFIER id-aes256-wrap-pad
     PARAMS ARE absent
     SMIME-CAPS { IDENTIFIED BY id-aes256-wrap-pad } }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part21 : String := "   id-aes256-wrap-pad OBJECT IDENTIFIER ::= { aes 48 }"

/-- (RFC 5649, A.2) -/
def AESKeyWrapWithPad_02.part22 : String := "   END"

/-- All of it. -/
def AESKeyWrapWithPad_02 : String := "\n\n".intercalate ([AESKeyWrapWithPad_02.part1, AESKeyWrapWithPad_02.part2, AESKeyWrapWithPad_02.part3, AESKeyWrapWithPad_02.part4, AESKeyWrapWithPad_02.part5, AESKeyWrapWithPad_02.part6, AESKeyWrapWithPad_02.part7, AESKeyWrapWithPad_02.part8, AESKeyWrapWithPad_02.part9, AESKeyWrapWithPad_02.part10, AESKeyWrapWithPad_02.part11, AESKeyWrapWithPad_02.part12, AESKeyWrapWithPad_02.part13, AESKeyWrapWithPad_02.part14, AESKeyWrapWithPad_02.part15, AESKeyWrapWithPad_02.part16, AESKeyWrapWithPad_02.part17, AESKeyWrapWithPad_02.part18, AESKeyWrapWithPad_02.part19, AESKeyWrapWithPad_02.part20, AESKeyWrapWithPad_02.part21, AESKeyWrapWithPad_02.part22])

end Crypto.Modules.Rfc5649
