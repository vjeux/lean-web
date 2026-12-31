/-!
# The modules of RFC 9814

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9814

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part1 : String := "   SLH-DSA-Module-2024
     { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
       id-smime(16) id-mod(0) id-mod-slh-dsa-2024(81) }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::= BEGIN"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part3 : String := "   EXPORTS ALL;"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part4 : String := "   IMPORTS
     PUBLIC-KEY, SIGNATURE-ALGORITHM, SMIME-CAPS
       FROM AlgorithmInformation-2009  -- in [RFC5911]
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-algorithmInformation-02(58) } ;"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part5 : String := "   --
   -- Object Identifiers
   --"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part6 : String := "   nistAlgorithms OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
     country(16) us(840) organization(1) gov(101) csor(3) 4 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part7 : String := "   sigAlgs OBJECT IDENTIFIER ::= { nistAlgorithms 3 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part8 : String := "   id-slh-dsa-sha2-128s OBJECT IDENTIFIER ::= { sigAlgs 20 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part9 : String := "   id-slh-dsa-sha2-128f OBJECT IDENTIFIER ::= { sigAlgs 21 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part10 : String := "   id-slh-dsa-sha2-192s OBJECT IDENTIFIER ::= { sigAlgs 22 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part11 : String := "   id-slh-dsa-sha2-192f OBJECT IDENTIFIER ::= { sigAlgs 23 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part12 : String := "   id-slh-dsa-sha2-256s OBJECT IDENTIFIER ::= { sigAlgs 24 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part13 : String := "   id-slh-dsa-sha2-256f OBJECT IDENTIFIER ::= { sigAlgs 25 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part14 : String := "   id-slh-dsa-shake-128s OBJECT IDENTIFIER ::= { sigAlgs 26 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part15 : String := "   id-slh-dsa-shake-128f OBJECT IDENTIFIER ::= { sigAlgs 27 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part16 : String := "   id-slh-dsa-shake-192s OBJECT IDENTIFIER ::= { sigAlgs 28 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part17 : String := "   id-slh-dsa-shake-192f OBJECT IDENTIFIER ::= { sigAlgs 29 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part18 : String := "   id-slh-dsa-shake-256s OBJECT IDENTIFIER ::= { sigAlgs 30 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part19 : String := "   id-slh-dsa-shake-256f OBJECT IDENTIFIER ::= { sigAlgs 31 }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part20 : String := "   --
   -- Signature Algorithm, Public Key, and Private Key
   --"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part21 : String := "   sa-slh-dsa-sha2-128s SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-sha2-128s
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-sha2-128s }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-sha2-128s } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part22 : String := "   sa-slh-dsa-sha2-128f SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-sha2-128f
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-sha2-128f }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-sha2-128f } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part23 : String := "   sa-slh-dsa-sha2-192s SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-sha2-192s
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-sha2-192s }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-sha2-192s } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part24 : String := "   sa-slh-dsa-sha2-192f SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-sha2-192f
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-sha2-192f }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-sha2-192f } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part25 : String := "   sa-slh-dsa-sha2-256s SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-sha2-256s
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-sha2-256s }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-sha2-256s } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part26 : String := "   sa-slh-dsa-sha2-256f SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-sha2-256f
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-sha2-256f }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-sha2-256f } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part27 : String := "   sa-slh-dsa-shake-128s SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-shake-128s
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-shake-128s }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-shake-128s } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part28 : String := "   sa-slh-dsa-shake-128f SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-shake-128f
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-shake-128f }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-shake-128f } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part29 : String := "   sa-slh-dsa-shake-192s SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-shake-192s
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-shake-192s }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-shake-192s } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part30 : String := "   sa-slh-dsa-shake-192f SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-shake-192f
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-shake-192f }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-shake-192f } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part31 : String := "   sa-slh-dsa-shake-256s SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-shake-256s
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-shake-256s }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-shake-256s } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part32 : String := "   sa-slh-dsa-shake-256f SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-slh-dsa-shake-256f
       PARAMS ARE absent
       PUBLIC-KEYS { pk-slh-dsa-shake-256f }
       SMIME-CAPS { IDENTIFIED BY id-slh-dsa-shake-256f } }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part33 : String := "   pk-slh-dsa-sha2-128s PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-sha2-128s
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part34 : String := "   pk-slh-dsa-sha2-128f PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-sha2-128f
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part35 : String := "   pk-slh-dsa-sha2-192s PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-sha2-192s
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part36 : String := "   pk-slh-dsa-sha2-192f PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-sha2-192f
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part37 : String := "   pk-slh-dsa-sha2-256s PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-sha2-256s
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part38 : String := "   pk-slh-dsa-sha2-256f PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-sha2-256f
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part39 : String := "   pk-slh-dsa-shake-128s PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-shake-128s
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part40 : String := "   pk-slh-dsa-shake-128f PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-shake-128f
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part41 : String := "   pk-slh-dsa-shake-192s PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-shake-192s
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part42 : String := "   pk-slh-dsa-shake-192f PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-shake-192f
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part43 : String := "   pk-slh-dsa-shake-256s PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-shake-256s
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part44 : String := "   pk-slh-dsa-shake-256f PUBLIC-KEY ::= {
       IDENTIFIER id-slh-dsa-shake-256f
       -- KEY no ASN.1 wrapping --
       CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
       -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part45 : String := "   SLH-DSA-PublicKey ::= OCTET STRING (SIZE (32 | 48 | 64))"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part46 : String := "   SLH-DSA-PrivateKey ::= OCTET STRING (SIZE (64 | 96 | 128))"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part47 : String := "   --
   -- Expand the signature algorithm set used by CMS [RFC5911]
   --"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part48 : String := "   SignatureAlgorithmSet SIGNATURE-ALGORITHM ::=
       { sa-slh-dsa-sha2-128s |
         sa-slh-dsa-sha2-128f |
         sa-slh-dsa-sha2-192s |
         sa-slh-dsa-sha2-192f |
         sa-slh-dsa-sha2-256s |
         sa-slh-dsa-sha2-256f |
         sa-slh-dsa-shake-128s |
         sa-slh-dsa-shake-128f |
         sa-slh-dsa-shake-192s |
         sa-slh-dsa-shake-192f |
         sa-slh-dsa-shake-256s |
         sa-slh-dsa-shake-256f,
         ... }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part49 : String := "   --
   -- Expand the S/MIME capabilities set used by CMS [RFC5911]
   --"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part50 : String := "   SMimeCaps SMIME-CAPS ::=
       { sa-slh-dsa-sha2-128s.&smimeCaps |
         sa-slh-dsa-sha2-128f.&smimeCaps |
         sa-slh-dsa-sha2-192s.&smimeCaps |
         sa-slh-dsa-sha2-192f.&smimeCaps |
         sa-slh-dsa-sha2-256s.&smimeCaps |
         sa-slh-dsa-sha2-256f.&smimeCaps |
         sa-slh-dsa-shake-128s.&smimeCaps |
         sa-slh-dsa-shake-128f.&smimeCaps |
         sa-slh-dsa-shake-192s.&smimeCaps |
         sa-slh-dsa-shake-192f.&smimeCaps |
         sa-slh-dsa-shake-256s.&smimeCaps |
         sa-slh-dsa-shake-256f.&smimeCaps,
         ... }"

/-- (RFC 9814, appendix A) -/
def SLH_DSA_Module_2024.part51 : String := "   END"

/-- All of it. -/
def SLH_DSA_Module_2024 : String := "\n\n".intercalate ([SLH_DSA_Module_2024.part1, SLH_DSA_Module_2024.part2, SLH_DSA_Module_2024.part3, SLH_DSA_Module_2024.part4, SLH_DSA_Module_2024.part5, SLH_DSA_Module_2024.part6, SLH_DSA_Module_2024.part7, SLH_DSA_Module_2024.part8, SLH_DSA_Module_2024.part9, SLH_DSA_Module_2024.part10, SLH_DSA_Module_2024.part11, SLH_DSA_Module_2024.part12, SLH_DSA_Module_2024.part13, SLH_DSA_Module_2024.part14, SLH_DSA_Module_2024.part15, SLH_DSA_Module_2024.part16, SLH_DSA_Module_2024.part17, SLH_DSA_Module_2024.part18, SLH_DSA_Module_2024.part19, SLH_DSA_Module_2024.part20, SLH_DSA_Module_2024.part21, SLH_DSA_Module_2024.part22, SLH_DSA_Module_2024.part23, SLH_DSA_Module_2024.part24, SLH_DSA_Module_2024.part25, SLH_DSA_Module_2024.part26, SLH_DSA_Module_2024.part27, SLH_DSA_Module_2024.part28, SLH_DSA_Module_2024.part29, SLH_DSA_Module_2024.part30, SLH_DSA_Module_2024.part31, SLH_DSA_Module_2024.part32, SLH_DSA_Module_2024.part33, SLH_DSA_Module_2024.part34, SLH_DSA_Module_2024.part35, SLH_DSA_Module_2024.part36, SLH_DSA_Module_2024.part37, SLH_DSA_Module_2024.part38, SLH_DSA_Module_2024.part39, SLH_DSA_Module_2024.part40, SLH_DSA_Module_2024.part41, SLH_DSA_Module_2024.part42, SLH_DSA_Module_2024.part43, SLH_DSA_Module_2024.part44, SLH_DSA_Module_2024.part45, SLH_DSA_Module_2024.part46, SLH_DSA_Module_2024.part47, SLH_DSA_Module_2024.part48, SLH_DSA_Module_2024.part49, SLH_DSA_Module_2024.part50] ++
  [SLH_DSA_Module_2024.part51])

end Crypto.Modules.Rfc9814
