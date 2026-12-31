/-!
# The modules of RFC 8410

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc8410

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part1 : String := "   Safecurves-pkix-18
   { iso(1) identified-organization(3) dod(6) internet(1)
     security(5) mechanisms(5) pkix(7) id-mod(0)
     id-mod-safecurves-pkix(93) }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::=
   BEGIN"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part3 : String := "   IMPORTS
     SIGNATURE-ALGORITHM, KEY-AGREE, PUBLIC-KEY, KEY-WRAP,
     KeyUsage, AlgorithmIdentifier
     FROM AlgorithmInformation-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0)
       id-mod-algorithmInformation-02(58)}"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part4 : String := "     mda-sha512
     FROM PKIX1-PSS-OAEP-Algorithms-2009
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-pkix1-rsa-pkalgs-02(54) }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part5 : String := "     kwa-aes128-wrap, kwa-aes256-wrap
     FROM CMSAesRsaesOaep-2009
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
         smime(16) modules(0) id-mod-cms-aes-02(38) }
     ;"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part6 : String := "   id-edwards-curve-algs OBJECT IDENTIFIER ::= { 1 3 101 }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part7 : String := "   id-X25519        OBJECT IDENTIFIER ::= { id-edwards-curve-algs 110 }
   id-X448          OBJECT IDENTIFIER ::= { id-edwards-curve-algs 111 }
   id-Ed25519       OBJECT IDENTIFIER ::= { id-edwards-curve-algs 112 }
   id-Ed448         OBJECT IDENTIFIER ::= { id-edwards-curve-algs 113 }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part8 : String := "    sa-Ed25519 SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-Ed25519
        PARAMS ARE absent
        PUBLIC-KEYS {pk-Ed25519}
        SMIME-CAPS { IDENTIFIED BY id-Ed25519 }
    }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part9 : String := "    pk-Ed25519 PUBLIC-KEY ::= {
        IDENTIFIER id-Ed25519
        -- KEY no ASN.1 wrapping --
        PARAMS ARE absent
        CERT-KEY-USAGE {digitalSignature, nonRepudiation,
                        keyCertSign, cRLSign}
        PRIVATE-KEY CurvePrivateKey
    }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part10 : String := "   sa-Ed448 SIGNATURE-ALGORITHM ::= {
      IDENTIFIER id-Ed448
       PARAMS ARE absent
       PUBLIC-KEYS {pk-Ed448}
       SMIME-CAPS { IDENTIFIED BY id-Ed448 }
   }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part11 : String := "   pk-Ed448 PUBLIC-KEY ::= {
       IDENTIFIER id-Ed448
       -- KEY no ASN.1 wrapping --
       PARAMS ARE absent
       CERT-KEY-USAGE {digitalSignature, nonRepudiation,
                       keyCertSign, cRLSign}
       PRIVATE-KEY CurvePrivateKey
   }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part12 : String := "    kaa-X25519 KEY-AGREE ::= {
        IDENTIFIER id-X25519
        PARAMS ARE absent
        PUBLIC-KEYS {pk-X25519}
        UKM -- TYPE no ASN.1 wrapping -- ARE preferredPresent
        SMIME-CAPS {
           TYPE AlgorithmIdentifier{KEY-WRAP, {KeyWrapAlgorithms}}
           IDENTIFIED BY id-X25519 }
    }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part13 : String := "    pk-X25519 PUBLIC-KEY ::= {
        IDENTIFIER id-X25519
        -- KEY no ASN.1 wrapping --
        PARAMS ARE absent
        CERT-KEY-USAGE { keyAgreement }
        PRIVATE-KEY CurvePrivateKey
    }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part14 : String := "    KeyWrapAlgorithms KEY-WRAP ::= {
        kwa-aes128-wrap | kwa-aes256-wrap,
        ...
    }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part15 : String := "    kaa-X448 KEY-AGREE ::= {
        IDENTIFIER id-X448
        PARAMS ARE absent
        PUBLIC-KEYS {pk-X448}
        UKM -- TYPE no ASN.1 wrapping  -- ARE preferredPresent
        SMIME-CAPS {
           TYPE AlgorithmIdentifier{KEY-WRAP, {KeyWrapAlgorithms}}
           IDENTIFIED BY id-X448 }
    }
    pk-X448 PUBLIC-KEY ::= {
        IDENTIFIER id-X448
        -- KEY no ASN.1 wrapping --
        PARAMS ARE absent
        CERT-KEY-USAGE { keyAgreement }
        PRIVATE-KEY CurvePrivateKey
    }"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part16 : String := "   CurvePrivateKey ::= OCTET STRING"

/-- (RFC 8410, 9, erratum 7384) -/
def Safecurves_pkix_18.part17 : String := "   END"

/-- All of it. -/
def Safecurves_pkix_18 : String := "\n\n".intercalate ([Safecurves_pkix_18.part1, Safecurves_pkix_18.part2, Safecurves_pkix_18.part3, Safecurves_pkix_18.part4, Safecurves_pkix_18.part5, Safecurves_pkix_18.part6, Safecurves_pkix_18.part7, Safecurves_pkix_18.part8, Safecurves_pkix_18.part9, Safecurves_pkix_18.part10, Safecurves_pkix_18.part11, Safecurves_pkix_18.part12, Safecurves_pkix_18.part13, Safecurves_pkix_18.part14, Safecurves_pkix_18.part15, Safecurves_pkix_18.part16, Safecurves_pkix_18.part17])

end Crypto.Modules.Rfc8410
