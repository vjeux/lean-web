/-!
# What RFC 8017 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc8017

/-- (see RFC 8017, 9.2) -/
def section_9_2 : String := "               DigestInfo ::= SEQUENCE {
                   digestAlgorithm AlgorithmIdentifier,
                   digest OCTET STRING
               }"

/-- (RFC 8017, A.1) -/
def section_A_1 : String := "      rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }"

/-- (RFC 8017, A.1.1) -/
def section_A_1_1 : String := "         RSAPublicKey ::= SEQUENCE {
             modulus           INTEGER,  -- n
             publicExponent    INTEGER   -- e
         }"

/-- (RFC 8017, A.1.2) -/
def section_A_1_2 : String := "         RSAPrivateKey ::= SEQUENCE {
             version           Version,
             modulus           INTEGER,  -- n
             publicExponent    INTEGER,  -- e
             privateExponent   INTEGER,  -- d
             prime1            INTEGER,  -- p
             prime2            INTEGER,  -- q
             exponent1         INTEGER,  -- d mod (p-1)
             exponent2         INTEGER,  -- d mod (q-1)
             coefficient       INTEGER,  -- (inverse of q) mod p
             otherPrimeInfos   OtherPrimeInfos OPTIONAL
         }"

/-- (RFC 8017, A.1.2) -/
def section_A_1_2'1 : String := "            Version ::= INTEGER { two-prime(0), multi(1) }
               (CONSTRAINED BY
               {-- version must be multi if otherPrimeInfos present --})"

/-- (RFC 8017, A.1.2) -/
def section_A_1_2'2.part1 : String := "            OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo"

/-- (RFC 8017, A.1.2) -/
def section_A_1_2'2.part2 : String := "            OtherPrimeInfo ::= SEQUENCE {
                prime             INTEGER,  -- ri
                exponent          INTEGER,  -- di
                coefficient       INTEGER   -- ti
            }"

/-- All of it. -/
def section_A_1_2'2 : String := "\n\n".intercalate ([section_A_1_2'2.part1, section_A_1_2'2.part2])

/-- (RFC 8017, A.2) -/
def section_A_2 : String := "   PKCS1Algorithms    ALGORITHM-IDENTIFIER ::= {
       { OID rsaEncryption                PARAMETERS NULL } |
       { OID md2WithRSAEncryption         PARAMETERS NULL } |
       { OID md5WithRSAEncryption         PARAMETERS NULL } |
       { OID sha1WithRSAEncryption        PARAMETERS NULL } |
       { OID sha224WithRSAEncryption      PARAMETERS NULL } |
       { OID sha256WithRSAEncryption      PARAMETERS NULL } |
       { OID sha384WithRSAEncryption      PARAMETERS NULL } |
       { OID sha512WithRSAEncryption      PARAMETERS NULL } |
       { OID sha512-224WithRSAEncryption  PARAMETERS NULL } |
       { OID sha512-256WithRSAEncryption  PARAMETERS NULL } |
       { OID id-RSAES-OAEP   PARAMETERS RSAES-OAEP-params } |
       PKCS1PSourceAlgorithms                               |
       { OID id-RSASSA-PSS   PARAMETERS RSASSA-PSS-params },
       ...  -- Allows for future expansion --
   }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1 : String := "       id-RSAES-OAEP    OBJECT IDENTIFIER ::= { pkcs-1 7 }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'1 : String := "   RSAES-OAEP-params ::= SEQUENCE {
       hashAlgorithm      [0] HashAlgorithm     DEFAULT sha1,
       maskGenAlgorithm   [1] MaskGenAlgorithm  DEFAULT mgf1SHA1,
       pSourceAlgorithm   [2] PSourceAlgorithm  DEFAULT pSpecifiedEmpty
   }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'2.part1 : String := "       HashAlgorithm ::= AlgorithmIdentifier {
          {OAEP-PSSDigestAlgorithms}
       }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'2.part2 : String := "       OAEP-PSSDigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
           { OID id-sha1       PARAMETERS NULL }|
           { OID id-sha224     PARAMETERS NULL }|
           { OID id-sha256     PARAMETERS NULL }|
           { OID id-sha384     PARAMETERS NULL }|
           { OID id-sha512     PARAMETERS NULL }|
           { OID id-sha512-224 PARAMETERS NULL }|
           { OID id-sha512-256 PARAMETERS NULL },
           ...  -- Allows for future expansion --
       }"

/-- All of it. -/
def section_A_2_1'2 : String := "\n\n".intercalate ([section_A_2_1'2.part1, section_A_2_1'2.part2])

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'3.part1 : String := "       sha1    HashAlgorithm ::= {
           algorithm   id-sha1,
           parameters  SHA1Parameters : NULL
       }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'3.part2 : String := "       SHA1Parameters ::= NULL"

/-- All of it. -/
def section_A_2_1'3 : String := "\n\n".intercalate ([section_A_2_1'3.part1, section_A_2_1'3.part2])

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'4.part1 : String := "       MaskGenAlgorithm ::= AlgorithmIdentifier { {PKCS1MGFAlgorithms} }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'4.part2 : String := "       PKCS1MGFAlgorithms    ALGORITHM-IDENTIFIER ::= {
           { OID id-mgf1 PARAMETERS HashAlgorithm },
           ...  -- Allows for future expansion --
       }"

/-- All of it. -/
def section_A_2_1'4 : String := "\n\n".intercalate ([section_A_2_1'4.part1, section_A_2_1'4.part2])

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'5 : String := "       mgf1SHA1    MaskGenAlgorithm ::= {
           algorithm   id-mgf1,
           parameters  HashAlgorithm : sha1
       }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'6.part1 : String := "       PSourceAlgorithm ::= AlgorithmIdentifier {
          {PKCS1PSourceAlgorithms}
       }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'6.part2 : String := "       PKCS1PSourceAlgorithms    ALGORITHM-IDENTIFIER ::= {
           { OID id-pSpecified PARAMETERS EncodingParameters },
           ...  -- Allows for future expansion --
       }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'6.part3 : String := "       id-pSpecified    OBJECT IDENTIFIER ::= { pkcs-1 9 }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'6.part4 : String := "       EncodingParameters ::= OCTET STRING(SIZE(0..MAX))"

/-- All of it. -/
def section_A_2_1'6 : String := "\n\n".intercalate ([section_A_2_1'6.part1, section_A_2_1'6.part2, section_A_2_1'6.part3, section_A_2_1'6.part4])

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'7.part1 : String := "       pSpecifiedEmpty    PSourceAlgorithm ::= {
           algorithm   id-pSpecified,
           parameters  EncodingParameters : emptyString
       }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'7.part2 : String := "       emptyString    EncodingParameters ::= ''H"

/-- All of it. -/
def section_A_2_1'7 : String := "\n\n".intercalate ([section_A_2_1'7.part1, section_A_2_1'7.part2])

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'8.part1 : String := "       rSAES-OAEP-Default-Identifier    RSAES-AlgorithmIdentifier ::= {
           algorithm   id-RSAES-OAEP,
           parameters  RSAES-OAEP-params : {
               hashAlgorithm       sha1,
               maskGenAlgorithm    mgf1SHA1,
               pSourceAlgorithm    pSpecifiedEmpty
           }
       }"

/-- (RFC 8017, A.2.1) -/
def section_A_2_1'8.part2 : String := "       RSAES-AlgorithmIdentifier ::= AlgorithmIdentifier  {
           {PKCS1Algorithms}
       }"

/-- All of it. -/
def section_A_2_1'8 : String := "\n\n".intercalate ([section_A_2_1'8.part1, section_A_2_1'8.part2])

/-- (RFC 8017, A.2.2) -/
def section_A_2_2 : String := "       rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }"

/-- (RFC 8017, A.2.3) -/
def section_A_2_3 : String := "       id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }"

/-- (RFC 8017, A.2.3) -/
def section_A_2_3'1 : String := "   RSASSA-PSS-params ::= SEQUENCE {
       hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
       maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
       saltLength         [2] INTEGER            DEFAULT 20,
       trailerField       [3] TrailerField       DEFAULT trailerFieldBC
   }"

/-- (RFC 8017, A.2.3) -/
def section_A_2_3'2 : String := "       TrailerField ::= INTEGER { trailerFieldBC(1) }"

/-- (RFC 8017, A.2.3) -/
def section_A_2_3'3.part1 : String := "       rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
           algorithm   id-RSASSA-PSS,
           parameters  RSASSA-PSS-params : {
               hashAlgorithm       sha1,
               maskGenAlgorithm    mgf1SHA1,
               saltLength          20,
               trailerField        trailerFieldBC
           }
       }"

/-- (RFC 8017, A.2.3) -/
def section_A_2_3'3.part2 : String := "       RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
           {PKCS1Algorithms}
       }"

/-- All of it. -/
def section_A_2_3'3 : String := "\n\n".intercalate ([section_A_2_3'3.part1, section_A_2_3'3.part2])

/-- (see RFC 8017, A.2.4, erratum 5154) -/
def section_A_2_4 : String := "md2WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 2}
md5WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 4}
sha1WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 5}
sha224WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 14}
sha256WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 11}
sha384WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 12}
sha512WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 13}
sha512-224WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 15}
sha512-256WithRSAEncryption OBJECT IDENTIFIER ::= {pkcs-1 16}"

/-- (see RFC 8017, A.2.4, erratum 5154) -/
def section_A_2_4'1 : String := "       DigestInfo ::= SEQUENCE {
           digestAlgorithm DigestAlgorithm,
           digest OCTET STRING
       }"

/-- (see RFC 8017, A.2.4, erratum 5154) -/
def section_A_2_4'2.part1 : String := "       DigestAlgorithm ::= AlgorithmIdentifier {
          {PKCS1-v1-5DigestAlgorithms}
       }"

/-- (see RFC 8017, A.2.4, erratum 5154) -/
def section_A_2_4'2.part2 : String := "       PKCS1-v1-5DigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
           { OID id-md2        PARAMETERS NULL }|
           { OID id-md5        PARAMETERS NULL }|
           { OID id-sha1       PARAMETERS NULL }|
           { OID id-sha224     PARAMETERS NULL }|
           { OID id-sha256     PARAMETERS NULL }|
           { OID id-sha384     PARAMETERS NULL }|
           { OID id-sha512     PARAMETERS NULL }|
           { OID id-sha512-224 PARAMETERS NULL }|
           { OID id-sha512-256 PARAMETERS NULL }
       }"

/-- All of it. -/
def section_A_2_4'2 : String := "\n\n".intercalate ([section_A_2_4'2.part1, section_A_2_4'2.part2])

/-- (RFC 8017, B.1) -/
def section_B_1.part1 : String := "       id-md2      OBJECT IDENTIFIER ::= {
           iso (1) member-body (2) us (840) rsadsi (113549)
           digestAlgorithm (2) 2
       }"

/-- (RFC 8017, B.1) -/
def section_B_1.part2 : String := "       id-md5      OBJECT IDENTIFIER ::= {
           iso (1) member-body (2) us (840) rsadsi (113549)
           digestAlgorithm (2) 5
       }"

/-- (RFC 8017, B.1) -/
def section_B_1.part3 : String := "       id-sha1    OBJECT IDENTIFIER ::= {
           iso(1) identified-organization(3) oiw(14) secsig(3)
            algorithms(2) 26
       }"

/-- (RFC 8017, B.1) -/
def section_B_1.part4 : String := "       id-sha224    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 4
       }"

/-- (RFC 8017, B.1) -/
def section_B_1.part5 : String := "       id-sha256    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 1
       }"

/-- (RFC 8017, B.1) -/
def section_B_1.part6 : String := "       id-sha384    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 2
       }
       id-sha512    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 3
       }"

/-- (RFC 8017, B.1) -/
def section_B_1.part7 : String := "       id-sha512-224    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 5
       }"

/-- (RFC 8017, B.1) -/
def section_B_1.part8 : String := "       id-sha512-256    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 6
       }"

/-- All of it. -/
def section_B_1 : String := "\n\n".intercalate ([section_B_1.part1, section_B_1.part2, section_B_1.part3, section_B_1.part4, section_B_1.part5, section_B_1.part6, section_B_1.part7, section_B_1.part8])

/-- (see RFC 8017, B.2.1) -/
def section_B_2_1 : String := "      id-mgf1    OBJECT IDENTIFIER ::= { pkcs-1 8 }"

end Crypto.Pieces.Rfc8017
