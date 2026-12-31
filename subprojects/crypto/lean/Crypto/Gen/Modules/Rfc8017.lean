/-!
# The modules of RFC 8017

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc8017

/-- (RFC 8017, appendix C) -/
def PKCS_1.part1 : String := "   PKCS-1 {
       iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-1(1)
       modules(0) pkcs-1(1)
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::="

/-- (RFC 8017, appendix C) -/
def PKCS_1.part3 : String := "   BEGIN"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part4 : String := "   -- EXPORTS ALL
   -- All types and values defined in this module are exported for use
   -- in other ASN.1 modules."

/-- (RFC 8017, appendix C) -/
def PKCS_1.part5 : String := "   IMPORTS"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part6 : String := "   id-sha224, id-sha256, id-sha384, id-sha512, id-sha512-224,
   id-sha512-256
       FROM NIST-SHA2 {
           joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) csor(3) nistalgorithm(4) hashAlgs(2)
       };"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part7 : String := "   -- ============================
   --   Basic object identifiers
   -- ============================"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part8 : String := "   -- The DER encoding of this in hexadecimal is:
   -- (0x)06 08
   --        2A 86 48 86 F7 0D 01 01
   --
   pkcs-1    OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 1
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part9 : String := "   --
   -- When rsaEncryption is used in an AlgorithmIdentifier,"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part10 : String := "   -- the parameters MUST be present and MUST be NULL.
   --
   rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part11 : String := "   --
   -- When id-RSAES-OAEP is used in an AlgorithmIdentifier, the
   -- parameters MUST be present and MUST be RSAES-OAEP-params.
   --
   id-RSAES-OAEP    OBJECT IDENTIFIER ::= { pkcs-1 7 }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part12 : String := "   --
   -- When id-pSpecified is used in an AlgorithmIdentifier, the
   -- parameters MUST be an OCTET STRING.
   --
   id-pSpecified    OBJECT IDENTIFIER ::= { pkcs-1 9 }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part13 : String := "   --
   -- When id-RSASSA-PSS is used in an AlgorithmIdentifier, the
   -- parameters MUST be present and MUST be RSASSA-PSS-params.
   --
   id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part14 : String := "   --
   -- When the following OIDs are used in an AlgorithmIdentifier,
   -- the parameters MUST be present and MUST be NULL.
   --
   md2WithRSAEncryption         OBJECT IDENTIFIER ::= { pkcs-1 2 }
   md5WithRSAEncryption         OBJECT IDENTIFIER ::= { pkcs-1 4 }
   sha1WithRSAEncryption        OBJECT IDENTIFIER ::= { pkcs-1 5 }
   sha224WithRSAEncryption      OBJECT IDENTIFIER ::= { pkcs-1 14 }
   sha256WithRSAEncryption      OBJECT IDENTIFIER ::= { pkcs-1 11 }
   sha384WithRSAEncryption      OBJECT IDENTIFIER ::= { pkcs-1 12 }
   sha512WithRSAEncryption      OBJECT IDENTIFIER ::= { pkcs-1 13 }
   sha512-224WithRSAEncryption  OBJECT IDENTIFIER ::= { pkcs-1 15 }
   sha512-256WithRSAEncryption  OBJECT IDENTIFIER ::= { pkcs-1 16 }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part15 : String := "   --
   -- This OID really belongs in a module with the secsig OIDs.
   --
   id-sha1    OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) oiw(14) secsig(3) algorithms(2)
       26
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part16 : String := "   --
   -- OIDs for MD2 and MD5, allowed only in EMSA-PKCS1-v1_5.
   --
   id-md2 OBJECT IDENTIFIER ::= {"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part17 : String := "       iso(1) member-body(2) us(840) rsadsi(113549) digestAlgorithm(2) 2
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part18 : String := "   id-md5 OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) rsadsi(113549) digestAlgorithm(2) 5
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part19 : String := "   --
   -- When id-mgf1 is used in an AlgorithmIdentifier, the parameters
   -- MUST be present and MUST be a HashAlgorithm, for example, sha1.
   --
   id-mgf1    OBJECT IDENTIFIER ::= { pkcs-1 8 }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part20 : String := "   -- ================
   --   Useful types
   -- ================"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part21 : String := "   ALGORITHM-IDENTIFIER ::= CLASS {
       &id    OBJECT IDENTIFIER  UNIQUE,
       &Type  OPTIONAL
   }
       WITH SYNTAX { OID &id [PARAMETERS &Type] }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part22 : String := "   -- Note: the parameter InfoObjectSet in the following definitions
   -- allows a distinct information object set to be specified for sets
   -- of algorithms such as:
   -- DigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
   --     { OID id-md2  PARAMETERS NULL }|
   --     { OID id-md5  PARAMETERS NULL }|
   --     { OID id-sha1 PARAMETERS NULL }
   -- }
   --"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part23 : String := "   AlgorithmIdentifier { ALGORITHM-IDENTIFIER:InfoObjectSet } ::=
       SEQUENCE {
         algorithm
             ALGORITHM-IDENTIFIER.&id({InfoObjectSet}),
         parameters
             ALGORITHM-IDENTIFIER.&Type({InfoObjectSet}{@.algorithm})
               OPTIONAL
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part24 : String := "   -- ==============
   --   Algorithms
   -- =============="

/-- (RFC 8017, appendix C) -/
def PKCS_1.part25 : String := "   --
   -- Allowed EME-OAEP and EMSA-PSS digest algorithms."

/-- (RFC 8017, appendix C) -/
def PKCS_1.part26 : String := "   --
   OAEP-PSSDigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
       { OID id-sha1       PARAMETERS NULL }|
       { OID id-sha224     PARAMETERS NULL }|
       { OID id-sha256     PARAMETERS NULL }|
       { OID id-sha384     PARAMETERS NULL }|
       { OID id-sha512     PARAMETERS NULL }|
       { OID id-sha512-224 PARAMETERS NULL }|
       { OID id-sha512-256 PARAMETERS NULL },
       ...  -- Allows for future expansion --
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part27 : String := "   --
   -- Allowed EMSA-PKCS1-v1_5 digest algorithms.
   --
   PKCS1-v1-5DigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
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

/-- (RFC 8017, appendix C) -/
def PKCS_1.part28 : String := "   -- When id-md2 and id-md5 are used in an AlgorithmIdentifier, the
   -- parameters field shall have a value of type NULL."

/-- (RFC 8017, appendix C) -/
def PKCS_1.part29 : String := "   -- When id-sha1, id-sha224, id-sha256, id-sha384, id-sha512,
   -- id-sha512-224, and id-sha512-256 are used in an
   -- AlgorithmIdentifier, the parameters (which are optional) SHOULD be
   -- omitted, but if present, they SHALL have a value of type NULL.
   -- However, implementations MUST accept AlgorithmIdentifier values
   -- both without parameters and with NULL parameters."

/-- (RFC 8017, appendix C) -/
def PKCS_1.part30 : String := "   -- Exception: When formatting the DigestInfoValue in EMSA-PKCS1-v1_5
   -- (see Section 9.2), the parameters field associated with id-sha1,
   -- id-sha224, id-sha256, id-sha384, id-sha512, id-sha512-224, and
   -- id-sha512-256 SHALL have a value of type NULL.  This is to
   -- maintain compatibility with existing implementations and with the
   -- numeric information values already published for EMSA-PKCS1-v1_5,
   -- which are also reflected in IEEE 1363a."

/-- (RFC 8017, appendix C) -/
def PKCS_1.part31 : String := "   sha1    HashAlgorithm ::= {
       algorithm   id-sha1,
       parameters  SHA1Parameters : NULL"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part32 : String := "   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part33 : String := "   HashAlgorithm ::= AlgorithmIdentifier { {OAEP-PSSDigestAlgorithms} }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part34 : String := "   SHA1Parameters ::= NULL"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part35 : String := "   --
   -- Allowed mask generation function algorithms.
   -- If the identifier is id-mgf1, the parameters are a HashAlgorithm.
   --
   PKCS1MGFAlgorithms    ALGORITHM-IDENTIFIER ::= {
       { OID id-mgf1 PARAMETERS HashAlgorithm },
       ...  -- Allows for future expansion --
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part36 : String := "   --
   -- Default AlgorithmIdentifier for id-RSAES-OAEP.maskGenAlgorithm and
   -- id-RSASSA-PSS.maskGenAlgorithm.
   --
   mgf1SHA1    MaskGenAlgorithm ::= {
       algorithm   id-mgf1,
       parameters  HashAlgorithm : sha1
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part37 : String := "   MaskGenAlgorithm ::= AlgorithmIdentifier { {PKCS1MGFAlgorithms} }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part38 : String := "   --
   -- Allowed algorithms for pSourceAlgorithm.
   --
   PKCS1PSourceAlgorithms    ALGORITHM-IDENTIFIER ::= {
       { OID id-pSpecified PARAMETERS EncodingParameters },
       ...  -- Allows for future expansion --
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part39 : String := "   EncodingParameters ::= OCTET STRING(SIZE(0..MAX))"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part40 : String := "   --
   -- This identifier means that the label L is an empty string, so the
   -- digest of the empty string appears in the RSA block before
   -- masking.
   --"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part41 : String := "   pSpecifiedEmpty    PSourceAlgorithm ::= {
       algorithm   id-pSpecified,
       parameters  EncodingParameters : emptyString
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part42 : String := "   PSourceAlgorithm ::= AlgorithmIdentifier { {PKCS1PSourceAlgorithms} }
   emptyString    EncodingParameters ::= ''H"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part43 : String := "   --
   -- Type identifier definitions for the PKCS #1 OIDs.
   --
   PKCS1Algorithms    ALGORITHM-IDENTIFIER ::= {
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

/-- (RFC 8017, appendix C) -/
def PKCS_1.part44 : String := "   -- ===================
   --   Main structures
   -- ==================="

/-- (RFC 8017, appendix C) -/
def PKCS_1.part45 : String := "   RSAPublicKey ::= SEQUENCE {
       modulus           INTEGER,  -- n
       publicExponent    INTEGER   -- e
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part46 : String := "   --
   -- Representation of RSA private key with information for the CRT
   -- algorithm.
   --
   RSAPrivateKey ::= SEQUENCE {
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
   }
   Version ::= INTEGER { two-prime(0), multi(1) }
       (CONSTRAINED BY
         {-- version MUST
    --be multi if otherPrimeInfos present --})"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part47 : String := "   OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part48 : String := "   OtherPrimeInfo ::= SEQUENCE {
       prime             INTEGER,  -- ri
       exponent          INTEGER,  -- di
       coefficient       INTEGER   -- ti
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part49 : String := "   --
   -- AlgorithmIdentifier.parameters for id-RSAES-OAEP.
   -- Note that the tags in this Sequence are explicit.
   --
   RSAES-OAEP-params ::= SEQUENCE {
       hashAlgorithm      [0] HashAlgorithm     DEFAULT sha1,
       maskGenAlgorithm   [1] MaskGenAlgorithm  DEFAULT mgf1SHA1,
       pSourceAlgorithm   [2] PSourceAlgorithm  DEFAULT pSpecifiedEmpty
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part50 : String := "   --
   -- Identifier for default RSAES-OAEP algorithm identifier.
   -- The DER encoding of this is in hexadecimal:
   -- (0x)30 0D
   --        06 09
   --           2A 86 48 86 F7 0D 01 01 07
   --        30 00
   -- Notice that the DER encoding of default values is \"empty\".
   --"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part51 : String := "   rSAES-OAEP-Default-Identifier    RSAES-AlgorithmIdentifier ::= {
       algorithm   id-RSAES-OAEP,
       parameters  RSAES-OAEP-params : {
           hashAlgorithm       sha1,
           maskGenAlgorithm    mgf1SHA1,
           pSourceAlgorithm    pSpecifiedEmpty
       }
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part52 : String := "   RSAES-AlgorithmIdentifier ::= AlgorithmIdentifier {
       {PKCS1Algorithms}
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part53 : String := "   --"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part54 : String := "   -- AlgorithmIdentifier.parameters for id-RSASSA-PSS.
   -- Note that the tags in this Sequence are explicit.
   --
   RSASSA-PSS-params ::= SEQUENCE {
       hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
       maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
       saltLength         [2] INTEGER            DEFAULT 20,
       trailerField       [3] TrailerField       DEFAULT trailerFieldBC
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part55 : String := "   TrailerField ::= INTEGER { trailerFieldBC(1) }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part56 : String := "   --
   -- Identifier for default RSASSA-PSS algorithm identifier
   -- The DER encoding of this is in hexadecimal:
   -- (0x)30 0D
   --        06 09
   --           2A 86 48 86 F7 0D 01 01 0A
   --        30 00
   -- Notice that the DER encoding of default values is \"empty\".
   --
   rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
       algorithm   id-RSASSA-PSS,
       parameters  RSASSA-PSS-params : {
           hashAlgorithm       sha1,
           maskGenAlgorithm    mgf1SHA1,
           saltLength          20,
           trailerField        trailerFieldBC
       }
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part57 : String := "   RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
       {PKCS1Algorithms}
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part58 : String := "   --
   -- Syntax for the EMSA-PKCS1-v1_5 hash identifier.
   --
   DigestInfo ::= SEQUENCE {
       digestAlgorithm DigestAlgorithm,
       digest OCTET STRING
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part59 : String := "   DigestAlgorithm ::= AlgorithmIdentifier {
       {PKCS1-v1-5DigestAlgorithms}
   }"

/-- (RFC 8017, appendix C) -/
def PKCS_1.part60 : String := "   END"

/-- All of it. -/
def PKCS_1 : String := "\n\n".intercalate ([PKCS_1.part1, PKCS_1.part2, PKCS_1.part3, PKCS_1.part4, PKCS_1.part5, PKCS_1.part6, PKCS_1.part7, PKCS_1.part8, PKCS_1.part9, PKCS_1.part10, PKCS_1.part11, PKCS_1.part12, PKCS_1.part13, PKCS_1.part14, PKCS_1.part15, PKCS_1.part16, PKCS_1.part17, PKCS_1.part18, PKCS_1.part19, PKCS_1.part20, PKCS_1.part21, PKCS_1.part22, PKCS_1.part23, PKCS_1.part24, PKCS_1.part25, PKCS_1.part26, PKCS_1.part27, PKCS_1.part28, PKCS_1.part29, PKCS_1.part30, PKCS_1.part31, PKCS_1.part32, PKCS_1.part33, PKCS_1.part34, PKCS_1.part35, PKCS_1.part36, PKCS_1.part37, PKCS_1.part38, PKCS_1.part39, PKCS_1.part40, PKCS_1.part41, PKCS_1.part42, PKCS_1.part43, PKCS_1.part44, PKCS_1.part45, PKCS_1.part46, PKCS_1.part47, PKCS_1.part48, PKCS_1.part49, PKCS_1.part50] ++
  [PKCS_1.part51, PKCS_1.part52, PKCS_1.part53, PKCS_1.part54, PKCS_1.part55, PKCS_1.part56, PKCS_1.part57, PKCS_1.part58, PKCS_1.part59, PKCS_1.part60])

end Crypto.Modules.Rfc8017
