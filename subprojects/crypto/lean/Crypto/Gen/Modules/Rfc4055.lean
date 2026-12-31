/-!
# The modules of RFC 4055

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc4055

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part1 : String := "   PKIX1-PSS-OAEP-Algorithms
        { iso(1) identified-organization(3) dod(6)
          internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
          id-mod-pkix1-rsa-pkalgs(33) }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part2 : String := "      DEFINITIONS EXPLICIT TAGS ::= BEGIN"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part3 : String := "      -- EXPORTS All;"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part4 : String := "      IMPORTS"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part5 : String := "        AlgorithmIdentifier
            FROM PKIX1Explicit88 -- Found in [PROFILE]
            { iso(1) identified-organization(3) dod(6) internet(1)
              security(5) mechanisms(5) pkix(7) id-mod(0)
              id-pkix1-explicit(18) } ;"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part6 : String := "      -- ============================
      --   Basic object identifiers
      -- ============================"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part7 : String := "      pkcs-1  OBJECT IDENTIFIER  ::=  { iso(1) member-body(2)
                              us(840) rsadsi(113549) pkcs(1) 1 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part8 : String := "      -- When rsaEncryption is used in an AlgorithmIdentifier the
      -- parameters MUST be present and MUST be NULL."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part9 : String := "      rsaEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 1 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part10 : String := "      -- When id-RSAES-OAEP is used in an AlgorithmIdentifier,
      -- and the parameters field is present, it MUST be
      -- RSAES-OAEP-params"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part11 : String := "      id-RSAES-OAEP  OBJECT IDENTIFIER  ::=  { pkcs-1 7 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part12 : String := "      -- When id-pSpecified is used in an AlgorithmIdentifier the
      -- parameters MUST be an OCTET STRING."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part13 : String := "      id-pSpecified  OBJECT IDENTIFIER  ::=  { pkcs-1 9 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part14 : String := "      -- When id-RSASSA-PSS is used in an AlgorithmIdentifier, and the
      -- parameters field is present, it MUST be RSASSA-PSS-params."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part15 : String := "      id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part16 : String := "      -- When id-mgf1 is used in an AlgorithmIdentifier the parameters
      -- MUST be present and MUST be a HashAlgorithm."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part17 : String := "      id-mgf1  OBJECT IDENTIFIER  ::=  { pkcs-1 8 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part18 : String := "      -- When the following OIDs are used in an AlgorithmIdentifier, the
      -- parameters MUST be present and MUST be NULL."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part19 : String := "      sha224WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 14 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part20 : String := "      sha256WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 11 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part21 : String := "      sha384WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 12 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part22 : String := "      sha512WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 13 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part23 : String := "      -- When the following OIDs are used in an AlgorithmIdentifier the
      -- parameters SHOULD be absent, but if the parameters are present,
      -- they MUST be NULL."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part24 : String := "      id-sha1  OBJECT IDENTIFIER  ::=  { iso(1)
                           identified-organization(3) oiw(14)
                           secsig(3) algorithms(2) 26 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part25 : String := "      id-sha224  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 4 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part26 : String := "      id-sha256  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 1 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part27 : String := "      id-sha384  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 2 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part28 : String := "      id-sha512  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 3 }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part29 : String := "      -- =============
      --   Constants
      -- ============="

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part30 : String := "      nullOctetString  OCTET STRING (SIZE (0))  ::=  ''H"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part31 : String := "      nullParameters NULL  ::=  NULL"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part32 : String := "      -- =========================
      --   Algorithm Identifiers
      -- ========================="

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part33 : String := "      sha1Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-sha1,
                              parameters nullParameters  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part34 : String := "      sha224Identifier    AlgorithmIdentifier  ::=  {
                              algorithm id-sha224,
                              parameters nullParameters  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part35 : String := "      sha256Identifier    AlgorithmIdentifier  ::=  {
                              algorithm id-sha256,
                              parameters nullParameters  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part36 : String := "      sha384Identifier    AlgorithmIdentifier  ::=  {
                              algorithm id-sha384,
                              parameters nullParameters  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part37 : String := "      sha512Identifier    AlgorithmIdentifier  ::=  {
                              algorithm id-sha512,
                              parameters nullParameters  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part38 : String := "      mgf1SHA1Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-mgf1,
                              parameters sha1Identifier }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part39 : String := "      mgf1SHA224Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-mgf1,
                              parameters sha224Identifier }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part40 : String := "      mgf1SHA256Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-mgf1,
                              parameters sha256Identifier }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part41 : String := "      mgf1SHA384Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-mgf1,
                              parameters sha384Identifier }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part42 : String := "      mgf1SHA512Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-mgf1,
                              parameters sha512Identifier }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part43 : String := "      pSpecifiedEmptyIdentifier  AlgorithmIdentifier  ::=  {
                              algorithm id-pSpecified,
                              parameters nullOctetString }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part44 : String := "      rSASSA-PSS-Default-Params RSASSA-PSS-params ::=  {
                              hashAlgorithm sha1Identifier,
                              maskGenAlgorithm mgf1SHA1Identifier,
                              saltLength 20,
                              trailerField 1  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part45 : String := "      rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSASSA-PSS,
                              parameters rSASSA-PSS-Default-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part46 : String := "      rSASSA-PSS-SHA224-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSASSA-PSS,
                              parameters rSASSA-PSS-SHA224-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part47 : String := "      rSASSA-PSS-SHA224-Params RSASSA-PSS-params ::= {
                              hashAlgorithm sha224Identifier,
                              maskGenAlgorithm mgf1SHA224Identifier,
                              saltLength 20,
                              trailerField 1  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part48 : String := "      rSASSA-PSS-SHA256-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSASSA-PSS,
                              parameters rSASSA-PSS-SHA256-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part49 : String := "      rSASSA-PSS-SHA256-Params RSASSA-PSS-params ::=  {
                              hashAlgorithm sha256Identifier,
                              maskGenAlgorithm mgf1SHA256Identifier,
                              saltLength 20,
                              trailerField 1  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part50 : String := "      rSASSA-PSS-SHA384-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSASSA-PSS,
                              parameters rSASSA-PSS-SHA384-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part51 : String := "      rSASSA-PSS-SHA384-Params RSASSA-PSS-params ::= {
                              hashAlgorithm sha384Identifier,
                              maskGenAlgorithm mgf1SHA384Identifier,
                              saltLength 20,
                              trailerField 1  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part52 : String := "      rSASSA-PSS-SHA512-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSASSA-PSS,
                              parameters rSSASSA-PSS-SHA512-params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part53 : String := "      rSSASSA-PSS-SHA512-params RSASSA-PSS-params ::= {
                              hashAlgorithm sha512Identifier,
                              maskGenAlgorithm mgf1SHA512Identifier,
                              saltLength 20,
                              trailerField 1  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part54 : String := "      rSAES-OAEP-Default-Params RSAES-OAEP-params ::=  {
                              hashFunc sha1Identifier,
                              maskGenFunc mgf1SHA1Identifier,
                              pSourceFunc pSpecifiedEmptyIdentifier  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part55 : String := "      rSAES-OAEP-Default-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSAES-OAEP,
                              parameters rSAES-OAEP-Default-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part56 : String := "      rSAES-OAEP-SHA224-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSAES-OAEP,
                              parameters rSAES-OAEP-SHA224-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part57 : String := "      rSAES-OAEP-SHA224-Params RSAES-OAEP-params ::=   {
                              hashFunc sha224Identifier,
                              maskGenFunc mgf1SHA224Identifier,
                              pSourceFunc pSpecifiedEmptyIdentifier  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part58 : String := "      rSAES-OAEP-SHA256-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSAES-OAEP,
                              parameters rSAES-OAEP-SHA256-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part59 : String := "      rSAES-OAEP-SHA256-Params RSAES-OAEP-params ::=  {
                              hashFunc sha256Identifier,
                              maskGenFunc mgf1SHA256Identifier,
                              pSourceFunc pSpecifiedEmptyIdentifier  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part60 : String := "      rSAES-OAEP-SHA384-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSAES-OAEP,
                              parameters rSAES-OAEP-SHA384-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part61 : String := "      rSAES-OAEP-SHA384-Params RSAES-OAEP-params ::=  {
                              hashFunc sha384Identifier,
                              maskGenFunc mgf1SHA384Identifier,
                              pSourceFunc pSpecifiedEmptyIdentifier  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part62 : String := "      rSAES-OAEP-SHA512-Identifier  AlgorithmIdentifier  ::=  {
                              algorithm id-RSAES-OAEP,
                              parameters rSAES-OAEP-SHA512-Params }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part63 : String := "      rSAES-OAEP-SHA512-Params RSAES-OAEP-params ::=  {
                              hashFunc sha512Identifier,
                              maskGenFunc mgf1SHA512Identifier,
                              pSourceFunc pSpecifiedEmptyIdentifier  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part64 : String := "      -- ===================
      --   Main structures
      -- ==================="

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part65 : String := "      -- Used in SubjectPublicKeyInfo of X.509 Certificate."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part66 : String := "      RSAPublicKey  ::=  SEQUENCE  {
         modulus           INTEGER,    -- n
         publicExponent    INTEGER  }  -- e"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part67 : String := "      -- AlgorithmIdentifier parameters for id-RSASSA-PSS.
      -- Note that the tags in this Sequence are explicit."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part68 : String := "      RSASSA-PSS-params  ::=  SEQUENCE  {
         hashAlgorithm     [0] HashAlgorithm DEFAULT
                                  sha1Identifier,
         maskGenAlgorithm  [1] MaskGenAlgorithm DEFAULT
                                  mgf1SHA1Identifier,
         saltLength        [2] INTEGER DEFAULT 20,
         trailerField      [3] INTEGER DEFAULT 1  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part69 : String := "      HashAlgorithm  ::=  AlgorithmIdentifier"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part70 : String := "      MaskGenAlgorithm  ::=  AlgorithmIdentifier"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part71 : String := "      -- AlgorithmIdentifier parameters for id-RSAES-OAEP.
      -- Note that the tags in this Sequence are explicit."

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part72 : String := "      RSAES-OAEP-params  ::=  SEQUENCE  {
         hashFunc          [0] AlgorithmIdentifier DEFAULT
                                  sha1Identifier,
         maskGenFunc       [1] AlgorithmIdentifier DEFAULT
                                  mgf1SHA1Identifier,
         pSourceFunc       [2] AlgorithmIdentifier DEFAULT
                                  pSpecifiedEmptyIdentifier  }"

/-- (RFC 4055, 6) -/
def PKIX1_PSS_OAEP_Algorithms.part73 : String := "      END"

/-- All of it. -/
def PKIX1_PSS_OAEP_Algorithms : String := "\n\n".intercalate ([PKIX1_PSS_OAEP_Algorithms.part1, PKIX1_PSS_OAEP_Algorithms.part2, PKIX1_PSS_OAEP_Algorithms.part3, PKIX1_PSS_OAEP_Algorithms.part4, PKIX1_PSS_OAEP_Algorithms.part5, PKIX1_PSS_OAEP_Algorithms.part6, PKIX1_PSS_OAEP_Algorithms.part7, PKIX1_PSS_OAEP_Algorithms.part8, PKIX1_PSS_OAEP_Algorithms.part9, PKIX1_PSS_OAEP_Algorithms.part10, PKIX1_PSS_OAEP_Algorithms.part11, PKIX1_PSS_OAEP_Algorithms.part12, PKIX1_PSS_OAEP_Algorithms.part13, PKIX1_PSS_OAEP_Algorithms.part14, PKIX1_PSS_OAEP_Algorithms.part15, PKIX1_PSS_OAEP_Algorithms.part16, PKIX1_PSS_OAEP_Algorithms.part17, PKIX1_PSS_OAEP_Algorithms.part18, PKIX1_PSS_OAEP_Algorithms.part19, PKIX1_PSS_OAEP_Algorithms.part20, PKIX1_PSS_OAEP_Algorithms.part21, PKIX1_PSS_OAEP_Algorithms.part22, PKIX1_PSS_OAEP_Algorithms.part23, PKIX1_PSS_OAEP_Algorithms.part24, PKIX1_PSS_OAEP_Algorithms.part25, PKIX1_PSS_OAEP_Algorithms.part26, PKIX1_PSS_OAEP_Algorithms.part27, PKIX1_PSS_OAEP_Algorithms.part28, PKIX1_PSS_OAEP_Algorithms.part29, PKIX1_PSS_OAEP_Algorithms.part30, PKIX1_PSS_OAEP_Algorithms.part31, PKIX1_PSS_OAEP_Algorithms.part32, PKIX1_PSS_OAEP_Algorithms.part33, PKIX1_PSS_OAEP_Algorithms.part34, PKIX1_PSS_OAEP_Algorithms.part35, PKIX1_PSS_OAEP_Algorithms.part36, PKIX1_PSS_OAEP_Algorithms.part37, PKIX1_PSS_OAEP_Algorithms.part38, PKIX1_PSS_OAEP_Algorithms.part39, PKIX1_PSS_OAEP_Algorithms.part40, PKIX1_PSS_OAEP_Algorithms.part41, PKIX1_PSS_OAEP_Algorithms.part42, PKIX1_PSS_OAEP_Algorithms.part43, PKIX1_PSS_OAEP_Algorithms.part44, PKIX1_PSS_OAEP_Algorithms.part45, PKIX1_PSS_OAEP_Algorithms.part46, PKIX1_PSS_OAEP_Algorithms.part47, PKIX1_PSS_OAEP_Algorithms.part48, PKIX1_PSS_OAEP_Algorithms.part49, PKIX1_PSS_OAEP_Algorithms.part50] ++
  [PKIX1_PSS_OAEP_Algorithms.part51, PKIX1_PSS_OAEP_Algorithms.part52, PKIX1_PSS_OAEP_Algorithms.part53, PKIX1_PSS_OAEP_Algorithms.part54, PKIX1_PSS_OAEP_Algorithms.part55, PKIX1_PSS_OAEP_Algorithms.part56, PKIX1_PSS_OAEP_Algorithms.part57, PKIX1_PSS_OAEP_Algorithms.part58, PKIX1_PSS_OAEP_Algorithms.part59, PKIX1_PSS_OAEP_Algorithms.part60, PKIX1_PSS_OAEP_Algorithms.part61, PKIX1_PSS_OAEP_Algorithms.part62, PKIX1_PSS_OAEP_Algorithms.part63, PKIX1_PSS_OAEP_Algorithms.part64, PKIX1_PSS_OAEP_Algorithms.part65, PKIX1_PSS_OAEP_Algorithms.part66, PKIX1_PSS_OAEP_Algorithms.part67, PKIX1_PSS_OAEP_Algorithms.part68, PKIX1_PSS_OAEP_Algorithms.part69, PKIX1_PSS_OAEP_Algorithms.part70, PKIX1_PSS_OAEP_Algorithms.part71, PKIX1_PSS_OAEP_Algorithms.part72, PKIX1_PSS_OAEP_Algorithms.part73])

end Crypto.Modules.Rfc4055
