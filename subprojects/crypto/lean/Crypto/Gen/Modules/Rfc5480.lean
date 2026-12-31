/-!
# The modules of RFC 5480

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5480

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part1 : String := "   PKIX1Algorithms2008 { iso(1) identified-organization(3) dod(6)
     internet(1) security(5) mechanisms(5) pkix(7) id-mod(0) 45 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::="

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part3 : String := "   BEGIN"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part4 : String := "   -- EXPORTS ALL;"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part5 : String := "   IMPORTS"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part6 : String := "   -- From RFC 4055 [RSAOAEP]"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part7 : String := "   id-sha224, id-sha256, id-sha384, id-sha512
     FROM PKIX1-PSS-OAEP-Algorithms
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-pkix1-rsa-pkalgs(33) }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part8 : String := "   ;"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part9 : String := "   --
   -- Message Digest Algorithms
   --"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part10 : String := "   -- MD-2
   -- Parameters are NULL"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part11 : String := "   id-md2  OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549) digestAlgorithm(2) 2 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part12 : String := "   -- MD-5
   -- Parameters are NULL"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part13 : String := "   id-md5  OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549)digestAlgorithm(2) 5 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part14 : String := "   -- SHA-1
   -- Parameters are preferred absent"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part15 : String := "   id-sha1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) oiw(14) secsig(3)
     algorithm(2) 26 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part16 : String := "   -- SHA-224
   -- Parameters are preferred absent"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part17 : String := "   -- id-sha224 OBJECT IDENTIFIER ::= {
   --   joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
   --   csor(3) nistalgorithm(4) hashalgs(2) 4 }
   -- SHA-256
   -- Parameters are preferred absent"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part18 : String := "   -- id-sha256 OBJECT IDENTIFIER ::= {
   --   joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
   --   csor(3) nistalgorithm(4) hashalgs(2) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part19 : String := "   -- SHA-384
   -- Parameters are preferred absent"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part20 : String := "   -- id-sha384 OBJECT IDENTIFIER ::= {
   --   joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
   --   csor(3) nistalgorithm(4) hashalgs(2) 2 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part21 : String := "   -- SHA-512
   -- Parameters are preferred absent"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part22 : String := "   -- id-sha512 OBJECT IDENTIFIER ::= {
   --   joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
   --   csor(3) nistalgorithm(4) hashalgs(2) 3 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part23 : String := "   --
   -- Public Key (PK) Algorithms
   --"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part24 : String := "   -- RSA PK Algorithm and Key"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part25 : String := "   rsaEncryption OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-1(1) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part26 : String := "   RSAPublicKey ::= SEQUENCE {
     modulus         INTEGER, -- n
     publicExponent  INTEGER  -- e
   }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part27 : String := "   -- DSA PK Algorithm, Key, and Parameters"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part28 : String := "   id-dsa OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) x9-57(10040) x9algorithm(4) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part29 : String := "   DSAPublicKey ::= INTEGER --  public key, y
   DSS-Parms ::= SEQUENCE {
     p  INTEGER,
     q  INTEGER,
     g  INTEGER
   }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part30 : String := "   -- Diffie-Hellman PK Algorithm, Key, and Parameters"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part31 : String := "   dhpublicnumber OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-x942(10046) number-type(2) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part32 : String := "   DHPublicKey ::= INTEGER  -- public key, y = g^x mod p"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part33 : String := "   DomainParameters ::= SEQUENCE {
     p                INTEGER,           -- odd prime, p=jq +1
     g                INTEGER,           -- generator, g
     q                INTEGER,           -- factor of p-1
     j                INTEGER OPTIONAL,  -- subgroup factor, j>= 2
     validationParms  ValidationParms OPTIONAL
   }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part34 : String := "   ValidationParms ::= SEQUENCE {
     seed         BIT STRING,
     pgenCounter  INTEGER
   }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part35 : String := "   -- KEA PK Algorithm and Parameters"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part36 : String := "   id-keyExchangeAlgorithm OBJECT IDENTIFIER ::= {
     joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
     dod(2) infosec(1) algorithms(1) 22 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part37 : String := "   KEA-Parms-Id ::= OCTET STRING"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part38 : String := "   -- Sec 2.1.1 Unrestricted Algorithm ID, Key, and Parameters
   -- (ECDSA keys use id-ecPublicKey)"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part39 : String := "   id-ecPublicKey OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part40 : String := "   ECPoint ::= OCTET STRING"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part41 : String := "   -- Parameters for both Restricted and Unrestricted"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part42 : String := "   ECParameters ::= CHOICE {
     namedCurve         OBJECT IDENTIFIER
     -- implicitCurve   NULL"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part43 : String := "     -- specifiedCurve  SpecifiedECDomain
   }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part44 : String := "     -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
     -- Details for SpecifiedECDomain can be found in [X9.62].
     -- Any future additions to this CHOICE should be coordinated
     -- with ANSI X9."

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part45 : String := "   -- Sec 2.1.2 Restricted Algorithm IDs, Key, and Parameters: ECDH"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part46 : String := "   id-ecDH OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) schemes(1)
     ecdh(12) }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part47 : String := "   -- ECPoint ::= OCTET STRING"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part48 : String := "   -- Parameters are ECParameters."

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part49 : String := "   -- Sec 2.1.2 Restricted Algorithm IDs, Key, and Parameters: ECMQV"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part50 : String := "   id-ecMQV OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) schemes(1)
     ecmqv(13) }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part51 : String := "   -- ECPoint ::= OCTET STRING"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part52 : String := "   -- Parameters are ECParameters."

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part53 : String := "   --
   -- Signature Algorithms
   --"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part54 : String := "   -- RSA with MD-2
   -- Parameters are NULL"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part55 : String := "   md2WithRSAEncryption OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-1(1) 2 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part56 : String := "   -- RSA with MD-5
   -- Parameters are NULL"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part57 : String := "   md5WithRSAEncryption OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-1(1) 4 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part58 : String := "   -- RSA with SHA-1
   -- Parameters are NULL"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part59 : String := "   sha1WithRSAEncryption OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-1(1) 5 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part60 : String := "   -- DSA with SHA-1
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part61 : String := "   id-dsa-with-sha1 OBJECT IDENTIFIER ::=  {
     iso(1) member-body(2) us(840) x9-57(10040) x9algorithm(4) 3 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part62 : String := "   -- DSA with SHA-224
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part63 : String := "   id-dsa-with-sha224 OBJECT IDENTIFIER  ::=  {
     joint-iso-ccitt(2) country(16) us(840) organization(1) gov(101)
     csor(3) algorithms(4) id-dsa-with-sha2(3) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part64 : String := "   -- DSA with SHA-256
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part65 : String := "   id-dsa-with-sha256 OBJECT IDENTIFIER  ::=  {
     joint-iso-ccitt(2) country(16) us(840) organization(1) gov(101)
     csor(3) algorithms(4) id-dsa-with-sha2(3) 2 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part66 : String := "   -- ECDSA with SHA-1
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part67 : String := "   ecdsa-with-SHA1 OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part68 : String := "   -- ECDSA with SHA-224
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part69 : String := "   ecdsa-with-SHA224 OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
     ecdsa-with-SHA2(3) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part70 : String := "   -- ECDSA with SHA-256
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part71 : String := "   ecdsa-with-SHA256 OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
     ecdsa-with-SHA2(3) 2 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part72 : String := "   -- ECDSA with SHA-384
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part73 : String := "   ecdsa-with-SHA384 OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
     ecdsa-with-SHA2(3) 3 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part74 : String := "   -- ECDSA with SHA-512
   -- Parameters are ABSENT"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part75 : String := "   ecdsa-with-SHA512 OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
     ecdsa-with-SHA2(3) 4 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part76 : String := "   --
   -- Signature Values
   --"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part77 : String := "   -- DSA"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part78 : String := "   DSA-Sig-Value ::= SEQUENCE {
     r  INTEGER,
     s  INTEGER
   }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part79 : String := "   -- ECDSA"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part80 : String := "   ECDSA-Sig-Value ::= SEQUENCE {
     r  INTEGER,
     s  INTEGER
   }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part81 : String := "   --
   -- Named Elliptic Curves
   --"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part82 : String := "   -- Note that in [X9.62] the curves are referred to as 'ansiX9' as
   -- opposed to 'sec'.  For example secp192r1 is the same curve as
   -- ansix9p192r1."

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part83 : String := "   -- Note that in [PKI-ALG] the secp192r1 curve was referred to as
   -- prime192v1 and the secp256r1 curve was referred to as prime256v1."

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part84 : String := "   -- Note that [FIPS186-3] refers to secp192r1 as P-192, secp224r1 as
   -- P-224, secp256r1 as P-256, secp384r1 as P-384, and secp521r1 as
   -- P-521."

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part85 : String := "   secp192r1 OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
     prime(1) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part86 : String := "   sect163k1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 1 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part87 : String := "   sect163r2 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 15 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part88 : String := "   secp224r1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 33 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part89 : String := "   sect233k1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 26 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part90 : String := "   sect233r1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 27 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part91 : String := "   secp256r1 OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
     prime(1) 7 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part92 : String := "   sect283k1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 16 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part93 : String := "   sect283r1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 17 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part94 : String := "   secp384r1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 34 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part95 : String := "   sect409k1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 36 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part96 : String := "   sect409r1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 37 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part97 : String := "   secp521r1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 35 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part98 : String := "   sect571k1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 38 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part99 : String := "   sect571r1 OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) certicom(132) curve(0) 39 }"

/-- (see RFC 5480, appendix A) -/
def PKIX1Algorithms2008.part100 : String := "   END"

/-- All of it. -/
def PKIX1Algorithms2008 : String := "\n\n".intercalate ([PKIX1Algorithms2008.part1, PKIX1Algorithms2008.part2, PKIX1Algorithms2008.part3, PKIX1Algorithms2008.part4, PKIX1Algorithms2008.part5, PKIX1Algorithms2008.part6, PKIX1Algorithms2008.part7, PKIX1Algorithms2008.part8, PKIX1Algorithms2008.part9, PKIX1Algorithms2008.part10, PKIX1Algorithms2008.part11, PKIX1Algorithms2008.part12, PKIX1Algorithms2008.part13, PKIX1Algorithms2008.part14, PKIX1Algorithms2008.part15, PKIX1Algorithms2008.part16, PKIX1Algorithms2008.part17, PKIX1Algorithms2008.part18, PKIX1Algorithms2008.part19, PKIX1Algorithms2008.part20, PKIX1Algorithms2008.part21, PKIX1Algorithms2008.part22, PKIX1Algorithms2008.part23, PKIX1Algorithms2008.part24, PKIX1Algorithms2008.part25, PKIX1Algorithms2008.part26, PKIX1Algorithms2008.part27, PKIX1Algorithms2008.part28, PKIX1Algorithms2008.part29, PKIX1Algorithms2008.part30, PKIX1Algorithms2008.part31, PKIX1Algorithms2008.part32, PKIX1Algorithms2008.part33, PKIX1Algorithms2008.part34, PKIX1Algorithms2008.part35, PKIX1Algorithms2008.part36, PKIX1Algorithms2008.part37, PKIX1Algorithms2008.part38, PKIX1Algorithms2008.part39, PKIX1Algorithms2008.part40, PKIX1Algorithms2008.part41, PKIX1Algorithms2008.part42, PKIX1Algorithms2008.part43, PKIX1Algorithms2008.part44, PKIX1Algorithms2008.part45, PKIX1Algorithms2008.part46, PKIX1Algorithms2008.part47, PKIX1Algorithms2008.part48, PKIX1Algorithms2008.part49, PKIX1Algorithms2008.part50] ++
  [PKIX1Algorithms2008.part51, PKIX1Algorithms2008.part52, PKIX1Algorithms2008.part53, PKIX1Algorithms2008.part54, PKIX1Algorithms2008.part55, PKIX1Algorithms2008.part56, PKIX1Algorithms2008.part57, PKIX1Algorithms2008.part58, PKIX1Algorithms2008.part59, PKIX1Algorithms2008.part60, PKIX1Algorithms2008.part61, PKIX1Algorithms2008.part62, PKIX1Algorithms2008.part63, PKIX1Algorithms2008.part64, PKIX1Algorithms2008.part65, PKIX1Algorithms2008.part66, PKIX1Algorithms2008.part67, PKIX1Algorithms2008.part68, PKIX1Algorithms2008.part69, PKIX1Algorithms2008.part70, PKIX1Algorithms2008.part71, PKIX1Algorithms2008.part72, PKIX1Algorithms2008.part73, PKIX1Algorithms2008.part74, PKIX1Algorithms2008.part75, PKIX1Algorithms2008.part76, PKIX1Algorithms2008.part77, PKIX1Algorithms2008.part78, PKIX1Algorithms2008.part79, PKIX1Algorithms2008.part80, PKIX1Algorithms2008.part81, PKIX1Algorithms2008.part82, PKIX1Algorithms2008.part83, PKIX1Algorithms2008.part84, PKIX1Algorithms2008.part85, PKIX1Algorithms2008.part86, PKIX1Algorithms2008.part87, PKIX1Algorithms2008.part88, PKIX1Algorithms2008.part89, PKIX1Algorithms2008.part90, PKIX1Algorithms2008.part91, PKIX1Algorithms2008.part92, PKIX1Algorithms2008.part93, PKIX1Algorithms2008.part94, PKIX1Algorithms2008.part95, PKIX1Algorithms2008.part96, PKIX1Algorithms2008.part97, PKIX1Algorithms2008.part98, PKIX1Algorithms2008.part99, PKIX1Algorithms2008.part100])

end Crypto.Modules.Rfc5480
