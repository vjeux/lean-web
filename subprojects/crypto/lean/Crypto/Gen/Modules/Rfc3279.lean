/-!
# The modules of RFC 3279

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc3279

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part1 : String := "   PKIX1Algorithms88 { iso(1) identified-organization(3) dod(6)
   internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
   id-mod-pkix1-algorithms(17) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::= BEGIN"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part3 : String := "   -- EXPORTS All;"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part4 : String := "   -- IMPORTS NONE;"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part5 : String := "   --
   --   One-way Hash Functions
   --"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part6 : String := "   md2  OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549)
     digestAlgorithm(2) 2 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part7 : String := "   md5  OBJECT IDENTIFIER ::= {
     iso(1) member-body(2) us(840) rsadsi(113549)
     digestAlgorithm(2) 5 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part8 : String := "   id-sha1  OBJECT IDENTIFIER ::= {
     iso(1) identified-organization(3) oiw(14) secsig(3)
     algorithms(2) 26 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part9 : String := "   --
   --   DSA Keys and Signatures
   --"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part10 : String := "   -- OID for DSA public key"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part11 : String := "   id-dsa OBJECT IDENTIFIER ::= {
        iso(1) member-body(2) us(840) x9-57(10040) x9algorithm(4) 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part12 : String := "   -- encoding for DSA public key"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part13 : String := "   DSAPublicKey ::= INTEGER  -- public key, y"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part14 : String := "   Dss-Parms  ::=  SEQUENCE  {
      p             INTEGER,
      q             INTEGER,
      g             INTEGER  }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part15 : String := "   -- OID for DSA signature generated with SHA-1 hash"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part16 : String := "   id-dsa-with-sha1 OBJECT IDENTIFIER ::=  {
        iso(1) member-body(2) us(840) x9-57 (10040) x9algorithm(4) 3 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part17 : String := "   -- encoding for DSA signature generated with SHA-1 hash"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part18 : String := "   Dss-Sig-Value  ::=  SEQUENCE  {
      r       INTEGER,
      s       INTEGER  }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part19 : String := "   --
   --   RSA Keys and Signatures
   --"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part20 : String := "   -- arc for RSA public key and RSA signature OIDs"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part21 : String := "   pkcs-1 OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part22 : String := "   -- OID for RSA public keys"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part23 : String := "   rsaEncryption OBJECT IDENTIFIER ::=  { pkcs-1 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part24 : String := "   -- OID for RSA signature generated with MD2 hash"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part25 : String := "   md2WithRSAEncryption OBJECT IDENTIFIER  ::=  { pkcs-1 2 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part26 : String := "   -- OID for RSA signature generated with MD5 hash"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part27 : String := "   md5WithRSAEncryption OBJECT IDENTIFIER  ::=  { pkcs-1 4 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part28 : String := "   -- OID for RSA signature generated with SHA-1 hash"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part29 : String := "   sha1WithRSAEncryption OBJECT IDENTIFIER  ::=  { pkcs-1 5 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part30 : String := "   -- encoding for RSA public key"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part31 : String := "   RSAPublicKey ::= SEQUENCE {
      modulus            INTEGER,    -- n
      publicExponent     INTEGER  }  -- e"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part32 : String := "   --
   --   Diffie-Hellman Keys
   --"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part33 : String := "   dhpublicnumber OBJECT IDENTIFIER ::= {
        iso(1) member-body(2) us(840) ansi-x942(10046)
        number-type(2) 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part34 : String := "   -- encoding for DSA public key"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part35 : String := "   DHPublicKey ::= INTEGER  -- public key, y = g^x mod p"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part36 : String := "   DomainParameters ::= SEQUENCE {
      p       INTEGER,           -- odd prime, p=jq +1
      g       INTEGER,           -- generator, g
      q       INTEGER,           -- factor of p-1
      j       INTEGER OPTIONAL,  -- subgroup factor, j>= 2
      validationParms  ValidationParms OPTIONAL }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part37 : String := "   ValidationParms ::= SEQUENCE {
      seed             BIT STRING,
      pgenCounter      INTEGER }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part38 : String := "   --
   --   KEA Keys
   --"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part39 : String := "   id-keyExchangeAlgorithm  OBJECT IDENTIFIER  ::=
        { 2 16 840 1 101 2 1 1 22 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part40 : String := "   KEA-Parms-Id ::= OCTET STRING"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part41 : String := "   --
   --   Elliptic Curve Keys, Signatures, and Curves
   --"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part42 : String := "   ansi-X9-62 OBJECT IDENTIFIER ::= {
        iso(1) member-body(2) us(840) 10045 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part43 : String := "   FieldID ::= SEQUENCE {                    -- Finite field
      fieldType   OBJECT IDENTIFIER,
      parameters  ANY DEFINED BY fieldType }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part44 : String := "   -- Arc for ECDSA signature OIDS"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part45 : String := "   id-ecSigType OBJECT IDENTIFIER ::= { ansi-X9-62 signatures(4) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part46 : String := "   -- OID for ECDSA signatures with SHA-1"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part47 : String := "   ecdsa-with-SHA1 OBJECT IDENTIFIER ::= { id-ecSigType 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part48 : String := "   -- OID for an elliptic curve signature
   -- format for the value of an ECDSA signature value"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part49 : String := "   ECDSA-Sig-Value ::= SEQUENCE {
      r     INTEGER,
      s     INTEGER }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part50 : String := "   -- recognized field type OIDs are defined in the following arc"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part51 : String := "   id-fieldType OBJECT IDENTIFIER ::= { ansi-X9-62 fieldType(1) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part52 : String := "   -- where fieldType is prime-field, the parameters are of type Prime-p"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part53 : String := "   prime-field OBJECT IDENTIFIER ::= { id-fieldType 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part54 : String := "   Prime-p ::= INTEGER -- Finite field F(p), where p is an odd prime"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part55 : String := "   -- where fieldType is characteristic-two-field, the parameters are
   -- of type Characteristic-two"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part56 : String := "   characteristic-two-field OBJECT IDENTIFIER ::= { id-fieldType 2 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part57 : String := "   Characteristic-two ::= SEQUENCE {
      m           INTEGER,                   -- Field size 2^m
      basis       OBJECT IDENTIFIER,
      parameters  ANY DEFINED BY basis }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part58 : String := "   -- recognized basis type OIDs are defined in the following arc"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part59 : String := "   id-characteristic-two-basis OBJECT IDENTIFIER ::= {
        characteristic-two-field basisType(3) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part60 : String := "   -- gnbasis is identified by OID gnBasis and indicates
   -- parameters are NULL"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part61 : String := "   gnBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part62 : String := "   -- parameters for this basis are NULL"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part63 : String := "   -- trinomial basis is identified by OID tpBasis and indicates
   -- parameters of type Pentanomial"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part64 : String := "   tpBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 2 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part65 : String := "   -- Trinomial basis representation of F2^m
   -- Integer k for reduction polynomial xm + xk + 1"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part66 : String := "   Trinomial ::= INTEGER"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part67 : String := "   -- for pentanomial basis is identified by OID ppBasis and indicates
   -- parameters of type Pentanomial"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part68 : String := "   ppBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 3 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part69 : String := "   -- Pentanomial basis representation of F2^m
   -- reduction polynomial integers k1, k2, k3
   -- f(x) = x**m + x**k3 + x**k2 + x**k1 + 1"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part70 : String := "   Pentanomial ::= SEQUENCE {
      k1  INTEGER,
      k2  INTEGER,
      k3  INTEGER }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part71 : String := "   -- The object identifiers gnBasis, tpBasis and ppBasis name
   -- three kinds of basis for characteristic-two finite fields"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part72 : String := "   FieldElement ::= OCTET STRING             -- Finite field element"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part73 : String := "   ECPoint  ::= OCTET STRING                 -- Elliptic curve point"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part74 : String := "   -- Elliptic Curve parameters may be specified explicitly,
   -- specified implicitly through a \"named curve\", or
   -- inherited from the CA"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part75 : String := "   EcpkParameters ::= CHOICE {
      ecParameters  ECParameters,
      namedCurve    OBJECT IDENTIFIER,
      implicitlyCA  NULL }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part76 : String := "   ECParameters  ::= SEQUENCE {         -- Elliptic curve parameters
      version   ECPVer,
      fieldID   FieldID,
      curve     Curve,
      base      ECPoint,                -- Base point G
      order     INTEGER,                -- Order n of the base point
      cofactor  INTEGER  OPTIONAL }     -- The integer h = #E(Fq)/n"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part77 : String := "   ECPVer ::= INTEGER {ecpVer1(1)}
   Curve  ::= SEQUENCE {
      a     FieldElement,            -- Elliptic curve coefficient a
      b     FieldElement,            -- Elliptic curve coefficient b
      seed  BIT STRING  OPTIONAL }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part78 : String := "   id-publicKeyType OBJECT IDENTIFIER  ::= { ansi-X9-62 keyType(2) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part79 : String := "   id-ecPublicKey OBJECT IDENTIFIER ::= { id-publicKeyType 1 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part80 : String := "   -- Named Elliptic Curves in ANSI X9.62."

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part81 : String := "   ellipticCurve OBJECT IDENTIFIER ::= { ansi-X9-62 curves(3) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part82 : String := "   c-TwoCurve OBJECT IDENTIFIER ::= {
        ellipticCurve characteristicTwo(0) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part83 : String := "   c2pnb163v1  OBJECT IDENTIFIER  ::=  { c-TwoCurve  1 }
   c2pnb163v2  OBJECT IDENTIFIER  ::=  { c-TwoCurve  2 }
   c2pnb163v3  OBJECT IDENTIFIER  ::=  { c-TwoCurve  3 }
   c2pnb176w1  OBJECT IDENTIFIER  ::=  { c-TwoCurve  4 }
   c2tnb191v1  OBJECT IDENTIFIER  ::=  { c-TwoCurve  5 }
   c2tnb191v2  OBJECT IDENTIFIER  ::=  { c-TwoCurve  6 }
   c2tnb191v3  OBJECT IDENTIFIER  ::=  { c-TwoCurve  7 }
   c2onb191v4  OBJECT IDENTIFIER  ::=  { c-TwoCurve  8 }
   c2onb191v5  OBJECT IDENTIFIER  ::=  { c-TwoCurve  9 }
   c2pnb208w1  OBJECT IDENTIFIER  ::=  { c-TwoCurve 10 }
   c2tnb239v1  OBJECT IDENTIFIER  ::=  { c-TwoCurve 11 }
   c2tnb239v2  OBJECT IDENTIFIER  ::=  { c-TwoCurve 12 }
   c2tnb239v3  OBJECT IDENTIFIER  ::=  { c-TwoCurve 13 }
   c2onb239v4  OBJECT IDENTIFIER  ::=  { c-TwoCurve 14 }
   c2onb239v5  OBJECT IDENTIFIER  ::=  { c-TwoCurve 15 }
   c2pnb272w1  OBJECT IDENTIFIER  ::=  { c-TwoCurve 16 }
   c2pnb304w1  OBJECT IDENTIFIER  ::=  { c-TwoCurve 17 }
   c2tnb359v1  OBJECT IDENTIFIER  ::=  { c-TwoCurve 18 }
   c2pnb368w1  OBJECT IDENTIFIER  ::=  { c-TwoCurve 19 }
   c2tnb431r1  OBJECT IDENTIFIER  ::=  { c-TwoCurve 20 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part84 : String := "   primeCurve OBJECT IDENTIFIER ::= { ellipticCurve prime(1) }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part85 : String := "   prime192v1  OBJECT IDENTIFIER  ::=  { primeCurve  1 }
   prime192v2  OBJECT IDENTIFIER  ::=  { primeCurve  2 }
   prime192v3  OBJECT IDENTIFIER  ::=  { primeCurve  3 }
   prime239v1  OBJECT IDENTIFIER  ::=  { primeCurve  4 }
   prime239v2  OBJECT IDENTIFIER  ::=  { primeCurve  5 }
   prime239v3  OBJECT IDENTIFIER  ::=  { primeCurve  6 }
   prime256v1  OBJECT IDENTIFIER  ::=  { primeCurve  7 }"

/-- (see RFC 3279, 3) -/
def PKIX1Algorithms88.part86 : String := "   END"

/-- All of it. -/
def PKIX1Algorithms88 : String := "\n\n".intercalate ([PKIX1Algorithms88.part1, PKIX1Algorithms88.part2, PKIX1Algorithms88.part3, PKIX1Algorithms88.part4, PKIX1Algorithms88.part5, PKIX1Algorithms88.part6, PKIX1Algorithms88.part7, PKIX1Algorithms88.part8, PKIX1Algorithms88.part9, PKIX1Algorithms88.part10, PKIX1Algorithms88.part11, PKIX1Algorithms88.part12, PKIX1Algorithms88.part13, PKIX1Algorithms88.part14, PKIX1Algorithms88.part15, PKIX1Algorithms88.part16, PKIX1Algorithms88.part17, PKIX1Algorithms88.part18, PKIX1Algorithms88.part19, PKIX1Algorithms88.part20, PKIX1Algorithms88.part21, PKIX1Algorithms88.part22, PKIX1Algorithms88.part23, PKIX1Algorithms88.part24, PKIX1Algorithms88.part25, PKIX1Algorithms88.part26, PKIX1Algorithms88.part27, PKIX1Algorithms88.part28, PKIX1Algorithms88.part29, PKIX1Algorithms88.part30, PKIX1Algorithms88.part31, PKIX1Algorithms88.part32, PKIX1Algorithms88.part33, PKIX1Algorithms88.part34, PKIX1Algorithms88.part35, PKIX1Algorithms88.part36, PKIX1Algorithms88.part37, PKIX1Algorithms88.part38, PKIX1Algorithms88.part39, PKIX1Algorithms88.part40, PKIX1Algorithms88.part41, PKIX1Algorithms88.part42, PKIX1Algorithms88.part43, PKIX1Algorithms88.part44, PKIX1Algorithms88.part45, PKIX1Algorithms88.part46, PKIX1Algorithms88.part47, PKIX1Algorithms88.part48, PKIX1Algorithms88.part49, PKIX1Algorithms88.part50] ++
  [PKIX1Algorithms88.part51, PKIX1Algorithms88.part52, PKIX1Algorithms88.part53, PKIX1Algorithms88.part54, PKIX1Algorithms88.part55, PKIX1Algorithms88.part56, PKIX1Algorithms88.part57, PKIX1Algorithms88.part58, PKIX1Algorithms88.part59, PKIX1Algorithms88.part60, PKIX1Algorithms88.part61, PKIX1Algorithms88.part62, PKIX1Algorithms88.part63, PKIX1Algorithms88.part64, PKIX1Algorithms88.part65, PKIX1Algorithms88.part66, PKIX1Algorithms88.part67, PKIX1Algorithms88.part68, PKIX1Algorithms88.part69, PKIX1Algorithms88.part70, PKIX1Algorithms88.part71, PKIX1Algorithms88.part72, PKIX1Algorithms88.part73, PKIX1Algorithms88.part74, PKIX1Algorithms88.part75, PKIX1Algorithms88.part76, PKIX1Algorithms88.part77, PKIX1Algorithms88.part78, PKIX1Algorithms88.part79, PKIX1Algorithms88.part80, PKIX1Algorithms88.part81, PKIX1Algorithms88.part82, PKIX1Algorithms88.part83, PKIX1Algorithms88.part84, PKIX1Algorithms88.part85, PKIX1Algorithms88.part86])

end Crypto.Modules.Rfc3279
