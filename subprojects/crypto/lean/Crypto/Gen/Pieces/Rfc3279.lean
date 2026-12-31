/-!
# What RFC 3279 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc3279

/-- (RFC 3279, 2.2.1) -/
def section_2_2_1.part1 : String := "      md2  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) us(840) rsadsi(113549)
           digestAlgorithm(2) 2 }"

/-- (RFC 3279, 2.2.1) -/
def section_2_2_1.part2 : String := "      md5  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) us(840) rsadsi(113549)
           digestAlgorithm(2) 5 }"

/-- (RFC 3279, 2.2.1) -/
def section_2_2_1.part3 : String := "      id-sha1  OBJECT IDENTIFIER ::= {
           iso(1) identified-organization(3) oiw(14) secsig(3)
           algorithms(2) 26 }"

/-- All of it. -/
def section_2_2_1 : String := "\n\n".intercalate ([section_2_2_1.part1, section_2_2_1.part2, section_2_2_1.part3])

/-- (RFC 3279, 2.2.1) -/
def section_2_2_1'1 : String := "      md2WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 2  }"

/-- (RFC 3279, 2.2.1) -/
def section_2_2_1'2 : String := "      md5WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 4  }"

/-- (RFC 3279, 2.2.1) -/
def section_2_2_1'3 : String := "      sha-1WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 5  }"

/-- (RFC 3279, 2.2.2) -/
def section_2_2_2 : String := "      id-dsa-with-sha1 OBJECT IDENTIFIER ::=  {
           iso(1) member-body(2) us(840) x9-57 (10040)
           x9cm(4) 3 }"

/-- (RFC 3279, 2.2.2) -/
def section_2_2_2'1 : String := "      Dss-Sig-Value  ::=  SEQUENCE  {
              r       INTEGER,
              s       INTEGER  }"

/-- (RFC 3279, 2.2.3) -/
def section_2_2_3.part1 : String := "      ansi-X9-62  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) us(840) 10045 }"

/-- (RFC 3279, 2.2.3) -/
def section_2_2_3.part2 : String := "      id-ecSigType OBJECT IDENTIFIER  ::=  {
           ansi-X9-62 signatures(4) }"

/-- All of it. -/
def section_2_2_3 : String := "\n\n".intercalate ([section_2_2_3.part1, section_2_2_3.part2])

/-- (RFC 3279, 2.2.3) -/
def section_2_2_3'1 : String := "      ecdsa-with-SHA1  OBJECT IDENTIFIER ::= {
           id-ecSigType 1 }"

/-- (RFC 3279, 2.2.3) -/
def section_2_2_3'2 : String := "      Ecdsa-Sig-Value  ::=  SEQUENCE  {
           r     INTEGER,
           s     INTEGER  }"

/-- (see RFC 3279, 2.3.1) -/
def section_2_3_1.part1 : String := "      pkcs-1 OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
                     rsadsi(113549) pkcs(1) 1 }"

/-- (see RFC 3279, 2.3.1) -/
def section_2_3_1.part2 : String := "      rsaEncryption OBJECT IDENTIFIER ::=  { pkcs-1 1}"

/-- All of it. -/
def section_2_3_1 : String := "\n\n".intercalate ([section_2_3_1.part1, section_2_3_1.part2])

/-- (see RFC 3279, 2.3.1) -/
def section_2_3_1'1 : String := "      RSAPublicKey ::= SEQUENCE {
         modulus            INTEGER,    -- n
         publicExponent     INTEGER  }  -- e"

/-- (see RFC 3279, 2.3.2) -/
def section_2_3_2 : String := "      id-dsa OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) us(840) x9-57(10040) x9cm(4) 1 }"

/-- (see RFC 3279, 2.3.2) -/
def section_2_3_2'1 : String := "      Dss-Parms  ::=  SEQUENCE  {
          p             INTEGER,
          q             INTEGER,
          g             INTEGER  }"

/-- (see RFC 3279, 2.3.2) -/
def section_2_3_2'2 : String := "      DSAPublicKey ::= INTEGER -- public key, Y"

/-- (RFC 3279, 2.3.3) -/
def section_2_3_3 : String := "      dhpublicnumber OBJECT IDENTIFIER ::= { iso(1) member-body(2)
                us(840) ansi-x942(10046) number-type(2) 1 }"

/-- (RFC 3279, 2.3.3) -/
def section_2_3_3'1.part1 : String := "      DomainParameters ::= SEQUENCE {
            p       INTEGER, -- odd prime, p=jq +1
            g       INTEGER, -- generator, g
            q       INTEGER, -- factor of p-1
            j       INTEGER OPTIONAL, -- subgroup factor
            validationParms  ValidationParms OPTIONAL }"

/-- (RFC 3279, 2.3.3) -/
def section_2_3_3'1.part2 : String := "      ValidationParms ::= SEQUENCE {
            seed             BIT STRING,
            pgenCounter      INTEGER }"

/-- All of it. -/
def section_2_3_3'1 : String := "\n\n".intercalate ([section_2_3_3'1.part1, section_2_3_3'1.part2])

/-- (RFC 3279, 2.3.3) -/
def section_2_3_3'2 : String := "      DHPublicKey ::= INTEGER -- public key, y = g^x mod p"

/-- (RFC 3279, 2.3.4) -/
def section_2_3_4.part1 : String := "      id-keyExchangeAlgorithm  OBJECT IDENTIFIER   ::=
             { 2 16 840 1 101 2 1 1 22 }"

/-- (RFC 3279, 2.3.4) -/
def section_2_3_4.part2 : String := "      KEA-Parms-Id     ::= OCTET STRING"

/-- All of it. -/
def section_2_3_4 : String := "\n\n".intercalate ([section_2_3_4.part1, section_2_3_4.part2])

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5 : String := "   ansi-X9-62 OBJECT IDENTIFIER ::=
                             { iso(1) member-body(2) us(840) 10045 }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'1.part1 : String := "     id-publicKeyType OBJECT IDENTIFIER  ::= { ansi-X9-62 2 }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'1.part2 : String := "     id-ecPublicKey OBJECT IDENTIFIER ::= { id-publicKeyType 1 }"

/-- All of it. -/
def section_2_3_5'1 : String := "\n\n".intercalate ([section_2_3_5'1.part1, section_2_3_5'1.part2])

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'2 : String := "      EcpkParameters ::= CHOICE {
        ecParameters  ECParameters,
        namedCurve    OBJECT IDENTIFIER,
        implicitlyCA  NULL }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'3.part1 : String := "      ECParameters ::= SEQUENCE {
         version   ECPVer,          -- version is always 1
         fieldID   FieldID,         -- identifies the finite field over
                                    -- which the curve is defined
         curve     Curve,           -- coefficients a and b of the
                                    -- elliptic curve
         base      ECPoint,         -- specifies the base point P
                                    -- on the elliptic curve
         order     INTEGER,         -- the order n of the base point
         cofactor  INTEGER OPTIONAL -- The integer h = #E(Fq)/n
         }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'3.part2 : String := "      ECPVer ::= INTEGER {ecpVer1(1)}"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'3.part3 : String := "      Curve ::= SEQUENCE {
         a         FieldElement,
         b         FieldElement,
         seed      BIT STRING OPTIONAL }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'3.part4 : String := "      FieldElement ::= OCTET STRING"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'3.part5 : String := "      ECPoint ::= OCTET STRING"

/-- All of it. -/
def section_2_3_5'3 : String := "\n\n".intercalate ([section_2_3_5'3.part1, section_2_3_5'3.part2, section_2_3_5'3.part3, section_2_3_5'3.part4, section_2_3_5'3.part5])

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'4 : String := "      FieldID ::= SEQUENCE {
         fieldType   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY fieldType }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'5 : String := "      id-fieldType OBJECT IDENTIFIER ::= { ansi-X9-62 fieldType(1) }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'6.part1 : String := "      prime-field OBJECT IDENTIFIER ::= { id-fieldType 1 }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'6.part2 : String := "      Prime-p ::= INTEGER    -- Field size p (p in bits)"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'6.part3 : String := "      characteristic-two-field OBJECT IDENTIFIER ::= { id-fieldType 2 }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'6.part4 : String := "      Characteristic-two ::= SEQUENCE {
         m           INTEGER,                      -- Field size 2^m
         basis       OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY basis }"

/-- All of it. -/
def section_2_3_5'6 : String := "\n\n".intercalate ([section_2_3_5'6.part1, section_2_3_5'6.part2, section_2_3_5'6.part3, section_2_3_5'6.part4])

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'7 : String := "      id-characteristic-two-basis OBJECT IDENTIFIER ::= {
           characteristic-two-field basisType(3) }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part1 : String := "      gnBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 1 }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part2 : String := "      -- for gnBasis, the value of the parameters field is NULL"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part3 : String := "      tpBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 2 }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part4 : String := "      -- type of parameters field for tpBasis is Trinomial"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part5 : String := "      Trinomial ::= INTEGER"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part6 : String := "      ppBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 3 }"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part7 : String := "      -- type of parameters field for ppBasis is Pentanomial"

/-- (RFC 3279, 2.3.5, erratum 2048) -/
def section_2_3_5'8.part8 : String := "      Pentanomial ::= SEQUENCE {
         k1  INTEGER,
         k2  INTEGER,
         k3  INTEGER }"

/-- All of it. -/
def section_2_3_5'8 : String := "\n\n".intercalate ([section_2_3_5'8.part1, section_2_3_5'8.part2, section_2_3_5'8.part3, section_2_3_5'8.part4, section_2_3_5'8.part5, section_2_3_5'8.part6, section_2_3_5'8.part7, section_2_3_5'8.part8])

end Crypto.Pieces.Rfc3279
