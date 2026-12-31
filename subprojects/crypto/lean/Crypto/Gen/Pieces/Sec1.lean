/-!
# What SEC 1 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Sec1

/-- (SEC 1, C.1) -/
def section_C_1.part1 : String := "FieldID { FIELD-ID:IOSet } ::= SEQUENCE { -- Finite field
fieldType FIELD-ID.&id({IOSet}),
parameters FIELD-ID.&Type({IOSet}{@fieldType})"

/-- (SEC 1, C.1) -/
def section_C_1.part2 : String := "}"

/-- All of it. -/
def section_C_1 : String := "\n\n".intercalate ([section_C_1.part1, section_C_1.part2])

/-- (SEC 1, C.1) -/
def section_C_1'1 : String := "FIELD-ID ::= TYPE-IDENTIFIER"

/-- (SEC 1, C.1) -/
def section_C_1'2.part1 : String := "FieldTypes FIELD-ID ::= {
{ Prime-p IDENTIFIED BY prime-field } |
{ Characteristic-two IDENTIFIED BY characteristic-two-field }"

/-- (SEC 1, C.1) -/
def section_C_1'2.part2 : String := "}"

/-- All of it. -/
def section_C_1'2 : String := "\n\n".intercalate ([section_C_1'2.part1, section_C_1'2.part2])

/-- (SEC 1, C.1) -/
def section_C_1'3 : String := "prime-field OBJECT IDENTIFIER ::= { id-fieldType 1 }
Prime-p ::= INTEGER -- Field of size p."

/-- (SEC 1, C.1) -/
def section_C_1'4 : String := "id-fieldType OBJECT IDENTIFIER ::= { ansi-X9-62 fieldType(1)}"

/-- (SEC 1, C.1) -/
def section_C_1'5.part1 : String := "ansi-X9-62 OBJECT IDENTIFIER ::= {
iso(1) member-body(2) us(840) 10045"

/-- (SEC 1, C.1) -/
def section_C_1'5.part2 : String := "}"

/-- All of it. -/
def section_C_1'5 : String := "\n\n".intercalate ([section_C_1'5.part1, section_C_1'5.part2])

/-- (SEC 1, C.1) -/
def section_C_1'6.part1 : String := "characteristic-two-field OBJECT IDENTIFIER ::= { id-fieldType 2 }
Characteristic-two ::= SEQUENCE {
m INTEGER, -- Field size 2^m
basis CHARACTERISTIC-TWO.&id({BasisTypes}),
parameters CHARACTERISTIC-TWO.&Type({BasisTypes}{@basis})"

/-- (SEC 1, C.1) -/
def section_C_1'6.part2 : String := "}"

/-- All of it. -/
def section_C_1'6 : String := "\n\n".intercalate ([section_C_1'6.part1, section_C_1'6.part2])

/-- (SEC 1, C.1) -/
def section_C_1'7 : String := "CHARACTERISTIC-TWO ::= TYPE-IDENTIFIER"

/-- (SEC 1, C.1) -/
def section_C_1'8.part1 : String := "BasisTypes CHARACTERISTIC-TWO ::= {
{ NULL IDENTIFIED BY gnBasis } |
{ Trinomial IDENTIFIED BY tpBasis } |
{ Pentanomial IDENTIFIED BY ppBasis },
..."

/-- (SEC 1, C.1) -/
def section_C_1'8.part2 : String := "}"

/-- All of it. -/
def section_C_1'8 : String := "\n\n".intercalate ([section_C_1'8.part1, section_C_1'8.part2])

/-- (SEC 1, C.1) -/
def section_C_1'9 : String := "gnBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 1 }
tpBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 2 }
ppBasis OBJECT IDENTIFIER ::= { id-characteristic-two-basis 3 }"

/-- (SEC 1, C.1) -/
def section_C_1'10.part1 : String := "id-characteristic-two-basis OBJECT IDENTIFIER ::= {
characteristic-two-field basisType(3)"

/-- (SEC 1, C.1) -/
def section_C_1'10.part2 : String := "}"

/-- All of it. -/
def section_C_1'10 : String := "\n\n".intercalate ([section_C_1'10.part1, section_C_1'10.part2])

/-- (SEC 1, C.1) -/
def section_C_1'11.part1 : String := "Trinomial ::= INTEGER
Pentanomial ::= SEQUENCE {
k1 INTEGER, -- k1 > 0
k2 INTEGER, -- k2 > k1
k3 INTEGER -- k3 > k2"

/-- (SEC 1, C.1) -/
def section_C_1'11.part2 : String := "}"

/-- All of it. -/
def section_C_1'11 : String := "\n\n".intercalate ([section_C_1'11.part1, section_C_1'11.part2])

/-- (SEC 1, C.1) -/
def section_C_1'12 : String := "FieldElement ::= OCTET STRING"

/-- (SEC 1, C.2) -/
def section_C_2.part1 : String := "ECDomainParameters{ECDOMAIN:IOSet} ::= CHOICE {
specified SpecifiedECDomain,
named ECDOMAIN.&id({IOSet}),
implicitCA NULL"

/-- (SEC 1, C.2) -/
def section_C_2.part2 : String := "}"

/-- All of it. -/
def section_C_2 : String := "\n\n".intercalate ([section_C_2.part1, section_C_2.part2])

/-- (SEC 1, C.2) -/
def section_C_2'1.part1 : String := "SpecifiedECDomain ::= SEQUENCE {
version SpecifiedECDomainVersion(ecdpVer1 | ecdpVer2 | ecdpVer3, ...),
fieldID FieldID {{FieldTypes}},
curve Curve,
base ECPoint,
order INTEGER,
cofactor INTEGER OPTIONAL,
hash HashAlgorithm OPTIONAL,
..."

/-- (SEC 1, C.2) -/
def section_C_2'1.part2 : String := "}"

/-- All of it. -/
def section_C_2'1 : String := "\n\n".intercalate ([section_C_2'1.part1, section_C_2'1.part2])

/-- (SEC 1, C.2) -/
def section_C_2'2.part1 : String := "SpecifiedECDomainVersion ::= INTEGER {
ecdpVer1(1),
ecdpVer2(2),
ecdpVer3(3)"

/-- (SEC 1, C.2) -/
def section_C_2'2.part2 : String := "}"

/-- All of it. -/
def section_C_2'2 : String := "\n\n".intercalate ([section_C_2'2.part1, section_C_2'2.part2])

/-- (SEC 1, C.2) -/
def section_C_2'3.part1 : String := "Curve ::= SEQUENCE {
a FieldElement,
b FieldElement,
seed BIT STRING OPTIONAL
-- Shall be present if used in SpecifiedECDomain
-- with version equal to ecdpVer2 or ecdpVer3"

/-- (SEC 1, C.2) -/
def section_C_2'3.part2 : String := "}"

/-- All of it. -/
def section_C_2'3 : String := "\n\n".intercalate ([section_C_2'3.part1, section_C_2'3.part2])

/-- (SEC 1, C.2) -/
def section_C_2'4 : String := "ECPoint ::= OCTET STRING"

/-- (SEC 1, C.2) -/
def section_C_2'5.part1 : String := "ECDOMAIN ::= CLASS {
&id OBJECT IDENTIFIER UNIQUE"

/-- (SEC 1, C.2) -/
def section_C_2'5.part2 : String := "}"

/-- (SEC 1, C.2) -/
def section_C_2'5.part3 : String := "WITH SYNTAX { ID &id }"

/-- All of it. -/
def section_C_2'5 : String := "\n\n".intercalate ([section_C_2'5.part1, section_C_2'5.part2, section_C_2'5.part3])

/-- (SEC 1, C.2) -/
def section_C_2'6.part1 : String := "SECGCurveNames ECDOMAIN::= {
...   -- named curves"

/-- (SEC 1, C.2) -/
def section_C_2'6.part2 : String := "}"

/-- All of it. -/
def section_C_2'6 : String := "\n\n".intercalate ([section_C_2'6.part1, section_C_2'6.part2])

/-- (SEC 1, C.2) -/
def section_C_2'7 : String := "HashAlgorithm ::= AlgorithmIdentifier {{ HashFunctions }}"

/-- (SEC 1, C.2) -/
def section_C_2'8 : String := "HashFunctions ALGORITHM ::= {
{OID sha-1 PARMS NULL } |
{OID id-sha224 PARMS NULL } |
{OID id-sha256 PARMS NULL } |
{OID id-sha384 PARMS NULL } |
{OID id-sha512 PARMS NULL } ,
...   -- Additional hash functions may be added in the future -- }"

/-- (SEC 1, C.2) -/
def section_C_2'9 : String := "sha-1 OBJECT IDENTIFIER ::= {iso(1) identified-organization(3)
oiw(14) secsig(3) algorithm(2) 26}
id-sha OBJECT IDENTIFIER ::= { joint-iso-itu-t(2) country(16) us(840)
organization(1) gov(101) csor(3) nistalgorithm(4) hashalgs(2) }
id-sha224 OBJECT IDENTIFIER ::= { id-sha 4 }
id-sha256 OBJECT IDENTIFIER ::= { id-sha 1 }
id-sha384 OBJECT IDENTIFIER ::= { id-sha 2 }
id-sha512 OBJECT IDENTIFIER ::= { id-sha 3 }"

/-- (SEC 1, C.3) -/
def section_C_3.part1 : String := "SubjectPublicKeyInfo ::= SEQUENCE {
algorithm AlgorithmIdentifier {{ECPKAlgorithms}} (WITH COMPONENTS
{algorithm, parameters}) ,
subjectPublicKey BIT STRING"

/-- (SEC 1, C.3) -/
def section_C_3.part2 : String := "}"

/-- All of it. -/
def section_C_3 : String := "\n\n".intercalate ([section_C_3.part1, section_C_3.part2])

/-- (SEC 1, C.3) -/
def section_C_3'1.part1 : String := "AlgorithmIdentifier{ ALGORITHM:IOSet } ::= SEQUENCE {
algorithm ALGORITHM.&id({IOSet}),
parameters ALGORITHM.&Type({IOSet}{@algorithm}) OPTIONAL"

/-- (SEC 1, C.3) -/
def section_C_3'1.part2 : String := "}"

/-- All of it. -/
def section_C_3'1 : String := "\n\n".intercalate ([section_C_3'1.part1, section_C_3'1.part2])

/-- (SEC 1, C.3) -/
def section_C_3'2.part1 : String := "ALGORITHM ::= CLASS {
&id OBJECT IDENTIFIER UNIQUE,
&Type OPTIONAL"

/-- (SEC 1, C.3) -/
def section_C_3'2.part2 : String := "}"

/-- (SEC 1, C.3) -/
def section_C_3'2.part3 : String := "WITH SYNTAX { OID &id [PARMS &Type] }"

/-- (SEC 1, C.3) -/
def section_C_3'2.part4 : String := "ECPKAlgorithms ALGORITHM ::= {
ecPublicKeyType |
ecPublicKeyTypeRestricted |
ecPublicKeyTypeSupplemented |
{OID ecdh PARMS ECDomainParameters {{SECGCurveNames}}} |
{OID ecmqv PARMS ECDomainParameters {{SECGCurveNames}}},
..."

/-- (SEC 1, C.3) -/
def section_C_3'2.part5 : String := "}"

/-- (SEC 1, C.3) -/
def section_C_3'2.part6 : String := "ecPublicKeyType ALGORITHM ::= {
OID id-ecPublicKey PARMS ECDomainParameters {{SECGCurveNames}}"

/-- (SEC 1, C.3) -/
def section_C_3'2.part7 : String := "}"

/-- All of it. -/
def section_C_3'2 : String := "\n\n".intercalate ([section_C_3'2.part1, section_C_3'2.part2, section_C_3'2.part3, section_C_3'2.part4, section_C_3'2.part5, section_C_3'2.part6, section_C_3'2.part7])

/-- (SEC 1, C.3) -/
def section_C_3'3 : String := "id-ecPublicKey OBJECT IDENTIFIER ::= { id-publicKeyType 1 }"

/-- (SEC 1, C.3) -/
def section_C_3'4 : String := "id-publicKeyType OBJECT IDENTIFIER ::= { ansi-X9-62 keyType(2) }"

/-- (SEC 1, C.3) -/
def section_C_3'5.part1 : String := "ecPublicKeyTypeRestricted ALGORITHM ::= {
OID id-ecPublicKeyTypeRestricted PARMS ECPKRestrictions"

/-- (SEC 1, C.3) -/
def section_C_3'5.part2 : String := "}"

/-- All of it. -/
def section_C_3'5 : String := "\n\n".intercalate ([section_C_3'5.part1, section_C_3'5.part2])

/-- (SEC 1, C.3) -/
def section_C_3'6 : String := "id-ecPublicKeyTypeRestricted OBJECT IDENTIFIER ::= {
id-publicKeyType restricted(2) }"

/-- (SEC 1, C.3) -/
def section_C_3'7.part1 : String := "ECPKRestrictions ::= SEQUENCE {
ecDomain ECDomainParameters {{ SECGCurveNames }},
eccAlgorithms ECCAlgorithms"

/-- (SEC 1, C.3) -/
def section_C_3'7.part2 : String := "}"

/-- All of it. -/
def section_C_3'7 : String := "\n\n".intercalate ([section_C_3'7.part1, section_C_3'7.part2])

/-- (SEC 1, C.3) -/
def section_C_3'8 : String := "ECCAlgorithms ::= SEQUENCE OF ECCAlgorithm"

/-- (SEC 1, C.3) -/
def section_C_3'9 : String := "ECCAlgorithm ::= AlgorithmIdentifier {{ECCAlgorithmSet}}"

/-- (SEC 1, C.3) -/
def section_C_3'10.part1 : String := "ecPublicKeyTypeSupplemented ALGORITHM ::= {
OID id-ecPublicKeyTypeSupplemented PARMS ECPKSupplements"

/-- (SEC 1, C.3) -/
def section_C_3'10.part2 : String := "}"

/-- All of it. -/
def section_C_3'10 : String := "\n\n".intercalate ([section_C_3'10.part1, section_C_3'10.part2])

/-- (SEC 1, C.3) -/
def section_C_3'11 : String := "secg-scheme OBJECT IDENTIFIER ::= { iso(1)
identified-organization(3) certicom(132) schemes(1) }
id-ecPublicKeyTypeSupplemented OBJECT IDENTIFIER ::= {
secg-scheme supplementalPoints(0) }"

/-- (SEC 1, C.3) -/
def section_C_3'12 : String := "ECPKSupplements ::= SEQUENCE {
ecDomain ECDomainParameters {{ SECGCurveNames }},
eccAlgorithms ECCAlgorithms,
eccSupplements ECCSupplements }"

/-- (SEC 1, C.3) -/
def section_C_3'13.part1 : String := "ECCSupplements ::= CHOICE {
namedMultiples [0] NamedMultiples,
specifiedMultiples [1] SpecifiedMultiples"

/-- (SEC 1, C.3) -/
def section_C_3'13.part2 : String := "}"

/-- (SEC 1, C.3) -/
def section_C_3'13.part3 : String := "NamedMultiples ::= SEQUENCE {
multiples OBJECT IDENTIFIER,
points SEQUENCE OF ECPoint }
SpecifiedMultiples ::= SEQUENCE OF SEQUENCE {
multiple INTEGER,
point ECPoint }"

/-- All of it. -/
def section_C_3'13 : String := "\n\n".intercalate ([section_C_3'13.part1, section_C_3'13.part2, section_C_3'13.part3])

/-- (SEC 1, C.4) -/
def section_C_4.part1 : String := "ECPrivateKey ::= SEQUENCE {
version INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
privateKey OCTET STRING,
parameters [0] ECDomainParameters {{ SECGCurveNames }} OPTIONAL,
publicKey [1] BIT STRING OPTIONAL"

/-- (SEC 1, C.4) -/
def section_C_4.part2 : String := "}"

/-- All of it. -/
def section_C_4 : String := "\n\n".intercalate ([section_C_4.part1, section_C_4.part2])

/-- (SEC 1, C.5) -/
def section_C_5 : String := "ecdsa-with-SHA1 OBJECT IDENTIFIER ::= { id-ecSigType sha1(1)}
ecdsa-with-Recommended OBJECT IDENTIFIER ::= { id-ecSigType recommended(2) }
ecdsa-with-Specified OBJECT IDENTIFIER ::= { id-ecSigType specified(3)}
ecdsa-with-Sha224 OBJECT IDENTIFIER ::= { id-ecSigType specified(3) 1 }
ecdsa-with-Sha256 OBJECT IDENTIFIER ::= { id-ecSigType specified(3) 2 }
ecdsa-with-Sha384 OBJECT IDENTIFIER ::= { id-ecSigType specified(3) 3 }
ecdsa-with-Sha512 OBJECT IDENTIFIER ::= { id-ecSigType specified(3) 4 }
id-ecSigType OBJECT IDENTIFIER ::= { ansi-X9-62 signatures(4) }"

/-- (SEC 1, C.5) -/
def section_C_5'1.part1 : String := "ECDSAAlgorithmSet ALGORITHM ::= {
{OID ecdsa-with-SHA1 PARMS NULL} |
{OID ecdsa-with-Recommended PARMS NULL} |
{OID ecdsa-with-Specified PARMS HashAlgorithm } |
{OID ecdsa-with-Sha224 PARMS NULL} |
{OID ecdsa-with-Sha256 PARMS NULL} |
{OID ecdsa-with-Sha384 PARMS NULL} |
{OID ecdsa-with-Sha512 PARMS NULL} ,
...   -- More algorithms need to be added"

/-- (SEC 1, C.5) -/
def section_C_5'1.part2 : String := "}"

/-- All of it. -/
def section_C_5'1 : String := "\n\n".intercalate ([section_C_5'1.part1, section_C_5'1.part2])

/-- (SEC 1, C.5) -/
def section_C_5'2.part1 : String := "ECCAlgorithmSet ALGORITHM ::= {
ECDSAAlgorithmSet |
ECDHAlgorithmSet |
ECMQVAlgorithmSet |
ECIESAlgorithmSet |
ECWKTAlgorithmSet ,
..."

/-- (SEC 1, C.5) -/
def section_C_5'2.part2 : String := "}"

/-- All of it. -/
def section_C_5'2 : String := "\n\n".intercalate ([section_C_5'2.part1, section_C_5'2.part2])

/-- (SEC 1, C.5) -/
def section_C_5'3.part1 : String := "ECDHAlgorithmSet ALGORITHM ::= {
{OID dhSinglePass-stdDH-sha1kdf PARMS NULL} |
{OID dhSinglePass-cofactorDH-sha1kdf PARMS NULL} |
{OID dhSinglePass-cofactorDH-recommendedKDF} |
{OID dhSinglePass-cofactorDH-specifiedKDF PARMS KeyDerivationFunction} |
{OID ecdh} |
{OID dhSinglePass-stdDH-sha256kdf-scheme} |
{OID dhSinglePass-stdDH-sha384kdf-scheme} |
{OID dhSinglePass-stdDH-sha224kdf-scheme} |
{OID dhSinglePass-stdDH-sha512kdf-scheme} |
{OID dhSinglePass-cofactorDH-sha256kdf-scheme} |
{OID dhSinglePass-cofactorDH-sha384kdf-scheme} |
{OID dhSinglePass-cofactorDH-sha224kdf-scheme} |
{OID dhSinglePass-cofactorDH-sha512kdf-scheme} ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'3.part2 : String := "}"

/-- All of it. -/
def section_C_5'3 : String := "\n\n".intercalate ([section_C_5'3.part1, section_C_5'3.part2])

/-- (SEC 1, C.5) -/
def section_C_5'4.part1 : String := "ECMQVAlgorithmSet ALGORITHM ::= {
{OID mqvSinglePass-sha1kdf} |
{OID mqvSinglePass-recommendedKDF} |
{OID mqvSinglePass-specifiedKDF PARMS KeyDerivationFunction} |
{OID mqvFull-sha1kdf} |
{OID mqvFull-recommendedKDF} |
{OID mqvFull-specifiedKDF PARMS KeyDerivationFunction} |
{OID ecmqv} |
{OID mqvSinglePass-sha256kdf-scheme } |
{OID mqvSinglePass-sha384kdf-scheme } |
{OID mqvSinglePass-sha224kdf-scheme } |
{OID mqvSinglePass-sha512kdf-scheme } |
{OID mqvFull-sha256kdf-scheme } |
{OID mqvFull-sha384kdf-scheme } |
{OID mqvFull-sha224kdf-scheme } |
{OID mqvFull-sha512kdf-scheme } ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'4.part2 : String := "}"

/-- All of it. -/
def section_C_5'4 : String := "\n\n".intercalate ([section_C_5'4.part1, section_C_5'4.part2])

/-- (SEC 1, C.5) -/
def section_C_5'5 : String := "x9-63-scheme OBJECT IDENTIFIER ::= { iso(1) member-body(2)
us(840) ansi-x9-63(63) schemes(0) }
dhSinglePass-stdDH-sha1kdf OBJECT IDENTIFIER ::= {x9-63-scheme 2}
dhSinglePass-cofactorDH-sha1kdf OBJECT IDENTIFIER ::= {x9-63-scheme 3}
mqvSinglePass-sha1kdf OBJECT IDENTIFIER ::= {x9-63-scheme 16}
mqvFull-sha1kdf OBJECT IDENTIFIER ::= {x9-63-scheme 17}
dhSinglePass-cofactorDH-recommendedKDF OBJECT IDENTIFIER ::= {secg-scheme 1}
dhSinglePass-cofactorDH-specifiedKDF OBJECT IDENTIFIER ::= {secg-scheme 2}
ecdh OBJECT IDENTIFIER ::= {secg-scheme 12}
dhSinglePass-stdDH-sha256kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 11 1}
dhSinglePass-stdDH-sha384kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 11 2}
dhSinglePass-stdDH-sha224kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 11 0}
dhSinglePass-stdDH-sha512kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 11 3}
dhSinglePass-cofactorDH-sha256kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 14 1}
dhSinglePass-cofactorDH-sha384kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 14 2}
dhSinglePass-cofactorDH-sha224kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 14 0}
dhSinglePass-cofactorDH-sha512kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 14 3}
mqvSinglePass-recommendedKDF OBJECT IDENTIFIER ::= {secg-scheme 3}
mqvSinglePass-specifiedKDF OBJECT IDENTIFIER ::= {secg-scheme 4}
mqvFull-recommendedKDF OBJECT IDENTIFIER ::= {secg-scheme 5}
mqvFull-specifiedKDF OBJECT IDENTIFIER ::= {secg-scheme 6}
ecmqv OBJECT IDENTIFIER ::= {secg-scheme 13}
mqvSinglePass-sha256kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 15 1}
mqvSinglePass-sha384kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 15 2}
mqvSinglePass-sha224kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 15 0}
mqvSinglePass-sha512kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 15 3}
mqvFull-sha256kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 16 1}
mqvFull-sha384kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 16 2}
mqvFull-sha224kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 16 0}
mqvFull-sha512kdf-scheme OBJECT IDENTIFIER ::= {secg-scheme 16 3}"

/-- (SEC 1, C.5) -/
def section_C_5'6.part1 : String := "KeyDerivationFunction ::= AlgorithmIdentifier {{KDFSet}}
KDFSet ALGORITHM ::= {
{OID x9-63-kdf PARMS HashAlgorithm } |
{OID nist-concatenation-kdf PARMS HashAlgorithm } |
{OID tls-kdf PARMS HashAlgorithm } |
{OID ikev2-kdf PARMS HashAlgorithm } ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'6.part2 : String := "}"

/-- (SEC 1, C.5) -/
def section_C_5'6.part3 : String := "x9-63-kdf OBJECT IDENTIFIER ::= {secg-scheme 17 0}
nist-concatenation-kdf OBJECT IDENTIFIER ::= {secg-scheme 17 1}
tls-kdf OBJECT IDENTIFIER ::= {secg-scheme 17 2}
ikev2-kdf OBJECT IDENTIFIER ::= {secg-scheme 17 3}"

/-- All of it. -/
def section_C_5'6 : String := "\n\n".intercalate ([section_C_5'6.part1, section_C_5'6.part2, section_C_5'6.part3])

/-- (SEC 1, C.5) -/
def section_C_5'7.part1 : String := "ECIESAlgorithmSet ALGORITHM ::= {
{OID ecies-recommendedParameters} |
{OID ecies-specifiedParameters PARMS ECIESParameters} ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'7.part2 : String := "}"

/-- All of it. -/
def section_C_5'7 : String := "\n\n".intercalate ([section_C_5'7.part1, section_C_5'7.part2])

/-- (SEC 1, C.5) -/
def section_C_5'8 : String := "ecies-recommendedParameters OBJECT IDENTIFIER ::= {secg-scheme 7}
ecies-specifiedParameters OBJECT IDENTIFIER ::= {secg-scheme 8}"

/-- (SEC 1, C.5) -/
def section_C_5'9.part1 : String := "ECIESParameters ::= SEQUENCE {
kdf [0] KeyDerivationFunction OPTIONAL,
sym [1] SymmetricEncryption OPTIONAL,
mac [2] MessageAuthenticationCode OPTIONAL"

/-- (SEC 1, C.5) -/
def section_C_5'9.part2 : String := "}"

/-- (SEC 1, C.5) -/
def section_C_5'9.part3 : String := "SymmetricEncryption ::= AlgorithmIdentifier {{SYMENCSet}}
MessageAuthenticationCode ::= AlgorithmIdentifier {{MACSet}}
SYMENCSet ALGORITHM ::= {
{ OID xor-in-ecies } |
{ OID tdes-cbc-in-ecies } |
{ OID aes128-cbc-in-ecies } |
{ OID aes192-cbc-in-ecies } |
{ OID aes256-cbc-in-ecies } |
{ OID aes128-ctr-in-ecies } |
{ OID aes192-ctr-in-ecies } |
{ OID aes256-ctr-in-ecies } ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'9.part4 : String := "}"

/-- (SEC 1, C.5) -/
def section_C_5'9.part5 : String := "MACSet ALGORITHM ::= {
{ OID hmac-full-ecies PARMS HashAlgorithm} |
{ OID hmac-half-ecies PARMS HashAlgorithm} |
{ OID cmac-aes128-ecies } |
{ OID cmac-aes192-ecies } |
{ OID cmac-aes256-ecies } ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'9.part6 : String := "}"

/-- (SEC 1, C.5) -/
def section_C_5'9.part7 : String := "xor-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 18 }
tdes-cbc-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 19 }
aes128-cbc-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 20 0 }
aes192-cbc-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 20 1 }
aes256-cbc-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 20 2 }
aes128-ctr-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 21 0 }
aes192-ctr-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 21 1 }
aes256-ctr-in-ecies OBJECT IDENTIFIER ::= {secg-scheme 21 2 }
hmac-full-ecies OBJECT IDENTIFIER ::= {secg-scheme 22 }
hmac-half-ecies OBJECT IDENTIFIER ::= {secg-scheme 23 }
cmac-aes128-ecies OBJECT IDENTIFIER ::= {secg-scheme 24 0 }
cmac-aes192-ecies OBJECT IDENTIFIER ::= {secg-scheme 24 1 }
cmac-aes256-ecies OBJECT IDENTIFIER ::= {secg-scheme 24 2 }"

/-- All of it. -/
def section_C_5'9 : String := "\n\n".intercalate ([section_C_5'9.part1, section_C_5'9.part2, section_C_5'9.part3, section_C_5'9.part4, section_C_5'9.part5, section_C_5'9.part6, section_C_5'9.part7])

/-- (SEC 1, C.5) -/
def section_C_5'10.part1 : String := "ECWKTAlgorithmSet ALGORITHM ::= {
{OID ecwkt-recommendedParameters} |
{OID ecwkt-specifiedParameters PARMS ECWKTParameters} ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'10.part2 : String := "}"

/-- All of it. -/
def section_C_5'10 : String := "\n\n".intercalate ([section_C_5'10.part1, section_C_5'10.part2])

/-- (SEC 1, C.5) -/
def section_C_5'11 : String := "ecwkt-recommendedParameters OBJECT IDENTIFIER ::= {secg-scheme 9}
ecwkt-specifiedParameters OBJECT IDENTIFIER ::= {secg-scheme 10}"

/-- (SEC 1, C.5) -/
def section_C_5'12.part1 : String := "ECWKTParameters ::= SEQUENCE {
kdf [0] KeyDerivationFunction OPTIONAL,
wrap [1] KeyWrapFunction OPTIONAL"

/-- (SEC 1, C.5) -/
def section_C_5'12.part2 : String := "}"

/-- (SEC 1, C.5) -/
def section_C_5'12.part3 : String := "KeyWrapFunction ::= AlgorithmIdentifier {{KeyWrapSet}}
KeyWrapSet ALGORITHM ::= {
{ OID aes128-key-wrap } |
{ OID aes192-key-wrap } |
{ OID aes256-key-wrap } ,
...   -- Future combinations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'12.part4 : String := "}"

/-- (SEC 1, C.5) -/
def section_C_5'12.part5 : String := "aes128-key-wrap OBJECT IDENTIFIER ::= {secg-scheme 25 0 }
aes192-key-wrap OBJECT IDENTIFIER ::= {secg-scheme 25 1 }
aes256-key-wrap OBJECT IDENTIFIER ::= {secg-scheme 25 2 }"

/-- All of it. -/
def section_C_5'12 : String := "\n\n".intercalate ([section_C_5'12.part1, section_C_5'12.part2, section_C_5'12.part3, section_C_5'12.part4, section_C_5'12.part5])

/-- (SEC 1, C.5) -/
def section_C_5'13.part1 : String := "ECDSA-Signature ::= CHOICE {
two-ints-plus ECDSA-Sig-Value,
point-int [0] ECDSA-Full-R,
...   -- Future representations may be added"

/-- (SEC 1, C.5) -/
def section_C_5'13.part2 : String := "}"

/-- All of it. -/
def section_C_5'13 : String := "\n\n".intercalate ([section_C_5'13.part1, section_C_5'13.part2])

/-- (SEC 1, C.5) -/
def section_C_5'14.part1 : String := "ECDSA-Sig-Value ::= SEQUENCE {
r INTEGER,
s INTEGER,
a INTEGER OPTIONAL,
y CHOICE { b BOOLEAN, f FieldElement } OPTIONAL"

/-- (SEC 1, C.5) -/
def section_C_5'14.part2 : String := "}"

/-- All of it. -/
def section_C_5'14 : String := "\n\n".intercalate ([section_C_5'14.part1, section_C_5'14.part2])

/-- (SEC 1, C.5) -/
def section_C_5'15.part1 : String := "ECDSA-Full-R ::= SEQUENCE {
r ECPoint,
s INTEGER"

/-- (SEC 1, C.5) -/
def section_C_5'15.part2 : String := "}"

/-- All of it. -/
def section_C_5'15 : String := "\n\n".intercalate ([section_C_5'15.part1, section_C_5'15.part2])

/-- (SEC 1, C.5) -/
def section_C_5'16.part1 : String := "ECIES-Ciphertext-Value ::= SEQUENCE {
ephemeralPublicKey ECPoint,
symmetricCiphertext OCTET STRING,
macTag OCTET STRING"

/-- (SEC 1, C.5) -/
def section_C_5'16.part2 : String := "}"

/-- All of it. -/
def section_C_5'16 : String := "\n\n".intercalate ([section_C_5'16.part1, section_C_5'16.part2])

/-- (SEC 1, C.7) -/
def section_C_7.part1 : String := "SEC1-PDU ::= CHOICE {
privateKey [0] ECPrivateKey,
spki [1] SubjectPublicKeyInfo,
ecdsa [2] ECDSA-Signature,
ecies [3] ECIES-Ciphertext-Value,
sharedinfo [4] ASN1SharedInfo,
..."

/-- (SEC 1, C.7) -/
def section_C_7.part2 : String := "}"

/-- All of it. -/
def section_C_7 : String := "\n\n".intercalate ([section_C_7.part1, section_C_7.part2])

end Crypto.Pieces.Sec1
