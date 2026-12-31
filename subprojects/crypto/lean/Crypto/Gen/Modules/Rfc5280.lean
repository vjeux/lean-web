/-!
# The modules of RFC 5280

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5280

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part1 : String := "PKIX1Explicit88 { iso(1) identified-organization(3) dod(6) internet(1)
  security(5) mechanisms(5) pkix(7) id-mod(0) id-pkix1-explicit(18) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part2 : String := "DEFINITIONS EXPLICIT TAGS ::="

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part3 : String := "BEGIN"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part4 : String := "-- EXPORTS ALL --"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part5 : String := "-- IMPORTS NONE --"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part6 : String := "-- UNIVERSAL Types defined in 1993 and 1998 ASN.1
-- and required by this specification"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part7 : String := "UniversalString ::= [UNIVERSAL 28] IMPLICIT OCTET STRING
        -- UniversalString is defined in ASN.1:1993"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part8 : String := "BMPString ::= [UNIVERSAL 30] IMPLICIT OCTET STRING
      -- BMPString is the subtype of UniversalString and models
      -- the Basic Multilingual Plane of ISO/IEC 10646"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part9 : String := "UTF8String ::= [UNIVERSAL 12] IMPLICIT OCTET STRING
      -- The content of this type conforms to RFC 3629."

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part10 : String := "-- PKIX specific OIDs"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part11 : String := "id-pkix  OBJECT IDENTIFIER  ::=
         { iso(1) identified-organization(3) dod(6) internet(1)
                    security(5) mechanisms(5) pkix(7) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part12 : String := "-- PKIX arcs"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part13 : String := "id-pe OBJECT IDENTIFIER ::= { id-pkix 1 }
        -- arc for private certificate extensions
id-qt OBJECT IDENTIFIER ::= { id-pkix 2 }
        -- arc for policy qualifier types
id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }
        -- arc for extended key purpose OIDS
id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }
        -- arc for access descriptors"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part14 : String := "-- policyQualifierIds for Internet policy qualifiers"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part15 : String := "id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
      -- OID for CPS qualifier
id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }
      -- OID for user notice qualifier"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part16 : String := "-- access descriptor definitions"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part17 : String := "id-ad-ocsp         OBJECT IDENTIFIER ::= { id-ad 1 }
id-ad-caIssuers    OBJECT IDENTIFIER ::= { id-ad 2 }
id-ad-timeStamping OBJECT IDENTIFIER ::= { id-ad 3 }
id-ad-caRepository OBJECT IDENTIFIER ::= { id-ad 5 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part18 : String := "-- attribute data types"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part19 : String := "Attribute               ::= SEQUENCE {
      type             AttributeType,
      values    SET OF AttributeValue }
            -- at least one value is required"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part20 : String := "AttributeType           ::= OBJECT IDENTIFIER"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part21 : String := "AttributeValue          ::= ANY -- DEFINED BY AttributeType"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part22 : String := "AttributeTypeAndValue   ::= SEQUENCE {
        type    AttributeType,
        value   AttributeValue }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part23 : String := "-- suggested naming attributes: Definition of the following
--   information object set may be augmented to meet local
--   requirements.  Note that deleting members of the set may
--   prevent interoperability with conforming implementations.
-- presented in pairs: the AttributeType followed by the
--   type definition for the corresponding AttributeValue"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part24 : String := "-- Arc for standard naming attributes"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part25 : String := "id-at OBJECT IDENTIFIER ::= { joint-iso-ccitt(2) ds(5) 4 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part26 : String := "-- Naming attributes of type X520name"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part27 : String := "id-at-name                AttributeType ::= { id-at 41 }
id-at-surname             AttributeType ::= { id-at  4 }
id-at-givenName           AttributeType ::= { id-at 42 }
id-at-initials            AttributeType ::= { id-at 43 }
id-at-generationQualifier AttributeType ::= { id-at 44 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part28 : String := "-- Naming attributes of type X520Name:
--   X520name ::= DirectoryString (SIZE (1..ub-name))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part29 : String := "-- Expanded to avoid parameterized type:
X520name ::= CHOICE {
      teletexString     TeletexString   (SIZE (1..ub-name)),
      printableString   PrintableString (SIZE (1..ub-name)),
      universalString   UniversalString (SIZE (1..ub-name)),
      utf8String        UTF8String      (SIZE (1..ub-name)),
      bmpString         BMPString       (SIZE (1..ub-name)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part30 : String := "-- Naming attributes of type X520CommonName"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part31 : String := "id-at-commonName        AttributeType ::= { id-at 3 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part32 : String := "-- Naming attributes of type X520CommonName:
--   X520CommonName ::= DirectoryName (SIZE (1..ub-common-name))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part33 : String := "-- Expanded to avoid parameterized type:
X520CommonName ::= CHOICE {
      teletexString     TeletexString   (SIZE (1..ub-common-name)),
      printableString   PrintableString (SIZE (1..ub-common-name)),
      universalString   UniversalString (SIZE (1..ub-common-name)),
      utf8String        UTF8String      (SIZE (1..ub-common-name)),
      bmpString         BMPString       (SIZE (1..ub-common-name)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part34 : String := "-- Naming attributes of type X520LocalityName"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part35 : String := "id-at-localityName      AttributeType ::= { id-at 7 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part36 : String := "-- Naming attributes of type X520LocalityName:
--   X520LocalityName ::= DirectoryName (SIZE (1..ub-locality-name))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part37 : String := "-- Expanded to avoid parameterized type:
X520LocalityName ::= CHOICE {
      teletexString     TeletexString   (SIZE (1..ub-locality-name)),
      printableString   PrintableString (SIZE (1..ub-locality-name)),
      universalString   UniversalString (SIZE (1..ub-locality-name)),
      utf8String        UTF8String      (SIZE (1..ub-locality-name)),
      bmpString         BMPString       (SIZE (1..ub-locality-name)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part38 : String := "-- Naming attributes of type X520StateOrProvinceName"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part39 : String := "id-at-stateOrProvinceName AttributeType ::= { id-at 8 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part40 : String := "-- Naming attributes of type X520StateOrProvinceName:
--   X520StateOrProvinceName ::= DirectoryName (SIZE (1..ub-state-name))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part41 : String := "-- Expanded to avoid parameterized type:
X520StateOrProvinceName ::= CHOICE {
      teletexString     TeletexString   (SIZE (1..ub-state-name)),
      printableString   PrintableString (SIZE (1..ub-state-name)),
      universalString   UniversalString (SIZE (1..ub-state-name)),
      utf8String        UTF8String      (SIZE (1..ub-state-name)),
      bmpString         BMPString       (SIZE (1..ub-state-name)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part42 : String := "-- Naming attributes of type X520OrganizationName"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part43 : String := "id-at-organizationName  AttributeType ::= { id-at 10 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part44 : String := "-- Naming attributes of type X520OrganizationName:
--   X520OrganizationName ::=
--          DirectoryName (SIZE (1..ub-organization-name))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part45 : String := "-- Expanded to avoid parameterized type:
X520OrganizationName ::= CHOICE {
      teletexString     TeletexString
                          (SIZE (1..ub-organization-name)),
      printableString   PrintableString
                          (SIZE (1..ub-organization-name)),
      universalString   UniversalString
                          (SIZE (1..ub-organization-name)),
      utf8String        UTF8String
                          (SIZE (1..ub-organization-name)),
      bmpString         BMPString
                          (SIZE (1..ub-organization-name))  }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part46 : String := "-- Naming attributes of type X520OrganizationalUnitName"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part47 : String := "id-at-organizationalUnitName AttributeType ::= { id-at 11 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part48 : String := "-- Naming attributes of type X520OrganizationalUnitName:
--   X520OrganizationalUnitName ::=
--          DirectoryName (SIZE (1..ub-organizational-unit-name))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part49 : String := "-- Expanded to avoid parameterized type:
X520OrganizationalUnitName ::= CHOICE {
      teletexString     TeletexString
                          (SIZE (1..ub-organizational-unit-name)),
      printableString   PrintableString
                          (SIZE (1..ub-organizational-unit-name)),
      universalString   UniversalString
                          (SIZE (1..ub-organizational-unit-name)),
      utf8String        UTF8String
                          (SIZE (1..ub-organizational-unit-name)),
      bmpString         BMPString
                          (SIZE (1..ub-organizational-unit-name)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part50 : String := "-- Naming attributes of type X520Title"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part51 : String := "id-at-title             AttributeType ::= { id-at 12 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part52 : String := "-- Naming attributes of type X520Title:
--   X520Title ::= DirectoryName (SIZE (1..ub-title))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part53 : String := "-- Expanded to avoid parameterized type:
X520Title ::= CHOICE {
      teletexString     TeletexString   (SIZE (1..ub-title)),
      printableString   PrintableString (SIZE (1..ub-title)),
      universalString   UniversalString (SIZE (1..ub-title)),
      utf8String        UTF8String      (SIZE (1..ub-title)),
      bmpString         BMPString       (SIZE (1..ub-title)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part54 : String := "-- Naming attributes of type X520dnQualifier"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part55 : String := "id-at-dnQualifier       AttributeType ::= { id-at 46 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part56 : String := "X520dnQualifier ::=     PrintableString"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part57 : String := "-- Naming attributes of type X520countryName (digraph from IS 3166)"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part58 : String := "id-at-countryName       AttributeType ::= { id-at 6 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part59 : String := "X520countryName ::=     PrintableString (SIZE (2))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part60 : String := "-- Naming attributes of type X520SerialNumber"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part61 : String := "id-at-serialNumber      AttributeType ::= { id-at 5 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part62 : String := "X520SerialNumber ::=    PrintableString (SIZE (1..ub-serial-number))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part63 : String := "-- Naming attributes of type X520Pseudonym"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part64 : String := "id-at-pseudonym         AttributeType ::= { id-at 65 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part65 : String := "-- Naming attributes of type X520Pseudonym:
--   X520Pseudonym ::= DirectoryName (SIZE (1..ub-pseudonym))
--"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part66 : String := "-- Expanded to avoid parameterized type:
X520Pseudonym ::= CHOICE {
   teletexString     TeletexString   (SIZE (1..ub-pseudonym)),
   printableString   PrintableString (SIZE (1..ub-pseudonym)),
   universalString   UniversalString (SIZE (1..ub-pseudonym)),
   utf8String        UTF8String      (SIZE (1..ub-pseudonym)),
   bmpString         BMPString       (SIZE (1..ub-pseudonym)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part67 : String := "-- Naming attributes of type DomainComponent (from RFC 4519)"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part68 : String := "id-domainComponent   AttributeType ::= { 0 9 2342 19200300 100 1 25 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part69 : String := "DomainComponent ::=  IA5String"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part70 : String := "-- Legacy attributes"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part71 : String := "pkcs-9 OBJECT IDENTIFIER ::=
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 9 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part72 : String := "id-emailAddress      AttributeType ::= { pkcs-9 1 }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part73 : String := "EmailAddress ::=     IA5String (SIZE (1..ub-emailaddress-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part74 : String := "-- naming data types --"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part75 : String := "Name ::= CHOICE { -- only one possibility for now --
      rdnSequence  RDNSequence }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part76 : String := "RDNSequence ::= SEQUENCE OF RelativeDistinguishedName"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part77 : String := "DistinguishedName ::=   RDNSequence"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part78 : String := "RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part79 : String := "-- Directory string type --"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part80 : String := "DirectoryString ::= CHOICE {
      teletexString       TeletexString   (SIZE (1..MAX)),
      printableString     PrintableString (SIZE (1..MAX)),
      universalString     UniversalString (SIZE (1..MAX)),
      utf8String          UTF8String      (SIZE (1..MAX)),
      bmpString           BMPString       (SIZE (1..MAX)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part81 : String := "-- certificate and CRL specific structures begin here"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part82 : String := "Certificate  ::=  SEQUENCE  {
     tbsCertificate       TBSCertificate,
     signatureAlgorithm   AlgorithmIdentifier,
     signature            BIT STRING  }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part83 : String := "TBSCertificate  ::=  SEQUENCE  {
     version         [0]  Version DEFAULT v1,
     serialNumber         CertificateSerialNumber,
     signature            AlgorithmIdentifier,
     issuer               Name,
     validity             Validity,
     subject              Name,
     subjectPublicKeyInfo SubjectPublicKeyInfo,
     issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part84 : String := "                          -- If present, version MUST be v2 or v3
     subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part85 : String := "                          -- If present, version MUST be v2 or v3
     extensions      [3]  Extensions OPTIONAL"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part86 : String := "                          -- If present, version MUST be v3 --  }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part87 : String := "Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part88 : String := "CertificateSerialNumber  ::=  INTEGER"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part89 : String := "Validity ::= SEQUENCE {
     notBefore      Time,
     notAfter       Time  }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part90 : String := "Time ::= CHOICE {
     utcTime        UTCTime,
     generalTime    GeneralizedTime }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part91 : String := "UniqueIdentifier  ::=  BIT STRING"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part92 : String := "SubjectPublicKeyInfo  ::=  SEQUENCE  {
     algorithm            AlgorithmIdentifier,
     subjectPublicKey     BIT STRING  }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part93 : String := "Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part94 : String := "Extension  ::=  SEQUENCE  {
     extnID      OBJECT IDENTIFIER,
     critical    BOOLEAN DEFAULT FALSE,
     extnValue   OCTET STRING
                 -- contains the DER encoding of an ASN.1 value
                 -- corresponding to the extension type identified
                 -- by extnID
     }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part95 : String := "-- CRL structures"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part96 : String := "CertificateList  ::=  SEQUENCE  {
     tbsCertList          TBSCertList,
     signatureAlgorithm   AlgorithmIdentifier,
     signature            BIT STRING  }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part97 : String := "TBSCertList  ::=  SEQUENCE  {
     version                 Version OPTIONAL,"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part98 : String := "                                   -- if present, MUST be v2
     signature               AlgorithmIdentifier,
     issuer                  Name,
     thisUpdate              Time,
     nextUpdate              Time OPTIONAL,
     revokedCertificates     SEQUENCE OF SEQUENCE  {
          userCertificate         CertificateSerialNumber,
          revocationDate          Time,
          crlEntryExtensions      Extensions OPTIONAL"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part99 : String := "                                   -- if present, version MUST be v2
                               }  OPTIONAL,
     crlExtensions           [0] Extensions OPTIONAL }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part100 : String := "                                   -- if present, version MUST be v2"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part101 : String := "-- Version, Time, CertificateSerialNumber, and Extensions were
-- defined earlier for use in the certificate structure"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part102 : String := "AlgorithmIdentifier  ::=  SEQUENCE  {
     algorithm               OBJECT IDENTIFIER,
     parameters              ANY DEFINED BY algorithm OPTIONAL  }
                                -- contains a value of the type
                                -- registered for use with the
                                -- algorithm object identifier value"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part103 : String := "-- X.400 address syntax starts here"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part104 : String := "ORAddress ::= SEQUENCE {
   built-in-standard-attributes BuiltInStandardAttributes,
   built-in-domain-defined-attributes
                   BuiltInDomainDefinedAttributes OPTIONAL,"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part105 : String := "   -- see also teletex-domain-defined-attributes
   extension-attributes ExtensionAttributes OPTIONAL }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part106 : String := "-- Built-in Standard Attributes"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part107 : String := "BuiltInStandardAttributes ::= SEQUENCE {
   country-name                  CountryName OPTIONAL,
   administration-domain-name    AdministrationDomainName OPTIONAL,
   network-address           [0] IMPLICIT NetworkAddress OPTIONAL,"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part108 : String := "     -- see also extended-network-address
   terminal-identifier       [1] IMPLICIT TerminalIdentifier OPTIONAL,
   private-domain-name       [2] PrivateDomainName OPTIONAL,
   organization-name         [3] IMPLICIT OrganizationName OPTIONAL,"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part109 : String := "     -- see also teletex-organization-name
   numeric-user-identifier   [4] IMPLICIT NumericUserIdentifier
                                 OPTIONAL,
   personal-name             [5] IMPLICIT PersonalName OPTIONAL,"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part110 : String := "     -- see also teletex-personal-name
   organizational-unit-names [6] IMPLICIT OrganizationalUnitNames
                                 OPTIONAL }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part111 : String := "     -- see also teletex-organizational-unit-names"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part112 : String := "CountryName ::= [APPLICATION 1] CHOICE {
   x121-dcc-code         NumericString
                           (SIZE (ub-country-name-numeric-length)),
   iso-3166-alpha2-code  PrintableString
                           (SIZE (ub-country-name-alpha-length)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part113 : String := "AdministrationDomainName ::= [APPLICATION 2] CHOICE {
   numeric   NumericString   (SIZE (0..ub-domain-name-length)),
   printable PrintableString (SIZE (0..ub-domain-name-length)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part114 : String := "NetworkAddress ::= X121Address  -- see also extended-network-address"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part115 : String := "X121Address ::= NumericString (SIZE (1..ub-x121-address-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part116 : String := "TerminalIdentifier ::= PrintableString (SIZE (1..ub-terminal-id-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part117 : String := "PrivateDomainName ::= CHOICE {
   numeric   NumericString   (SIZE (1..ub-domain-name-length)),
   printable PrintableString (SIZE (1..ub-domain-name-length)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part118 : String := "OrganizationName ::= PrintableString
                            (SIZE (1..ub-organization-name-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part119 : String := "  -- see also teletex-organization-name"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part120 : String := "NumericUserIdentifier ::= NumericString
                            (SIZE (1..ub-numeric-user-id-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part121 : String := "PersonalName ::= SET {
   surname     [0] IMPLICIT PrintableString
                    (SIZE (1..ub-surname-length)),
   given-name  [1] IMPLICIT PrintableString
                    (SIZE (1..ub-given-name-length)) OPTIONAL,
   initials    [2] IMPLICIT PrintableString
                    (SIZE (1..ub-initials-length)) OPTIONAL,
   generation-qualifier [3] IMPLICIT PrintableString
                    (SIZE (1..ub-generation-qualifier-length))
                    OPTIONAL }
  -- see also teletex-personal-name"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part122 : String := "OrganizationalUnitNames ::= SEQUENCE SIZE (1..ub-organizational-units)
                             OF OrganizationalUnitName
  -- see also teletex-organizational-unit-names"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part123 : String := "OrganizationalUnitName ::= PrintableString (SIZE
                    (1..ub-organizational-unit-name-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part124 : String := "-- Built-in Domain-defined Attributes"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part125 : String := "BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE
                    (1..ub-domain-defined-attributes) OF
                    BuiltInDomainDefinedAttribute"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part126 : String := "BuiltInDomainDefinedAttribute ::= SEQUENCE {
   type PrintableString (SIZE
                   (1..ub-domain-defined-attribute-type-length)),
   value PrintableString (SIZE
                   (1..ub-domain-defined-attribute-value-length)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part127 : String := "-- Extension Attributes"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part128 : String := "ExtensionAttributes ::= SET SIZE (1..ub-extension-attributes) OF
               ExtensionAttribute"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part129 : String := "ExtensionAttribute ::=  SEQUENCE {
   extension-attribute-type [0] IMPLICIT INTEGER
                   (0..ub-extension-attributes),
   extension-attribute-value [1]
                   ANY DEFINED BY extension-attribute-type }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part130 : String := "-- Extension types and attribute values"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part131 : String := "common-name INTEGER ::= 1"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part132 : String := "CommonName ::= PrintableString (SIZE (1..ub-common-name-length))
teletex-common-name INTEGER ::= 2"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part133 : String := "TeletexCommonName ::= TeletexString (SIZE (1..ub-common-name-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part134 : String := "teletex-organization-name INTEGER ::= 3"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part135 : String := "TeletexOrganizationName ::=
                TeletexString (SIZE (1..ub-organization-name-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part136 : String := "teletex-personal-name INTEGER ::= 4"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part137 : String := "TeletexPersonalName ::= SET {
   surname     [0] IMPLICIT TeletexString
                    (SIZE (1..ub-surname-length)),
   given-name  [1] IMPLICIT TeletexString
                    (SIZE (1..ub-given-name-length)) OPTIONAL,
   initials    [2] IMPLICIT TeletexString
                    (SIZE (1..ub-initials-length)) OPTIONAL,
   generation-qualifier [3] IMPLICIT TeletexString
                    (SIZE (1..ub-generation-qualifier-length))
                    OPTIONAL }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part138 : String := "teletex-organizational-unit-names INTEGER ::= 5"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part139 : String := "TeletexOrganizationalUnitNames ::= SEQUENCE SIZE
      (1..ub-organizational-units) OF TeletexOrganizationalUnitName"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part140 : String := "TeletexOrganizationalUnitName ::= TeletexString
                  (SIZE (1..ub-organizational-unit-name-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part141 : String := "pds-name INTEGER ::= 7"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part142 : String := "PDSName ::= PrintableString (SIZE (1..ub-pds-name-length))"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part143 : String := "physical-delivery-country-name INTEGER ::= 8"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part144 : String := "PhysicalDeliveryCountryName ::= CHOICE {
   x121-dcc-code NumericString (SIZE (ub-country-name-numeric-length)),
   iso-3166-alpha2-code PrintableString
                               (SIZE (ub-country-name-alpha-length)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part145 : String := "postal-code INTEGER ::= 9"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part146 : String := "PostalCode ::= CHOICE {
   numeric-code   NumericString (SIZE (1..ub-postal-code-length)),
   printable-code PrintableString (SIZE (1..ub-postal-code-length)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part147 : String := "physical-delivery-office-name INTEGER ::= 10
PhysicalDeliveryOfficeName ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part148 : String := "physical-delivery-office-number INTEGER ::= 11"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part149 : String := "PhysicalDeliveryOfficeNumber ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part150 : String := "extension-OR-address-components INTEGER ::= 12"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part151 : String := "ExtensionORAddressComponents ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part152 : String := "physical-delivery-personal-name INTEGER ::= 13"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part153 : String := "PhysicalDeliveryPersonalName ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part154 : String := "physical-delivery-organization-name INTEGER ::= 14"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part155 : String := "PhysicalDeliveryOrganizationName ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part156 : String := "extension-physical-delivery-address-components INTEGER ::= 15"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part157 : String := "ExtensionPhysicalDeliveryAddressComponents ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part158 : String := "unformatted-postal-address INTEGER ::= 16"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part159 : String := "UnformattedPostalAddress ::= SET {
   printable-address SEQUENCE SIZE (1..ub-pds-physical-address-lines)
        OF PrintableString (SIZE (1..ub-pds-parameter-length)) OPTIONAL,
   teletex-string TeletexString
        (SIZE (1..ub-unformatted-address-length)) OPTIONAL }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part160 : String := "street-address INTEGER ::= 17"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part161 : String := "StreetAddress ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part162 : String := "post-office-box-address INTEGER ::= 18"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part163 : String := "PostOfficeBoxAddress ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part164 : String := "poste-restante-address INTEGER ::= 19"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part165 : String := "PosteRestanteAddress ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part166 : String := "unique-postal-name INTEGER ::= 20"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part167 : String := "UniquePostalName ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part168 : String := "local-postal-attributes INTEGER ::= 21
LocalPostalAttributes ::= PDSParameter"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part169 : String := "PDSParameter ::= SET {
   printable-string PrintableString
                (SIZE(1..ub-pds-parameter-length)) OPTIONAL,
   teletex-string TeletexString
                (SIZE(1..ub-pds-parameter-length)) OPTIONAL }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part170 : String := "extended-network-address INTEGER ::= 22"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part171 : String := "ExtendedNetworkAddress ::= CHOICE {
   e163-4-address SEQUENCE {
      number      [0] IMPLICIT NumericString
                       (SIZE (1..ub-e163-4-number-length)),
      sub-address [1] IMPLICIT NumericString
                       (SIZE (1..ub-e163-4-sub-address-length))
                       OPTIONAL },
   psap-address   [0] IMPLICIT PresentationAddress }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part172 : String := "PresentationAddress ::= SEQUENCE {
    pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
    sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
    tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
    nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part173 : String := "terminal-type  INTEGER ::= 23"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part174 : String := "TerminalType ::= INTEGER {
   telex        (3),
   teletex      (4),
   g3-facsimile (5),
   g4-facsimile (6),
   ia5-terminal (7),
   videotex     (8) } (0..ub-integer-options)"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part175 : String := "-- Extension Domain-defined Attributes"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part176 : String := "teletex-domain-defined-attributes INTEGER ::= 6"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part177 : String := "TeletexDomainDefinedAttributes ::= SEQUENCE SIZE
   (1..ub-domain-defined-attributes) OF TeletexDomainDefinedAttribute"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part178 : String := "TeletexDomainDefinedAttribute ::= SEQUENCE {
        type TeletexString
               (SIZE (1..ub-domain-defined-attribute-type-length)),
        value TeletexString
               (SIZE (1..ub-domain-defined-attribute-value-length)) }"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part179 : String := "--  specifications of Upper Bounds MUST be regarded as mandatory
--  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
--  Upper Bounds"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part180 : String := "-- Upper Bounds
ub-name INTEGER ::= 32768
ub-common-name INTEGER ::= 64
ub-locality-name INTEGER ::= 128
ub-state-name INTEGER ::= 128
ub-organization-name INTEGER ::= 64
ub-organizational-unit-name INTEGER ::= 64
ub-title INTEGER ::= 64
ub-serial-number INTEGER ::= 64
ub-match INTEGER ::= 128
ub-emailaddress-length INTEGER ::= 255
ub-common-name-length INTEGER ::= 64
ub-country-name-alpha-length INTEGER ::= 2
ub-country-name-numeric-length INTEGER ::= 3
ub-domain-defined-attributes INTEGER ::= 4
ub-domain-defined-attribute-type-length INTEGER ::= 8
ub-domain-defined-attribute-value-length INTEGER ::= 128
ub-domain-name-length INTEGER ::= 16
ub-extension-attributes INTEGER ::= 256
ub-e163-4-number-length INTEGER ::= 15
ub-e163-4-sub-address-length INTEGER ::= 40
ub-generation-qualifier-length INTEGER ::= 3
ub-given-name-length INTEGER ::= 16
ub-initials-length INTEGER ::= 5
ub-integer-options INTEGER ::= 256
ub-numeric-user-id-length INTEGER ::= 32
ub-organization-name-length INTEGER ::= 64
ub-organizational-unit-name-length INTEGER ::= 32
ub-organizational-units INTEGER ::= 4
ub-pds-name-length INTEGER ::= 16
ub-pds-parameter-length INTEGER ::= 30
ub-pds-physical-address-lines INTEGER ::= 6
ub-postal-code-length INTEGER ::= 16
ub-pseudonym INTEGER ::= 128
ub-surname-length INTEGER ::= 40
ub-terminal-id-length INTEGER ::= 24
ub-unformatted-address-length INTEGER ::= 180
ub-x121-address-length INTEGER ::= 16"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part181 : String := "-- Note - upper bounds on string types, such as TeletexString, are
-- measured in characters.  Excepting PrintableString or IA5String, a
-- significantly greater number of octets will be required to hold
-- such a value.  As a minimum, 16 octets, or twice the specified
-- upper bound, whichever is the larger, should be allowed for"

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part182 : String := "-- TeletexString.  For UTF8String or UniversalString at least four
-- times the upper bound should be allowed."

/-- (RFC 5280, A.1) -/
def PKIX1Explicit88.part183 : String := "END"

/-- All of it. -/
def PKIX1Explicit88 : String := "\n\n".intercalate ([PKIX1Explicit88.part1, PKIX1Explicit88.part2, PKIX1Explicit88.part3, PKIX1Explicit88.part4, PKIX1Explicit88.part5, PKIX1Explicit88.part6, PKIX1Explicit88.part7, PKIX1Explicit88.part8, PKIX1Explicit88.part9, PKIX1Explicit88.part10, PKIX1Explicit88.part11, PKIX1Explicit88.part12, PKIX1Explicit88.part13, PKIX1Explicit88.part14, PKIX1Explicit88.part15, PKIX1Explicit88.part16, PKIX1Explicit88.part17, PKIX1Explicit88.part18, PKIX1Explicit88.part19, PKIX1Explicit88.part20, PKIX1Explicit88.part21, PKIX1Explicit88.part22, PKIX1Explicit88.part23, PKIX1Explicit88.part24, PKIX1Explicit88.part25, PKIX1Explicit88.part26, PKIX1Explicit88.part27, PKIX1Explicit88.part28, PKIX1Explicit88.part29, PKIX1Explicit88.part30, PKIX1Explicit88.part31, PKIX1Explicit88.part32, PKIX1Explicit88.part33, PKIX1Explicit88.part34, PKIX1Explicit88.part35, PKIX1Explicit88.part36, PKIX1Explicit88.part37, PKIX1Explicit88.part38, PKIX1Explicit88.part39, PKIX1Explicit88.part40, PKIX1Explicit88.part41, PKIX1Explicit88.part42, PKIX1Explicit88.part43, PKIX1Explicit88.part44, PKIX1Explicit88.part45, PKIX1Explicit88.part46, PKIX1Explicit88.part47, PKIX1Explicit88.part48, PKIX1Explicit88.part49, PKIX1Explicit88.part50] ++
  [PKIX1Explicit88.part51, PKIX1Explicit88.part52, PKIX1Explicit88.part53, PKIX1Explicit88.part54, PKIX1Explicit88.part55, PKIX1Explicit88.part56, PKIX1Explicit88.part57, PKIX1Explicit88.part58, PKIX1Explicit88.part59, PKIX1Explicit88.part60, PKIX1Explicit88.part61, PKIX1Explicit88.part62, PKIX1Explicit88.part63, PKIX1Explicit88.part64, PKIX1Explicit88.part65, PKIX1Explicit88.part66, PKIX1Explicit88.part67, PKIX1Explicit88.part68, PKIX1Explicit88.part69, PKIX1Explicit88.part70, PKIX1Explicit88.part71, PKIX1Explicit88.part72, PKIX1Explicit88.part73, PKIX1Explicit88.part74, PKIX1Explicit88.part75, PKIX1Explicit88.part76, PKIX1Explicit88.part77, PKIX1Explicit88.part78, PKIX1Explicit88.part79, PKIX1Explicit88.part80, PKIX1Explicit88.part81, PKIX1Explicit88.part82, PKIX1Explicit88.part83, PKIX1Explicit88.part84, PKIX1Explicit88.part85, PKIX1Explicit88.part86, PKIX1Explicit88.part87, PKIX1Explicit88.part88, PKIX1Explicit88.part89, PKIX1Explicit88.part90, PKIX1Explicit88.part91, PKIX1Explicit88.part92, PKIX1Explicit88.part93, PKIX1Explicit88.part94, PKIX1Explicit88.part95, PKIX1Explicit88.part96, PKIX1Explicit88.part97, PKIX1Explicit88.part98, PKIX1Explicit88.part99, PKIX1Explicit88.part100] ++
  [PKIX1Explicit88.part101, PKIX1Explicit88.part102, PKIX1Explicit88.part103, PKIX1Explicit88.part104, PKIX1Explicit88.part105, PKIX1Explicit88.part106, PKIX1Explicit88.part107, PKIX1Explicit88.part108, PKIX1Explicit88.part109, PKIX1Explicit88.part110, PKIX1Explicit88.part111, PKIX1Explicit88.part112, PKIX1Explicit88.part113, PKIX1Explicit88.part114, PKIX1Explicit88.part115, PKIX1Explicit88.part116, PKIX1Explicit88.part117, PKIX1Explicit88.part118, PKIX1Explicit88.part119, PKIX1Explicit88.part120, PKIX1Explicit88.part121, PKIX1Explicit88.part122, PKIX1Explicit88.part123, PKIX1Explicit88.part124, PKIX1Explicit88.part125, PKIX1Explicit88.part126, PKIX1Explicit88.part127, PKIX1Explicit88.part128, PKIX1Explicit88.part129, PKIX1Explicit88.part130, PKIX1Explicit88.part131, PKIX1Explicit88.part132, PKIX1Explicit88.part133, PKIX1Explicit88.part134, PKIX1Explicit88.part135, PKIX1Explicit88.part136, PKIX1Explicit88.part137, PKIX1Explicit88.part138, PKIX1Explicit88.part139, PKIX1Explicit88.part140, PKIX1Explicit88.part141, PKIX1Explicit88.part142, PKIX1Explicit88.part143, PKIX1Explicit88.part144, PKIX1Explicit88.part145, PKIX1Explicit88.part146, PKIX1Explicit88.part147, PKIX1Explicit88.part148, PKIX1Explicit88.part149, PKIX1Explicit88.part150] ++
  [PKIX1Explicit88.part151, PKIX1Explicit88.part152, PKIX1Explicit88.part153, PKIX1Explicit88.part154, PKIX1Explicit88.part155, PKIX1Explicit88.part156, PKIX1Explicit88.part157, PKIX1Explicit88.part158, PKIX1Explicit88.part159, PKIX1Explicit88.part160, PKIX1Explicit88.part161, PKIX1Explicit88.part162, PKIX1Explicit88.part163, PKIX1Explicit88.part164, PKIX1Explicit88.part165, PKIX1Explicit88.part166, PKIX1Explicit88.part167, PKIX1Explicit88.part168, PKIX1Explicit88.part169, PKIX1Explicit88.part170, PKIX1Explicit88.part171, PKIX1Explicit88.part172, PKIX1Explicit88.part173, PKIX1Explicit88.part174, PKIX1Explicit88.part175, PKIX1Explicit88.part176, PKIX1Explicit88.part177, PKIX1Explicit88.part178, PKIX1Explicit88.part179, PKIX1Explicit88.part180, PKIX1Explicit88.part181, PKIX1Explicit88.part182, PKIX1Explicit88.part183])

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part1 : String := "PKIX1Implicit88 { iso(1) identified-organization(3) dod(6) internet(1)
  security(5) mechanisms(5) pkix(7) id-mod(0) id-pkix1-implicit(19) }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part2 : String := "DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part3 : String := "BEGIN"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part4 : String := "-- EXPORTS ALL --"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part5 : String := "IMPORTS
      id-pe, id-kp, id-qt-unotice, id-qt-cps,"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part6 : String := "      -- delete following line if \"new\" types are supported --
      BMPString, UTF8String,  -- end \"new\" types --
      ORAddress, Name, RelativeDistinguishedName,
      CertificateSerialNumber, Attribute, DirectoryString
      FROM PKIX1Explicit88 { iso(1) identified-organization(3)
            dod(6) internet(1) security(5) mechanisms(5) pkix(7)
            id-mod(0) id-pkix1-explicit(18) };"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part7 : String := "-- ISO arc for standard certificate and CRL extensions"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part8 : String := "id-ce OBJECT IDENTIFIER  ::=  {joint-iso-ccitt(2) ds(5) 29}"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part9 : String := "-- authority key identifier OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part10 : String := "id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part11 : String := "AuthorityKeyIdentifier ::= SEQUENCE {
    keyIdentifier             [0] KeyIdentifier            OPTIONAL,
    authorityCertIssuer       [1] GeneralNames             OPTIONAL,
    authorityCertSerialNumber [2] CertificateSerialNumber  OPTIONAL }
    -- authorityCertIssuer and authorityCertSerialNumber MUST both
    -- be present or both be absent"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part12 : String := "KeyIdentifier ::= OCTET STRING"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part13 : String := "-- subject key identifier OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part14 : String := "id-ce-subjectKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 14 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part15 : String := "SubjectKeyIdentifier ::= KeyIdentifier"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part16 : String := "-- key usage extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part17 : String := "id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part18 : String := "KeyUsage ::= BIT STRING {
     digitalSignature        (0),
     nonRepudiation          (1),  -- recent editions of X.509 have
                                -- renamed this bit to contentCommitment
     keyEncipherment         (2),
     dataEncipherment        (3),
     keyAgreement            (4),
     keyCertSign             (5),
     cRLSign                 (6),
     encipherOnly            (7),
     decipherOnly            (8) }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part19 : String := "-- private key usage period extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part20 : String := "id-ce-privateKeyUsagePeriod OBJECT IDENTIFIER ::=  { id-ce 16 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part21 : String := "PrivateKeyUsagePeriod ::= SEQUENCE {
     notBefore       [0]     GeneralizedTime OPTIONAL,
     notAfter        [1]     GeneralizedTime OPTIONAL }
     -- either notBefore or notAfter MUST be present"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part22 : String := "-- certificate policies extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part23 : String := "id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part24 : String := "anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part25 : String := "CertificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part26 : String := "PolicyInformation ::= SEQUENCE {
     policyIdentifier   CertPolicyId,
     policyQualifiers   SEQUENCE SIZE (1..MAX) OF
             PolicyQualifierInfo OPTIONAL }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part27 : String := "CertPolicyId ::= OBJECT IDENTIFIER
PolicyQualifierInfo ::= SEQUENCE {
     policyQualifierId  PolicyQualifierId,
     qualifier          ANY DEFINED BY policyQualifierId }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part28 : String := "-- Implementations that recognize additional policy qualifiers MUST
-- augment the following definition for PolicyQualifierId"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part29 : String := "PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part30 : String := "-- CPS pointer qualifier"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part31 : String := "CPSuri ::= IA5String"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part32 : String := "-- user notice qualifier"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part33 : String := "UserNotice ::= SEQUENCE {
     noticeRef        NoticeReference OPTIONAL,
     explicitText     DisplayText OPTIONAL }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part34 : String := "NoticeReference ::= SEQUENCE {
     organization     DisplayText,
     noticeNumbers    SEQUENCE OF INTEGER }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part35 : String := "DisplayText ::= CHOICE {
     ia5String        IA5String      (SIZE (1..200)),
     visibleString    VisibleString  (SIZE (1..200)),
     bmpString        BMPString      (SIZE (1..200)),
     utf8String       UTF8String     (SIZE (1..200)) }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part36 : String := "-- policy mapping extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part37 : String := "id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part38 : String := "PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
     issuerDomainPolicy      CertPolicyId,
     subjectDomainPolicy     CertPolicyId }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part39 : String := "-- subject alternative name extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part40 : String := "id-ce-subjectAltName OBJECT IDENTIFIER ::=  { id-ce 17 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part41 : String := "SubjectAltName ::= GeneralNames"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part42 : String := "GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName
GeneralName ::= CHOICE {
     otherName                 [0]  AnotherName,
     rfc822Name                [1]  IA5String,
     dNSName                   [2]  IA5String,
     x400Address               [3]  ORAddress,
     directoryName             [4]  Name,
     ediPartyName              [5]  EDIPartyName,
     uniformResourceIdentifier [6]  IA5String,
     iPAddress                 [7]  OCTET STRING,
     registeredID              [8]  OBJECT IDENTIFIER }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part43 : String := "-- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
-- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part44 : String := "AnotherName ::= SEQUENCE {
     type-id    OBJECT IDENTIFIER,
     value      [0] EXPLICIT ANY DEFINED BY type-id }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part45 : String := "EDIPartyName ::= SEQUENCE {
     nameAssigner              [0]  DirectoryString OPTIONAL,
     partyName                 [1]  DirectoryString }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part46 : String := "-- issuer alternative name extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part47 : String := "id-ce-issuerAltName OBJECT IDENTIFIER ::=  { id-ce 18 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part48 : String := "IssuerAltName ::= GeneralNames"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part49 : String := "id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part50 : String := "SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part51 : String := "-- basic constraints extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part52 : String := "id-ce-basicConstraints OBJECT IDENTIFIER ::=  { id-ce 19 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part53 : String := "BasicConstraints ::= SEQUENCE {
     cA                      BOOLEAN DEFAULT FALSE,
     pathLenConstraint       INTEGER (0..MAX) OPTIONAL }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part54 : String := "-- name constraints extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part55 : String := "id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part56 : String := "NameConstraints ::= SEQUENCE {
     permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
     excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part57 : String := "GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part58 : String := "GeneralSubtree ::= SEQUENCE {
     base                    GeneralName,
     minimum         [0]     BaseDistance DEFAULT 0,
     maximum         [1]     BaseDistance OPTIONAL }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part59 : String := "BaseDistance ::= INTEGER (0..MAX)"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part60 : String := "-- policy constraints extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part61 : String := "id-ce-policyConstraints OBJECT IDENTIFIER ::=  { id-ce 36 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part62 : String := "PolicyConstraints ::= SEQUENCE {
     requireExplicitPolicy   [0]     SkipCerts OPTIONAL,
     inhibitPolicyMapping    [1]     SkipCerts OPTIONAL }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part63 : String := "SkipCerts ::= INTEGER (0..MAX)"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part64 : String := "-- CRL distribution points extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part65 : String := "id-ce-cRLDistributionPoints     OBJECT IDENTIFIER  ::=  {id-ce 31}"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part66 : String := "CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part67 : String := "DistributionPoint ::= SEQUENCE {
     distributionPoint       [0]     DistributionPointName OPTIONAL,
     reasons                 [1]     ReasonFlags OPTIONAL,
     cRLIssuer               [2]     GeneralNames OPTIONAL }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part68 : String := "DistributionPointName ::= CHOICE {
     fullName                [0]     GeneralNames,
     nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part69 : String := "ReasonFlags ::= BIT STRING {
     unused                  (0),
     keyCompromise           (1),
     cACompromise            (2),
     affiliationChanged      (3),
     superseded              (4),
     cessationOfOperation    (5),
     certificateHold         (6),
     privilegeWithdrawn      (7),
     aACompromise            (8) }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part70 : String := "-- extended key usage extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part71 : String := "id-ce-extKeyUsage OBJECT IDENTIFIER ::= {id-ce 37}"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part72 : String := "ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part73 : String := "KeyPurposeId ::= OBJECT IDENTIFIER"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part74 : String := "-- permit unspecified key uses"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part75 : String := "anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part76 : String := "-- extended key purpose OIDs"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part77 : String := "id-kp-serverAuth             OBJECT IDENTIFIER ::= { id-kp 1 }
id-kp-clientAuth             OBJECT IDENTIFIER ::= { id-kp 2 }
id-kp-codeSigning            OBJECT IDENTIFIER ::= { id-kp 3 }
id-kp-emailProtection        OBJECT IDENTIFIER ::= { id-kp 4 }
id-kp-timeStamping           OBJECT IDENTIFIER ::= { id-kp 8 }
id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part78 : String := "-- inhibit any policy OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part79 : String := "id-ce-inhibitAnyPolicy OBJECT IDENTIFIER ::=  { id-ce 54 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part80 : String := "InhibitAnyPolicy ::= SkipCerts"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part81 : String := "-- freshest (delta)CRL extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part82 : String := "id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part83 : String := "FreshestCRL ::= CRLDistributionPoints"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part84 : String := "-- authority info access"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part85 : String := "id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part86 : String := "AuthorityInfoAccessSyntax  ::=
        SEQUENCE SIZE (1..MAX) OF AccessDescription"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part87 : String := "AccessDescription  ::=  SEQUENCE {
        accessMethod          OBJECT IDENTIFIER,
        accessLocation        GeneralName  }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part88 : String := "-- subject info access"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part89 : String := "id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part90 : String := "SubjectInfoAccessSyntax  ::=
        SEQUENCE SIZE (1..MAX) OF AccessDescription"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part91 : String := "-- CRL number extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part92 : String := "id-ce-cRLNumber OBJECT IDENTIFIER ::= { id-ce 20 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part93 : String := "CRLNumber ::= INTEGER (0..MAX)"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part94 : String := "-- issuing distribution point extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part95 : String := "id-ce-issuingDistributionPoint OBJECT IDENTIFIER ::= { id-ce 28 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part96 : String := "IssuingDistributionPoint ::= SEQUENCE {
     distributionPoint          [0] DistributionPointName OPTIONAL,
     onlyContainsUserCerts      [1] BOOLEAN DEFAULT FALSE,
     onlyContainsCACerts        [2] BOOLEAN DEFAULT FALSE,
     onlySomeReasons            [3] ReasonFlags OPTIONAL,
     indirectCRL                [4] BOOLEAN DEFAULT FALSE,
     onlyContainsAttributeCerts [5] BOOLEAN DEFAULT FALSE }
     -- at most one of onlyContainsUserCerts, onlyContainsCACerts,
     -- and onlyContainsAttributeCerts may be set to TRUE."

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part97 : String := "id-ce-deltaCRLIndicator OBJECT IDENTIFIER ::= { id-ce 27 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part98 : String := "BaseCRLNumber ::= CRLNumber"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part99 : String := "-- reason code extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part100 : String := "id-ce-cRLReasons OBJECT IDENTIFIER ::= { id-ce 21 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part101 : String := "CRLReason ::= ENUMERATED {
     unspecified             (0),
     keyCompromise           (1),
     cACompromise            (2),
     affiliationChanged      (3),
     superseded              (4),
     cessationOfOperation    (5),
     certificateHold         (6),
     removeFromCRL           (8),
     privilegeWithdrawn      (9),
     aACompromise           (10) }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part102 : String := "-- certificate issuer CRL entry extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part103 : String := "id-ce-certificateIssuer OBJECT IDENTIFIER ::= { id-ce 29 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part104 : String := "CertificateIssuer ::= GeneralNames"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part105 : String := "-- hold instruction extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part106 : String := "id-ce-holdInstructionCode OBJECT IDENTIFIER ::= { id-ce 23 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part107 : String := "HoldInstructionCode ::= OBJECT IDENTIFIER"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part108 : String := "-- ANSI x9 arc holdinstruction arc"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part109 : String := "holdInstruction OBJECT IDENTIFIER ::=
          {joint-iso-itu-t(2) member-body(2) us(840) x9cm(10040) 2}"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part110 : String := "-- ANSI X9 holdinstructions"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part111 : String := "id-holdinstruction-none OBJECT IDENTIFIER  ::=
                                      {holdInstruction 1} -- deprecated"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part112 : String := "id-holdinstruction-callissuer OBJECT IDENTIFIER ::= {holdInstruction 2}"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part113 : String := "id-holdinstruction-reject OBJECT IDENTIFIER ::= {holdInstruction 3}"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part114 : String := "-- invalidity date CRL entry extension OID and syntax"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part115 : String := "id-ce-invalidityDate OBJECT IDENTIFIER ::= { id-ce 24 }"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part116 : String := "InvalidityDate ::=  GeneralizedTime"

/-- (RFC 5280, A.2) -/
def PKIX1Implicit88.part117 : String := "END"

/-- All of it. -/
def PKIX1Implicit88 : String := "\n\n".intercalate ([PKIX1Implicit88.part1, PKIX1Implicit88.part2, PKIX1Implicit88.part3, PKIX1Implicit88.part4, PKIX1Implicit88.part5, PKIX1Implicit88.part6, PKIX1Implicit88.part7, PKIX1Implicit88.part8, PKIX1Implicit88.part9, PKIX1Implicit88.part10, PKIX1Implicit88.part11, PKIX1Implicit88.part12, PKIX1Implicit88.part13, PKIX1Implicit88.part14, PKIX1Implicit88.part15, PKIX1Implicit88.part16, PKIX1Implicit88.part17, PKIX1Implicit88.part18, PKIX1Implicit88.part19, PKIX1Implicit88.part20, PKIX1Implicit88.part21, PKIX1Implicit88.part22, PKIX1Implicit88.part23, PKIX1Implicit88.part24, PKIX1Implicit88.part25, PKIX1Implicit88.part26, PKIX1Implicit88.part27, PKIX1Implicit88.part28, PKIX1Implicit88.part29, PKIX1Implicit88.part30, PKIX1Implicit88.part31, PKIX1Implicit88.part32, PKIX1Implicit88.part33, PKIX1Implicit88.part34, PKIX1Implicit88.part35, PKIX1Implicit88.part36, PKIX1Implicit88.part37, PKIX1Implicit88.part38, PKIX1Implicit88.part39, PKIX1Implicit88.part40, PKIX1Implicit88.part41, PKIX1Implicit88.part42, PKIX1Implicit88.part43, PKIX1Implicit88.part44, PKIX1Implicit88.part45, PKIX1Implicit88.part46, PKIX1Implicit88.part47, PKIX1Implicit88.part48, PKIX1Implicit88.part49, PKIX1Implicit88.part50] ++
  [PKIX1Implicit88.part51, PKIX1Implicit88.part52, PKIX1Implicit88.part53, PKIX1Implicit88.part54, PKIX1Implicit88.part55, PKIX1Implicit88.part56, PKIX1Implicit88.part57, PKIX1Implicit88.part58, PKIX1Implicit88.part59, PKIX1Implicit88.part60, PKIX1Implicit88.part61, PKIX1Implicit88.part62, PKIX1Implicit88.part63, PKIX1Implicit88.part64, PKIX1Implicit88.part65, PKIX1Implicit88.part66, PKIX1Implicit88.part67, PKIX1Implicit88.part68, PKIX1Implicit88.part69, PKIX1Implicit88.part70, PKIX1Implicit88.part71, PKIX1Implicit88.part72, PKIX1Implicit88.part73, PKIX1Implicit88.part74, PKIX1Implicit88.part75, PKIX1Implicit88.part76, PKIX1Implicit88.part77, PKIX1Implicit88.part78, PKIX1Implicit88.part79, PKIX1Implicit88.part80, PKIX1Implicit88.part81, PKIX1Implicit88.part82, PKIX1Implicit88.part83, PKIX1Implicit88.part84, PKIX1Implicit88.part85, PKIX1Implicit88.part86, PKIX1Implicit88.part87, PKIX1Implicit88.part88, PKIX1Implicit88.part89, PKIX1Implicit88.part90, PKIX1Implicit88.part91, PKIX1Implicit88.part92, PKIX1Implicit88.part93, PKIX1Implicit88.part94, PKIX1Implicit88.part95, PKIX1Implicit88.part96, PKIX1Implicit88.part97, PKIX1Implicit88.part98, PKIX1Implicit88.part99, PKIX1Implicit88.part100] ++
  [PKIX1Implicit88.part101, PKIX1Implicit88.part102, PKIX1Implicit88.part103, PKIX1Implicit88.part104, PKIX1Implicit88.part105, PKIX1Implicit88.part106, PKIX1Implicit88.part107, PKIX1Implicit88.part108, PKIX1Implicit88.part109, PKIX1Implicit88.part110, PKIX1Implicit88.part111, PKIX1Implicit88.part112, PKIX1Implicit88.part113, PKIX1Implicit88.part114, PKIX1Implicit88.part115, PKIX1Implicit88.part116, PKIX1Implicit88.part117])

end Crypto.Modules.Rfc5280
