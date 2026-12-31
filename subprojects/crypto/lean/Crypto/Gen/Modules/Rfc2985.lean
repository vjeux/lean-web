/-!
# The modules of RFC 2985

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc2985

/-- (RFC 2985, appendix A) -/
def PKCS_9.part1 : String := "   PKCS-9 {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
   pkcs-9(9) modules(0) pkcs-9(1)}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 2985, appendix A) -/
def PKCS_9.part3 : String := "   BEGIN"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part4 : String := "   -- EXPORTS All --
   -- All types and values defined in this module is exported for use
   -- in other ASN.1 modules."

/-- (RFC 2985, appendix A) -/
def PKCS_9.part5 : String := "   IMPORTS"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part6 : String := "   informationFramework, authenticationFramework,
   selectedAttributeTypes, upperBounds , id-at
           FROM UsefulDefinitions {joint-iso-itu-t ds(5) module(1)
           usefulDefinitions(0) 3}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part7 : String := "   ub-name
           FROM UpperBounds upperBounds"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part8 : String := "   OBJECT-CLASS, ATTRIBUTE, MATCHING-RULE, Attribute, top,
   objectIdentifierMatch
           FROM InformationFramework informationFramework"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part9 : String := "   ALGORITHM, Extensions, Time
           FROM AuthenticationFramework authenticationFramework"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part10 : String := "   DirectoryString, octetStringMatch, caseIgnoreMatch, caseExactMatch,
   generalizedTimeMatch, integerMatch, serialNumber
           FROM SelectedAttributeTypes selectedAttributeTypes"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part11 : String := "   ContentInfo, SignerInfo
           FROM CryptographicMessageSyntax {iso(1) member-body(2) us(840)
           rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) modules(0) cms(1)}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part12 : String := "   EncryptedPrivateKeyInfo
           FROM PKCS-8 {iso(1) member-body(2) us(840) rsadsi(113549)
           pkcs(1) pkcs-8(8) modules(1) pkcs-8(1)}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part13 : String := "   PFX
           FROM PKCS-12 {iso(1) member-body(2) us(840) rsadsi(113549)
           pkcs(1) pkcs-12(12) modules(0) pkcs-12(1)}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part14 : String := "   PKCS15Token
           FROM PKCS-15 {iso(1) member-body(2) us(840) rsadsi(113549)
           pkcs(1) pkcs-15(15) modules(1) pkcs-15(1)};"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part15 : String := "   -- Upper bounds"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part16 : String := "   pkcs-9-ub-pkcs9String         INTEGER ::= 255
   pkcs-9-ub-emailAddress        INTEGER ::= pkcs-9-ub-pkcs9String
   pkcs-9-ub-unstructuredName    INTEGER ::= pkcs-9-ub-pkcs9String
   pkcs-9-ub-unstructuredAddress INTEGER ::= pkcs-9-ub-pkcs9String
   pkcs-9-ub-challengePassword   INTEGER ::= pkcs-9-ub-pkcs9String
   pkcs-9-ub-friendlyName        INTEGER ::= pkcs-9-ub-pkcs9String
   pkcs-9-ub-signingDescription  INTEGER ::= pkcs-9-ub-pkcs9String
   pkcs-9-ub-match               INTEGER ::= pkcs-9-ub-pkcs9String
   pkcs-9-ub-pseudonym           INTEGER ::= ub-name
   pkcs-9-ub-placeOfBirth        INTEGER ::= ub-name"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part17 : String := "   -- Object Identifiers"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part18 : String := "   pkcs-9 OBJECT IDENTIFIER ::= {iso(1) member-body(2) us(840)
                                 rsadsi(113549) pkcs(1) 9}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part19 : String := "     -- Main arcs
   pkcs-9-mo OBJECT IDENTIFIER ::= {pkcs-9 0}  -- Modules branch
   pkcs-9-oc OBJECT IDENTIFIER ::= {pkcs-9 24} -- Object class branch
   pkcs-9-at OBJECT IDENTIFIER ::= {pkcs-9 25} -- Attribute branch, for"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part20 : String := "                                               -- new  attributes
   pkcs-9-sx OBJECT IDENTIFIER ::= {pkcs-9 26} -- For syntaxes (RFC 2252)
   pkcs-9-mr OBJECT IDENTIFIER ::= {pkcs-9 27} -- Matching rules"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part21 : String := "     -- Object classes
   pkcs-9-oc-pkcsEntity    OBJECT IDENTIFIER ::= {pkcs-9-oc 1}
   pkcs-9-oc-naturalPerson OBJECT IDENTIFIER ::= {pkcs-9-oc 2}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part22 : String := "     -- Attributes
   pkcs-9-at-emailAddress        OBJECT IDENTIFIER ::= {pkcs-9 1}
   pkcs-9-at-unstructuredName    OBJECT IDENTIFIER ::= {pkcs-9 2}
   pkcs-9-at-contentType         OBJECT IDENTIFIER ::= {pkcs-9 3}
   pkcs-9-at-messageDigest       OBJECT IDENTIFIER ::= {pkcs-9 4}
   pkcs-9-at-signingTime         OBJECT IDENTIFIER ::= {pkcs-9 5}
   pkcs-9-at-counterSignature    OBJECT IDENTIFIER ::= {pkcs-9 6}
   pkcs-9-at-challengePassword   OBJECT IDENTIFIER ::= {pkcs-9 7}
   pkcs-9-at-unstructuredAddress OBJECT IDENTIFIER ::= {pkcs-9 8}
   pkcs-9-at-extendedCertificateAttributes
                                 OBJECT IDENTIFIER ::= {pkcs-9 9}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part23 : String := "   -- Obsolete (?) attribute identifiers, purportedly from \"tentative
   -- PKCS #9 draft\"
   -- pkcs-9-at-issuerAndSerialNumber OBJECT IDENTIFIER ::= {pkcs-9 10}
   -- pkcs-9-at-passwordCheck         OBJECT IDENTIFIER ::= {pkcs-9 11}
   -- pkcs-9-at-publicKey             OBJECT IDENTIFIER ::= {pkcs-9 12}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part24 : String := "   pkcs-9-at-signingDescription       OBJECT IDENTIFIER ::= {pkcs-9 13}
   pkcs-9-at-extensionRequest         OBJECT IDENTIFIER ::= {pkcs-9 14}
   pkcs-9-at-smimeCapabilities        OBJECT IDENTIFIER ::= {pkcs-9 15}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part25 : String := "   -- Unused (?)
   -- pkcs-9-at-?                     OBJECT IDENTIFIER ::= {pkcs-9 17}
   -- pkcs-9-at-?                     OBJECT IDENTIFIER ::= {pkcs-9 18}
   -- pkcs-9-at-?                     OBJECT IDENTIFIER ::= {pkcs-9 19}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part26 : String := "   pkcs-9-at-friendlyName             OBJECT IDENTIFIER ::= {pkcs-9 20}
   pkcs-9-at-localKeyId               OBJECT IDENTIFIER ::= {pkcs-9 21}
   pkcs-9-at-userPKCS12               OBJECT IDENTIFIER ::=
                                         {2 16 840 1 113730 3 1 216}
   pkcs-9-at-pkcs15Token              OBJECT IDENTIFIER ::= {pkcs-9-at 1}
   pkcs-9-at-encryptedPrivateKeyInfo  OBJECT IDENTIFIER ::= {pkcs-9-at 2}
   pkcs-9-at-randomNonce              OBJECT IDENTIFIER ::= {pkcs-9-at 3}
   pkcs-9-at-sequenceNumber           OBJECT IDENTIFIER ::= {pkcs-9-at 4}
   pkcs-9-at-pkcs7PDU                 OBJECT IDENTIFIER ::= {pkcs-9-at 5}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part27 : String := "     -- IETF PKIX Attribute branch
   ietf-at                            OBJECT IDENTIFIER ::=
                                         {1 3 6 1 5 5 7 9}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part28 : String := "   pkcs-9-at-dateOfBirth              OBJECT IDENTIFIER ::= {ietf-at 1}
   pkcs-9-at-placeOfBirth             OBJECT IDENTIFIER ::= {ietf-at 2}
   pkcs-9-at-gender                   OBJECT IDENTIFIER ::= {ietf-at 3}
   pkcs-9-at-countryOfCitizenship     OBJECT IDENTIFIER ::= {ietf-at 4}
   pkcs-9-at-countryOfResidence       OBJECT IDENTIFIER ::= {ietf-at 5}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part29 : String := "     -- Syntaxes (for use with LDAP accessible directories)
   pkcs-9-sx-pkcs9String              OBJECT IDENTIFIER ::= {pkcs-9-sx 1}
   pkcs-9-sx-signingTime              OBJECT IDENTIFIER ::= {pkcs-9-sx 2}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part30 : String := "     -- Matching rules
   pkcs-9-mr-caseIgnoreMatch          OBJECT IDENTIFIER ::= {pkcs-9-mr 1}
   pkcs-9-mr-signingTimeMatch         OBJECT IDENTIFIER ::= {pkcs-9-mr 2}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part31 : String := "     -- Arcs with attributes defined elsewhere
   smime                              OBJECT IDENTIFIER ::= {pkcs-9 16}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part32 : String := "     -- Main arc for S/MIME (RFC 2633)
   certTypes                          OBJECT IDENTIFIER ::= {pkcs-9 22}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part33 : String := "     -- Main arc for certificate types defined in PKCS #12
   crlTypes                           OBJECT IDENTIFIER ::= {pkcs-9 23}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part34 : String := "     -- Main arc for crl types defined in PKCS #12"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part35 : String := "     -- Other object identifiers
   id-at-pseudonym                    OBJECT IDENTIFIER ::= {id-at 65}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part36 : String := "   -- Useful types"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part37 : String := "   PKCS9String {INTEGER : maxSize} ::= CHOICE {
           ia5String IA5String (SIZE(1..maxSize)),
           directoryString DirectoryString {maxSize}
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part38 : String := "   -- Object classes"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part39 : String := "   pkcsEntity OBJECT-CLASS ::= {
           SUBCLASS OF     { top }
           KIND            auxiliary
           MAY CONTAIN     { PKCSEntityAttributeSet }
           ID              pkcs-9-oc-pkcsEntity
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part40 : String := "   naturalPerson OBJECT-CLASS ::= {
           SUBCLASS OF     { top }
           KIND            auxiliary
           MAY CONTAIN     { NaturalPersonAttributeSet }
           ID              pkcs-9-oc-naturalPerson
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part41 : String := "   -- Attribute sets"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part42 : String := "   PKCSEntityAttributeSet ATTRIBUTE ::= {
           pKCS7PDU |
           userPKCS12 |
           pKCS15Token |
           encryptedPrivateKeyInfo,
           ... -- For future extensions
   }
   NaturalPersonAttributeSet ATTRIBUTE ::= {
           emailAddress |
           unstructuredName |
           unstructuredAddress |
           dateOfBirth |
           placeOfBirth |
           gender |
           countryOfCitizenship |
           countryOfResidence |
           pseudonym |
           serialNumber,
           ... -- For future extensions
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part43 : String := "   -- Attributes"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part44 : String := "   pKCS7PDU ATTRIBUTE ::= {
           WITH SYNTAX ContentInfo
           ID pkcs-9-at-pkcs7PDU
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part45 : String := "   userPKCS12 ATTRIBUTE ::= {
           WITH SYNTAX PFX
           ID pkcs-9-at-userPKCS12
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part46 : String := "   pKCS15Token ATTRIBUTE ::= {
           WITH SYNTAX PKCS15Token
           ID pkcs-9-at-pkcs15Token
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part47 : String := "   encryptedPrivateKeyInfo ATTRIBUTE ::= {
           WITH SYNTAX EncryptedPrivateKeyInfo
           ID pkcs-9-at-encryptedPrivateKeyInfo
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part48 : String := "   emailAddress ATTRIBUTE ::= {
           WITH SYNTAX IA5String (SIZE(1..pkcs-9-ub-emailAddress))
           EQUALITY MATCHING RULE pkcs9CaseIgnoreMatch
           ID pkcs-9-at-emailAddress
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part49 : String := "   unstructuredName ATTRIBUTE ::= {
           WITH SYNTAX PKCS9String {pkcs-9-ub-unstructuredName}
           EQUALITY MATCHING RULE pkcs9CaseIgnoreMatch
           ID pkcs-9-at-unstructuredName
   }
   unstructuredAddress ATTRIBUTE ::= {
           WITH SYNTAX DirectoryString {pkcs-9-ub-unstructuredAddress}
           EQUALITY MATCHING RULE caseIgnoreMatch
           ID pkcs-9-at-unstructuredAddress
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part50 : String := "   dateOfBirth ATTRIBUTE ::= {
           WITH SYNTAX GeneralizedTime
           EQUALITY MATCHING RULE generalizedTimeMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-dateOfBirth
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part51 : String := "   placeOfBirth ATTRIBUTE ::= {
           WITH SYNTAX DirectoryString {pkcs-9-ub-placeOfBirth}
           EQUALITY MATCHING RULE caseExactMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-placeOfBirth
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part52 : String := "   gender ATTRIBUTE ::= {
           WITH SYNTAX PrintableString (SIZE(1) ^
                       FROM (\"M\" | \"F\" | \"m\" | \"f\"))
           EQUALITY MATCHING RULE caseIgnoreMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-gender
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part53 : String := "   countryOfCitizenship ATTRIBUTE ::= {
           WITH SYNTAX PrintableString (SIZE(2))(CONSTRAINED BY {
           -- Must be a two-letter country acronym in accordance with
           -- ISO/IEC 3166 --})
           EQUALITY MATCHING RULE caseIgnoreMatch
           ID pkcs-9-at-countryOfCitizenship
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part54 : String := "   countryOfResidence ATTRIBUTE ::= {
           WITH SYNTAX PrintableString (SIZE(2))(CONSTRAINED BY {
           -- Must be a two-letter country acronym in accordance with
           -- ISO/IEC 3166 --})
           EQUALITY MATCHING RULE caseIgnoreMatch
           ID pkcs-9-at-countryOfResidence
   }
   pseudonym ATTRIBUTE ::= {
           WITH SYNTAX DirectoryString {pkcs-9-ub-pseudonym}
           EQUALITY MATCHING RULE caseExactMatch
           ID id-at-pseudonym
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part55 : String := "   contentType ATTRIBUTE ::= {
           WITH SYNTAX ContentType
           EQUALITY MATCHING RULE objectIdentifierMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-contentType
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part56 : String := "   ContentType ::= OBJECT IDENTIFIER"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part57 : String := "   messageDigest ATTRIBUTE ::= {
           WITH SYNTAX MessageDigest
           EQUALITY MATCHING RULE octetStringMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-messageDigest
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part58 : String := "   MessageDigest ::= OCTET STRING"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part59 : String := "   signingTime ATTRIBUTE ::= {
           WITH SYNTAX SigningTime
           EQUALITY MATCHING RULE signingTimeMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-signingTime
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part60 : String := "   SigningTime ::= Time -- imported from ISO/IEC 9594-8"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part61 : String := "   randomNonce ATTRIBUTE ::= {
           WITH SYNTAX RandomNonce
           EQUALITY MATCHING RULE octetStringMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-randomNonce
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part62 : String := "   RandomNonce ::= OCTET STRING (SIZE(4..MAX))"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part63 : String := "           -- At least four bytes long"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part64 : String := "   sequenceNumber ATTRIBUTE ::= {
           WITH SYNTAX SequenceNumber
           EQUALITY MATCHING RULE integerMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-sequenceNumber
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part65 : String := "   SequenceNumber ::= INTEGER (1..MAX)"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part66 : String := "   counterSignature ATTRIBUTE ::= {
           WITH SYNTAX SignerInfo
           ID pkcs-9-at-counterSignature
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part67 : String := "   challengePassword ATTRIBUTE ::= {
           WITH SYNTAX DirectoryString {pkcs-9-ub-challengePassword}
           EQUALITY MATCHING RULE caseExactMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-challengePassword
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part68 : String := "   extensionRequest ATTRIBUTE ::= {
           WITH SYNTAX ExtensionRequest
           SINGLE VALUE TRUE
           ID pkcs-9-at-extensionRequest
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part69 : String := "   ExtensionRequest ::= Extensions"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part70 : String := "   extendedCertificateAttributes ATTRIBUTE ::= {
           WITH SYNTAX SET OF Attribute
           SINGLE VALUE TRUE
           ID pkcs-9-at-extendedCertificateAttributes
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part71 : String := "   friendlyName ATTRIBUTE ::= {
           WITH SYNTAX BMPString (SIZE(1..pkcs-9-ub-friendlyName))
           EQUALITY MATCHING RULE caseIgnoreMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-friendlyName
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part72 : String := "   localKeyId ATTRIBUTE ::= {
           WITH SYNTAX OCTET STRING
           EQUALITY MATCHING RULE octetStringMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-localKeyId
   }
   signingDescription ATTRIBUTE ::= {
           WITH SYNTAX DirectoryString {pkcs-9-ub-signingDescription}
           EQUALITY MATCHING RULE caseIgnoreMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-signingDescription
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part73 : String := "   smimeCapabilities ATTRIBUTE ::= {
           WITH SYNTAX SMIMECapabilities
           SINGLE VALUE TRUE
           ID pkcs-9-at-smimeCapabilities
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part74 : String := "   SMIMECapabilities ::= SEQUENCE OF SMIMECapability"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part75 : String := "   SMIMECapability ::= SEQUENCE {
           algorithm  ALGORITHM.&id ({SMIMEv3Algorithms}),
           parameters ALGORITHM.&Type ({SMIMEv3Algorithms}{@algorithm})
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part76 : String := "   SMIMEv3Algorithms ALGORITHM ::= {...-- See RFC 2633 --}"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part77 : String := "    -- Matching rules"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part78 : String := "   pkcs9CaseIgnoreMatch MATCHING-RULE ::= {
           SYNTAX PKCS9String {pkcs-9-ub-match}
           ID pkcs-9-mr-caseIgnoreMatch
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part79 : String := "   signingTimeMatch MATCHING-RULE ::= {
           SYNTAX SigningTime
           ID pkcs-9-mr-signingTimeMatch
   }"

/-- (RFC 2985, appendix A) -/
def PKCS_9.part80 : String := "   END"

/-- All of it. -/
def PKCS_9 : String := "\n\n".intercalate ([PKCS_9.part1, PKCS_9.part2, PKCS_9.part3, PKCS_9.part4, PKCS_9.part5, PKCS_9.part6, PKCS_9.part7, PKCS_9.part8, PKCS_9.part9, PKCS_9.part10, PKCS_9.part11, PKCS_9.part12, PKCS_9.part13, PKCS_9.part14, PKCS_9.part15, PKCS_9.part16, PKCS_9.part17, PKCS_9.part18, PKCS_9.part19, PKCS_9.part20, PKCS_9.part21, PKCS_9.part22, PKCS_9.part23, PKCS_9.part24, PKCS_9.part25, PKCS_9.part26, PKCS_9.part27, PKCS_9.part28, PKCS_9.part29, PKCS_9.part30, PKCS_9.part31, PKCS_9.part32, PKCS_9.part33, PKCS_9.part34, PKCS_9.part35, PKCS_9.part36, PKCS_9.part37, PKCS_9.part38, PKCS_9.part39, PKCS_9.part40, PKCS_9.part41, PKCS_9.part42, PKCS_9.part43, PKCS_9.part44, PKCS_9.part45, PKCS_9.part46, PKCS_9.part47, PKCS_9.part48, PKCS_9.part49, PKCS_9.part50] ++
  [PKCS_9.part51, PKCS_9.part52, PKCS_9.part53, PKCS_9.part54, PKCS_9.part55, PKCS_9.part56, PKCS_9.part57, PKCS_9.part58, PKCS_9.part59, PKCS_9.part60, PKCS_9.part61, PKCS_9.part62, PKCS_9.part63, PKCS_9.part64, PKCS_9.part65, PKCS_9.part66, PKCS_9.part67, PKCS_9.part68, PKCS_9.part69, PKCS_9.part70, PKCS_9.part71, PKCS_9.part72, PKCS_9.part73, PKCS_9.part74, PKCS_9.part75, PKCS_9.part76, PKCS_9.part77, PKCS_9.part78, PKCS_9.part79, PKCS_9.part80])

end Crypto.Modules.Rfc2985
