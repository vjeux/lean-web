/-!
# The modules of RFC 3739

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc3739

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part1 : String := "   PKIXqualified88 {iso(1) identified-organization(3) dod(6)
       internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-qualified-cert(31) }"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::="

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part3 : String := "   BEGIN"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part4 : String := "   -- EXPORTS ALL --"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part5 : String := "   IMPORTS"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part6 : String := "   GeneralName
       FROM PKIX1Implicit88 {iso(1) identified-organization(3) dod(6)
       internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
       id-pkix1-implicit(19)}"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part7 : String := "   AlgorithmIdentifier, DirectoryString, AttributeType, id-pkix, id-pe
       FROM PKIX1Explicit88 {iso(1) identified-organization(3) dod(6)
       internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
       id-pkix1-explicit(18)};"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part8 : String := "   -- Locally defined OIDs"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part9 : String := "   -- Arc for QC personal data attributes
   id-pda  OBJECT IDENTIFIER ::= { id-pkix 9 }"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part10 : String := "   -- Arc for QC statements
   id-qcs  OBJECT IDENTIFIER ::= { id-pkix 11 }"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part11 : String := "   -- Personal data attributes"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part12 : String := "   id-pda-dateOfBirth          AttributeType ::= { id-pda 1 }
   DateOfBirth ::=             GeneralizedTime"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part13 : String := "   id-pda-placeOfBirth         AttributeType ::= { id-pda 2 }
   PlaceOfBirth ::=            DirectoryString"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part14 : String := "   id-pda-gender               AttributeType ::= { id-pda 3 }
   Gender ::=                  PrintableString (SIZE(1))"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part15 : String := "                               -- \"M\", \"F\", \"m\" or \"f\""

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part16 : String := "   id-pda-countryOfCitizenship AttributeType ::= { id-pda 4 }
   CountryOfCitizenship ::=    PrintableString (SIZE (2))"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part17 : String := "                               -- ISO 3166 Country Code"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part18 : String := "   id-pda-countryOfResidence   AttributeType ::= { id-pda 5 }
   CountryOfResidence ::=      PrintableString (SIZE (2))"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part19 : String := "                               -- ISO 3166 Country Code"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part20 : String := "   -- Certificate extensions"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part21 : String := "   -- Biometric info extension"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part22 : String := "   id-pe-biometricInfo OBJECT IDENTIFIER  ::= {id-pe 2}"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part23 : String := "   BiometricSyntax ::= SEQUENCE OF BiometricData"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part24 : String := "   BiometricData ::= SEQUENCE {
       typeOfBiometricData  TypeOfBiometricData,
       hashAlgorithm        AlgorithmIdentifier,
       biometricDataHash    OCTET STRING,
       sourceDataUri        IA5String OPTIONAL }"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part25 : String := "   TypeOfBiometricData ::= CHOICE {
       predefinedBiometricType   PredefinedBiometricType,
       biometricDataOid          OBJECT IDENTIFIER }"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part26 : String := "   PredefinedBiometricType ::= INTEGER {
       picture(0), handwritten-signature(1)}
       (picture|handwritten-signature)"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part27 : String := "   -- QC Statements Extension
   -- NOTE: This extension does not allow to mix critical and
   -- non-critical Qualified Certificate Statements. Either all
   -- statements must be critical or all statements must be
   -- non-critical."

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part28 : String := "   id-pe-qcStatements OBJECT IDENTIFIER ::= { id-pe 3}"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part29 : String := "   QCStatements ::= SEQUENCE OF QCStatement"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part30 : String := "   QCStatement ::= SEQUENCE {
       statementId        OBJECT IDENTIFIER,
       statementInfo      ANY DEFINED BY statementId OPTIONAL}"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part31 : String := "   -- QC statements
   id-qcs-pkixQCSyntax-v1   OBJECT IDENTIFIER ::= { id-qcs 1 }"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part32 : String := "   --  This statement identifies conformance with requirements
   --  defined in RFC 3039 (Version 1). This statement may
   --  optionally contain additional semantics information as specified
   --  below."

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part33 : String := "   id-qcs-pkixQCSyntax-v2   OBJECT IDENTIFIER ::= { id-qcs 2 }
   --  This statement identifies conformance with requirements
   --  defined in this Qualified Certificate profile
   --  (Version 2). This statement may optionally contain
   --  additional semantics information as specified below."

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part34 : String := "   SemanticsInformation  ::= SEQUENCE {
       semanticsIndentifier        OBJECT IDENTIFIER OPTIONAL,
       nameRegistrationAuthorities NameRegistrationAuthorities OPTIONAL
       } -- At least one field shall be present"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part35 : String := "   NameRegistrationAuthorities ::= SEQUENCE SIZE (1..MAX) OF GeneralName"

/-- (RFC 3739, A.1) -/
def PKIXqualified88.part36 : String := "   END"

/-- All of it. -/
def PKIXqualified88 : String := "\n\n".intercalate ([PKIXqualified88.part1, PKIXqualified88.part2, PKIXqualified88.part3, PKIXqualified88.part4, PKIXqualified88.part5, PKIXqualified88.part6, PKIXqualified88.part7, PKIXqualified88.part8, PKIXqualified88.part9, PKIXqualified88.part10, PKIXqualified88.part11, PKIXqualified88.part12, PKIXqualified88.part13, PKIXqualified88.part14, PKIXqualified88.part15, PKIXqualified88.part16, PKIXqualified88.part17, PKIXqualified88.part18, PKIXqualified88.part19, PKIXqualified88.part20, PKIXqualified88.part21, PKIXqualified88.part22, PKIXqualified88.part23, PKIXqualified88.part24, PKIXqualified88.part25, PKIXqualified88.part26, PKIXqualified88.part27, PKIXqualified88.part28, PKIXqualified88.part29, PKIXqualified88.part30, PKIXqualified88.part31, PKIXqualified88.part32, PKIXqualified88.part33, PKIXqualified88.part34, PKIXqualified88.part35, PKIXqualified88.part36])

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part1 : String := "   PKIXqualified97 {iso(1) identified-organization(3) dod(6)
       internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-qualified-cert-97(35) }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::="

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part3 : String := "   BEGIN"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part4 : String := "   -- EXPORTS ALL --
   IMPORTS"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part5 : String := "   informationFramework, certificateExtensions, selectedAttributeTypes,
       authenticationFramework, upperBounds, id-at
       FROM UsefulDefinitions {joint-iso-itu-t(2) ds(5) module(1)
       usefulDefinitions(0) 3 }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part6 : String := "   ub-name
       FROM UpperBounds upperBounds"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part7 : String := "   GeneralName
       FROM CertificateExtensions certificateExtensions"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part8 : String := "   ATTRIBUTE, AttributeType
       FROM InformationFramework informationFramework"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part9 : String := "   DirectoryString
       FROM SelectedAttributeTypes selectedAttributeTypes"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part10 : String := "   AlgorithmIdentifier, Extension, EXTENSION
       FROM AuthenticationFramework authenticationFramework"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part11 : String := "   id-pkix, id-pe
       FROM PKIX1Explicit88 { iso(1) identified-organization(3) dod(6)
       internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
       id-pkix1-explicit(18) };"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part12 : String := "   -- Locally defined OIDs"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part13 : String := "   -- Arc for QC personal data attributes
   id-pda  OBJECT IDENTIFIER ::= { id-pkix 9 }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part14 : String := "   -- Arc for QC statements
   id-qcs  OBJECT IDENTIFIER ::= { id-pkix 11 }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part15 : String := "   -- Personal data attributes"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part16 : String := "   id-pda-dateOfBirth          AttributeType ::= { id-pda 1 }
   id-pda-placeOfBirth         AttributeType ::= { id-pda 2 }
   id-pda-gender               AttributeType ::= { id-pda 3 }
   id-pda-countryOfCitizenship AttributeType ::= { id-pda 4 }
   id-pda-countryOfResidence   AttributeType ::= { id-pda 5 }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part17 : String := "   -- Certificate extensions"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part18 : String := "   id-pe-biometricInfo         OBJECT IDENTIFIER ::= { id-pe 2 }
   id-pe-qcStatements          OBJECT IDENTIFIER ::= { id-pe 3 }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part19 : String := "   -- QC statements"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part20 : String := "   id-qcs-pkixQCSyntax-v1      OBJECT IDENTIFIER ::= { id-qcs 1 }
   id-qcs-pkixQCSyntax-v2      OBJECT IDENTIFIER ::= { id-qcs 2 }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part21 : String := "   -- Personal data attributes"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part22 : String := "   dateOfBirth ATTRIBUTE ::= {
       WITH SYNTAX GeneralizedTime
       ID          id-pda-dateOfBirth }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part23 : String := "   placeOfBirth ATTRIBUTE ::= {
      WITH SYNTAX DirectoryString {ub-name}
      ID          id-pda-placeOfBirth }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part24 : String := "   gender ATTRIBUTE ::= {
       WITH SYNTAX PrintableString (SIZE(1) ^ FROM(\"M\"|\"F\"|\"m\"|\"f\"))
       ID          id-pda-gender }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part25 : String := "   countryOfCitizenship ATTRIBUTE ::= {
       WITH SYNTAX PrintableString (SIZE (2))
           (CONSTRAINED BY { -- ISO 3166 codes only -- })
       ID          id-pda-countryOfCitizenship }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part26 : String := "   countryOfResidence ATTRIBUTE ::= {
       WITH SYNTAX PrintableString (SIZE (2))
           (CONSTRAINED BY { -- ISO 3166 codes only -- })
       ID          id-pda-countryOfResidence }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part27 : String := "   -- Certificate extensions"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part28 : String := "   -- Biometric info extension"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part29 : String := "   biometricInfo  EXTENSION ::= {
       SYNTAX             BiometricSyntax
       IDENTIFIED BY      id-pe-biometricInfo }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part30 : String := "   BiometricSyntax ::= SEQUENCE OF BiometricData"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part31 : String := "   BiometricData ::= SEQUENCE {
       typeOfBiometricData TypeOfBiometricData,
       hashAlgorithm       AlgorithmIdentifier,
       biometricDataHash   OCTET STRING,
       sourceDataUri       IA5String OPTIONAL,
       ... -- For future extensions -- }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part32 : String := "   TypeOfBiometricData ::= CHOICE {
       predefinedBiometricType PredefinedBiometricType,
       biometricDataOid        OBJECT IDENTIFIER }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part33 : String := "   PredefinedBiometricType ::= INTEGER {
       picture(0), handwritten-signature(1)}
       (picture|handwritten-signature,...)"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part34 : String := "   -- QC Statements Extension
   -- NOTE: This extension does not allow to mix critical and
   -- non-critical Qualified Certificate Statements. Either all
   -- statements must be critical or all statements must be
   -- non-critical."

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part35 : String := "   qcStatements  EXTENSION ::= {
       SYNTAX        QCStatements
       IDENTIFIED BY id-pe-qcStatements }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part36 : String := "   QCStatements ::= SEQUENCE OF QCStatement"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part37 : String := "   QCStatement ::= SEQUENCE {
       statementId   QC-STATEMENT.&id({SupportedStatements}),
       statementInfo QC-STATEMENT.&Type
       ({SupportedStatements}{@statementId}) OPTIONAL }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part38 : String := "   QC-STATEMENT ::= CLASS {
       &id   OBJECT IDENTIFIER UNIQUE,
       &Type OPTIONAL }
       WITH SYNTAX {
       [SYNTAX &Type] IDENTIFIED BY &id }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part39 : String := "   qcStatement-1 QC-STATEMENT ::= { SYNTAX SemanticsInformation
       IDENTIFIED BY id-qcs-pkixQCSyntax-v1}
       --  This statement identifies conformance with requirements
       --  defined in RFC 3039 (Version 1). This statement
       --  may optionally contain additional semantics information
       --  as specified below."

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part40 : String := "   qcStatement-2 QC-STATEMENT ::= { SYNTAX SemanticsInformation
       IDENTIFIED BY id-qcs-pkixQCSyntax-v2}
       --  This statement identifies conformance with requirements
       --  defined in this Qualified Certificate profile
       --  (Version 2). This statement may optionally contain
       --  additional semantics information as specified below."

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part41 : String := "   SemanticsInformation ::= SEQUENCE {
       semanticsIdentifier         OBJECT IDENTIFIER OPTIONAL,
       nameRegistrationAuthorities NameRegistrationAuthorities OPTIONAL
       }(WITH COMPONENTS {..., semanticsIdentifier PRESENT}|
         WITH COMPONENTS {..., nameRegistrationAuthorities PRESENT})"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part42 : String := "   NameRegistrationAuthorities ::= SEQUENCE SIZE (1..MAX) OF GeneralName"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part43 : String := "   -- The following information object set is defined to constrain the
   -- set of attributes applications are required to recognize as QCSs.
   SupportedStatements QC-STATEMENT ::= {
       qcStatement-1 |
       qcStatement-2 , ... -- For future extensions -- }"

/-- (RFC 3739, A.2) -/
def PKIXqualified97.part44 : String := "   END"

/-- All of it. -/
def PKIXqualified97 : String := "\n\n".intercalate ([PKIXqualified97.part1, PKIXqualified97.part2, PKIXqualified97.part3, PKIXqualified97.part4, PKIXqualified97.part5, PKIXqualified97.part6, PKIXqualified97.part7, PKIXqualified97.part8, PKIXqualified97.part9, PKIXqualified97.part10, PKIXqualified97.part11, PKIXqualified97.part12, PKIXqualified97.part13, PKIXqualified97.part14, PKIXqualified97.part15, PKIXqualified97.part16, PKIXqualified97.part17, PKIXqualified97.part18, PKIXqualified97.part19, PKIXqualified97.part20, PKIXqualified97.part21, PKIXqualified97.part22, PKIXqualified97.part23, PKIXqualified97.part24, PKIXqualified97.part25, PKIXqualified97.part26, PKIXqualified97.part27, PKIXqualified97.part28, PKIXqualified97.part29, PKIXqualified97.part30, PKIXqualified97.part31, PKIXqualified97.part32, PKIXqualified97.part33, PKIXqualified97.part34, PKIXqualified97.part35, PKIXqualified97.part36, PKIXqualified97.part37, PKIXqualified97.part38, PKIXqualified97.part39, PKIXqualified97.part40, PKIXqualified97.part41, PKIXqualified97.part42, PKIXqualified97.part43, PKIXqualified97.part44])

end Crypto.Modules.Rfc3739
