/-!
# What RFC 5280 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5280

/-- (RFC 5280, 4.1) -/
def section_4_1.part1 : String := "   Certificate  ::=  SEQUENCE  {
        tbsCertificate       TBSCertificate,
        signatureAlgorithm   AlgorithmIdentifier,
        signatureValue       BIT STRING  }"

/-- (RFC 5280, 4.1) -/
def section_4_1.part2 : String := "   TBSCertificate  ::=  SEQUENCE  {
        version         [0]  EXPLICIT Version DEFAULT v1,
        serialNumber         CertificateSerialNumber,
        signature            AlgorithmIdentifier,
        issuer               Name,
        validity             Validity,
        subject              Name,
        subjectPublicKeyInfo SubjectPublicKeyInfo,
        issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,"

/-- (RFC 5280, 4.1) -/
def section_4_1.part3 : String := "                             -- If present, version MUST be v2 or v3"

/-- (RFC 5280, 4.1) -/
def section_4_1.part4 : String := "        subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,"

/-- (RFC 5280, 4.1) -/
def section_4_1.part5 : String := "                             -- If present, version MUST be v2 or v3
        extensions      [3]  EXPLICIT Extensions OPTIONAL"

/-- (RFC 5280, 4.1) -/
def section_4_1.part6 : String := "                             -- If present, version MUST be v3
        }"

/-- (RFC 5280, 4.1) -/
def section_4_1.part7 : String := "   Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }"

/-- (RFC 5280, 4.1) -/
def section_4_1.part8 : String := "   CertificateSerialNumber  ::=  INTEGER"

/-- (RFC 5280, 4.1) -/
def section_4_1.part9 : String := "   Validity ::= SEQUENCE {
        notBefore      Time,
        notAfter       Time }"

/-- (RFC 5280, 4.1) -/
def section_4_1.part10 : String := "   Time ::= CHOICE {
        utcTime        UTCTime,
        generalTime    GeneralizedTime }"

/-- (RFC 5280, 4.1) -/
def section_4_1.part11 : String := "   UniqueIdentifier  ::=  BIT STRING"

/-- (RFC 5280, 4.1) -/
def section_4_1.part12 : String := "   SubjectPublicKeyInfo  ::=  SEQUENCE  {
        algorithm            AlgorithmIdentifier,
        subjectPublicKey     BIT STRING  }"

/-- (RFC 5280, 4.1) -/
def section_4_1.part13 : String := "   Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension"

/-- (RFC 5280, 4.1) -/
def section_4_1.part14 : String := "   Extension  ::=  SEQUENCE  {
        extnID      OBJECT IDENTIFIER,
        critical    BOOLEAN DEFAULT FALSE,
        extnValue   OCTET STRING
                    -- contains the DER encoding of an ASN.1 value
                    -- corresponding to the extension type identified
                    -- by extnID
        }"

/-- All of it. -/
def section_4_1 : String := "\n\n".intercalate ([section_4_1.part1, section_4_1.part2, section_4_1.part3, section_4_1.part4, section_4_1.part5, section_4_1.part6, section_4_1.part7, section_4_1.part8, section_4_1.part9, section_4_1.part10, section_4_1.part11, section_4_1.part12, section_4_1.part13, section_4_1.part14])

/-- (RFC 5280, 4.1.1.2) -/
def section_4_1_1_2 : String := "   AlgorithmIdentifier  ::=  SEQUENCE  {
        algorithm               OBJECT IDENTIFIER,
        parameters              ANY DEFINED BY algorithm OPTIONAL  }"

/-- (see RFC 5280, 4.1.2.4) -/
def section_4_1_2_4.part1 : String := "   Name ::= CHOICE { -- only one possibility for now --
     rdnSequence  RDNSequence }"

/-- (see RFC 5280, 4.1.2.4) -/
def section_4_1_2_4.part2 : String := "   RDNSequence ::= SEQUENCE OF RelativeDistinguishedName"

/-- (see RFC 5280, 4.1.2.4) -/
def section_4_1_2_4.part3 : String := "   RelativeDistinguishedName ::=
     SET SIZE (1..MAX) OF AttributeTypeAndValue"

/-- (see RFC 5280, 4.1.2.4) -/
def section_4_1_2_4.part4 : String := "   AttributeTypeAndValue ::= SEQUENCE {
     type     AttributeType,
     value    AttributeValue }"

/-- (see RFC 5280, 4.1.2.4) -/
def section_4_1_2_4.part5 : String := "   AttributeType ::= OBJECT IDENTIFIER"

/-- (see RFC 5280, 4.1.2.4) -/
def section_4_1_2_4.part6 : String := "   AttributeValue ::= ANY -- DEFINED BY AttributeType"

/-- (see RFC 5280, 4.1.2.4) -/
def section_4_1_2_4.part7 : String := "   DirectoryString ::= CHOICE {
         teletexString           TeletexString (SIZE (1..MAX)),
         printableString         PrintableString (SIZE (1..MAX)),
         universalString         UniversalString (SIZE (1..MAX)),
         utf8String              UTF8String (SIZE (1..MAX)),
         bmpString               BMPString (SIZE (1..MAX)) }"

/-- All of it. -/
def section_4_1_2_4 : String := "\n\n".intercalate ([section_4_1_2_4.part1, section_4_1_2_4.part2, section_4_1_2_4.part3, section_4_1_2_4.part4, section_4_1_2_4.part5, section_4_1_2_4.part6, section_4_1_2_4.part7])

/-- (RFC 5280, 4.2.1) -/
def section_4_2_1 : String := "   id-ce   OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }"

/-- (RFC 5280, 4.2.1.1) -/
def section_4_2_1_1.part1 : String := "   id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }"

/-- (RFC 5280, 4.2.1.1) -/
def section_4_2_1_1.part2 : String := "   AuthorityKeyIdentifier ::= SEQUENCE {
      keyIdentifier             [0] KeyIdentifier           OPTIONAL,
      authorityCertIssuer       [1] GeneralNames            OPTIONAL,
      authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL  }"

/-- (RFC 5280, 4.2.1.1) -/
def section_4_2_1_1.part3 : String := "   KeyIdentifier ::= OCTET STRING"

/-- All of it. -/
def section_4_2_1_1 : String := "\n\n".intercalate ([section_4_2_1_1.part1, section_4_2_1_1.part2, section_4_2_1_1.part3])

/-- (RFC 5280, 4.2.1.2) -/
def section_4_2_1_2.part1 : String := "   id-ce-subjectKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 14 }"

/-- (RFC 5280, 4.2.1.2) -/
def section_4_2_1_2.part2 : String := "   SubjectKeyIdentifier ::= KeyIdentifier"

/-- All of it. -/
def section_4_2_1_2 : String := "\n\n".intercalate ([section_4_2_1_2.part1, section_4_2_1_2.part2])

/-- (RFC 5280, 4.2.1.3) -/
def section_4_2_1_3.part1 : String := "      id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }"

/-- (RFC 5280, 4.2.1.3) -/
def section_4_2_1_3.part2 : String := "      KeyUsage ::= BIT STRING {
           digitalSignature        (0),
           nonRepudiation          (1), -- recent editions of X.509 have
                                -- renamed this bit to contentCommitment
           keyEncipherment         (2),
           dataEncipherment        (3),
           keyAgreement            (4),
           keyCertSign             (5),
           cRLSign                 (6),
           encipherOnly            (7),
           decipherOnly            (8) }"

/-- All of it. -/
def section_4_2_1_3 : String := "\n\n".intercalate ([section_4_2_1_3.part1, section_4_2_1_3.part2])

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part1 : String := "   id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part2 : String := "   anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part3 : String := "   CertificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part4 : String := "   PolicyInformation ::= SEQUENCE {
        policyIdentifier   CertPolicyId,
        policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                                PolicyQualifierInfo OPTIONAL }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part5 : String := "   CertPolicyId ::= OBJECT IDENTIFIER"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part6 : String := "   PolicyQualifierInfo ::= SEQUENCE {
        policyQualifierId  PolicyQualifierId,
        qualifier          ANY DEFINED BY policyQualifierId }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part7 : String := "   -- policyQualifierIds for Internet policy qualifiers"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part8 : String := "   id-qt          OBJECT IDENTIFIER ::=  { id-pkix 2 }
   id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
   id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part9 : String := "   PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part10 : String := "   Qualifier ::= CHOICE {
        cPSuri           CPSuri,
        userNotice       UserNotice }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part11 : String := "   CPSuri ::= IA5String"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part12 : String := "   UserNotice ::= SEQUENCE {
        noticeRef        NoticeReference OPTIONAL,
        explicitText     DisplayText OPTIONAL }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part13 : String := "   NoticeReference ::= SEQUENCE {
        organization     DisplayText,
        noticeNumbers    SEQUENCE OF INTEGER }"

/-- (RFC 5280, 4.2.1.4, erratum 3579) -/
def section_4_2_1_4.part14 : String := "   DisplayText ::= CHOICE {
        ia5String        IA5String      (SIZE (1..200)),
        visibleString    VisibleString  (SIZE (1..200)),
        bmpString        BMPString      (SIZE (1..200)),
        utf8String       UTF8String     (SIZE (1..200)) }"

/-- All of it. -/
def section_4_2_1_4 : String := "\n\n".intercalate ([section_4_2_1_4.part1, section_4_2_1_4.part2, section_4_2_1_4.part3, section_4_2_1_4.part4, section_4_2_1_4.part5, section_4_2_1_4.part6, section_4_2_1_4.part7, section_4_2_1_4.part8, section_4_2_1_4.part9, section_4_2_1_4.part10, section_4_2_1_4.part11, section_4_2_1_4.part12, section_4_2_1_4.part13, section_4_2_1_4.part14])

/-- (RFC 5280, 4.2.1.5) -/
def section_4_2_1_5.part1 : String := "   id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }"

/-- (RFC 5280, 4.2.1.5) -/
def section_4_2_1_5.part2 : String := "   PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
        issuerDomainPolicy      CertPolicyId,
        subjectDomainPolicy     CertPolicyId }"

/-- All of it. -/
def section_4_2_1_5 : String := "\n\n".intercalate ([section_4_2_1_5.part1, section_4_2_1_5.part2])

/-- (RFC 5280, 4.2.1.6) -/
def section_4_2_1_6.part1 : String := "   id-ce-subjectAltName OBJECT IDENTIFIER ::=  { id-ce 17 }"

/-- (RFC 5280, 4.2.1.6) -/
def section_4_2_1_6.part2 : String := "   SubjectAltName ::= GeneralNames"

/-- (RFC 5280, 4.2.1.6) -/
def section_4_2_1_6.part3 : String := "   GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName"

/-- (RFC 5280, 4.2.1.6) -/
def section_4_2_1_6.part4 : String := "   GeneralName ::= CHOICE {
        otherName                       [0]     OtherName,
        rfc822Name                      [1]     IA5String,
        dNSName                         [2]     IA5String,
        x400Address                     [3]     ORAddress,
        directoryName                   [4]     Name,
        ediPartyName                    [5]     EDIPartyName,
        uniformResourceIdentifier       [6]     IA5String,
        iPAddress                       [7]     OCTET STRING,
        registeredID                    [8]     OBJECT IDENTIFIER }"

/-- (RFC 5280, 4.2.1.6) -/
def section_4_2_1_6.part5 : String := "   OtherName ::= SEQUENCE {
        type-id    OBJECT IDENTIFIER,
        value      [0] EXPLICIT ANY DEFINED BY type-id }"

/-- (RFC 5280, 4.2.1.6) -/
def section_4_2_1_6.part6 : String := "   EDIPartyName ::= SEQUENCE {
        nameAssigner            [0]     DirectoryString OPTIONAL,
        partyName               [1]     DirectoryString }"

/-- All of it. -/
def section_4_2_1_6 : String := "\n\n".intercalate ([section_4_2_1_6.part1, section_4_2_1_6.part2, section_4_2_1_6.part3, section_4_2_1_6.part4, section_4_2_1_6.part5, section_4_2_1_6.part6])

/-- (RFC 5280, 4.2.1.7) -/
def section_4_2_1_7.part1 : String := "   id-ce-issuerAltName OBJECT IDENTIFIER ::=  { id-ce 18 }"

/-- (RFC 5280, 4.2.1.7) -/
def section_4_2_1_7.part2 : String := "   IssuerAltName ::= GeneralNames"

/-- All of it. -/
def section_4_2_1_7 : String := "\n\n".intercalate ([section_4_2_1_7.part1, section_4_2_1_7.part2])

/-- (RFC 5280, 4.2.1.8) -/
def section_4_2_1_8.part1 : String := "   id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }"

/-- (RFC 5280, 4.2.1.8) -/
def section_4_2_1_8.part2 : String := "   SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF Attribute"

/-- All of it. -/
def section_4_2_1_8 : String := "\n\n".intercalate ([section_4_2_1_8.part1, section_4_2_1_8.part2])

/-- (RFC 5280, 4.2.1.9) -/
def section_4_2_1_9.part1 : String := "   id-ce-basicConstraints OBJECT IDENTIFIER ::=  { id-ce 19 }"

/-- (RFC 5280, 4.2.1.9) -/
def section_4_2_1_9.part2 : String := "   BasicConstraints ::= SEQUENCE {
        cA                      BOOLEAN DEFAULT FALSE,
        pathLenConstraint       INTEGER (0..MAX) OPTIONAL }"

/-- All of it. -/
def section_4_2_1_9 : String := "\n\n".intercalate ([section_4_2_1_9.part1, section_4_2_1_9.part2])

/-- (RFC 5280, 4.2.1.10) -/
def section_4_2_1_10.part1 : String := "      id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }"

/-- (RFC 5280, 4.2.1.10) -/
def section_4_2_1_10.part2 : String := "      NameConstraints ::= SEQUENCE {
           permittedSubtrees       [0]     GeneralSubtrees OPTIONAL,
           excludedSubtrees        [1]     GeneralSubtrees OPTIONAL }"

/-- (RFC 5280, 4.2.1.10) -/
def section_4_2_1_10.part3 : String := "      GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree
      GeneralSubtree ::= SEQUENCE {
           base                    GeneralName,
           minimum         [0]     BaseDistance DEFAULT 0,
           maximum         [1]     BaseDistance OPTIONAL }"

/-- (RFC 5280, 4.2.1.10) -/
def section_4_2_1_10.part4 : String := "      BaseDistance ::= INTEGER (0..MAX)"

/-- All of it. -/
def section_4_2_1_10 : String := "\n\n".intercalate ([section_4_2_1_10.part1, section_4_2_1_10.part2, section_4_2_1_10.part3, section_4_2_1_10.part4])

/-- (RFC 5280, 4.2.1.11) -/
def section_4_2_1_11.part1 : String := "   id-ce-policyConstraints OBJECT IDENTIFIER ::=  { id-ce 36 }"

/-- (RFC 5280, 4.2.1.11) -/
def section_4_2_1_11.part2 : String := "   PolicyConstraints ::= SEQUENCE {
        requireExplicitPolicy           [0] SkipCerts OPTIONAL,
        inhibitPolicyMapping            [1] SkipCerts OPTIONAL }"

/-- (RFC 5280, 4.2.1.11) -/
def section_4_2_1_11.part3 : String := "   SkipCerts ::= INTEGER (0..MAX)"

/-- All of it. -/
def section_4_2_1_11 : String := "\n\n".intercalate ([section_4_2_1_11.part1, section_4_2_1_11.part2, section_4_2_1_11.part3])

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12.part1 : String := "   id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12.part2 : String := "   ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12.part3 : String := "   KeyPurposeId ::= OBJECT IDENTIFIER"

/-- All of it. -/
def section_4_2_1_12 : String := "\n\n".intercalate ([section_4_2_1_12.part1, section_4_2_1_12.part2, section_4_2_1_12.part3])

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part1 : String := "   anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part2 : String := "   id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part3 : String := "   id-kp-serverAuth             OBJECT IDENTIFIER ::= { id-kp 1 }
   -- TLS WWW server authentication
   -- Key usage bits that may be consistent: digitalSignature,
   -- keyEncipherment or keyAgreement"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part4 : String := "   id-kp-clientAuth             OBJECT IDENTIFIER ::= { id-kp 2 }
   -- TLS WWW client authentication
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or keyAgreement"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part5 : String := "   id-kp-codeSigning             OBJECT IDENTIFIER ::= { id-kp 3 }
   -- Signing of downloadable executable code
   -- Key usage bits that may be consistent: digitalSignature"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part6 : String := "   id-kp-emailProtection         OBJECT IDENTIFIER ::= { id-kp 4 }
   -- Email protection
   -- Key usage bits that may be consistent: digitalSignature,
   -- nonRepudiation, and/or (keyEncipherment or keyAgreement)"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part7 : String := "   id-kp-timeStamping            OBJECT IDENTIFIER ::= { id-kp 8 }
   -- Binding the hash of an object to a time
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or nonRepudiation"

/-- (RFC 5280, 4.2.1.12) -/
def section_4_2_1_12'1.part8 : String := "   id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
   -- Signing OCSP responses
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or nonRepudiation"

/-- All of it. -/
def section_4_2_1_12'1 : String := "\n\n".intercalate ([section_4_2_1_12'1.part1, section_4_2_1_12'1.part2, section_4_2_1_12'1.part3, section_4_2_1_12'1.part4, section_4_2_1_12'1.part5, section_4_2_1_12'1.part6, section_4_2_1_12'1.part7, section_4_2_1_12'1.part8])

/-- (RFC 5280, 4.2.1.13) -/
def section_4_2_1_13.part1 : String := "   id-ce-cRLDistributionPoints OBJECT IDENTIFIER ::=  { id-ce 31 }"

/-- (RFC 5280, 4.2.1.13) -/
def section_4_2_1_13.part2 : String := "   CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint"

/-- (RFC 5280, 4.2.1.13) -/
def section_4_2_1_13.part3 : String := "   DistributionPoint ::= SEQUENCE {
        distributionPoint       [0]     DistributionPointName OPTIONAL,
        reasons                 [1]     ReasonFlags OPTIONAL,
        cRLIssuer               [2]     GeneralNames OPTIONAL }"

/-- (RFC 5280, 4.2.1.13) -/
def section_4_2_1_13.part4 : String := "   DistributionPointName ::= CHOICE {
        fullName                [0]     GeneralNames,
        nameRelativeToCRLIssuer [1]     RelativeDistinguishedName }"

/-- (RFC 5280, 4.2.1.13) -/
def section_4_2_1_13.part5 : String := "   ReasonFlags ::= BIT STRING {
        unused                  (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
        privilegeWithdrawn      (7),
        aACompromise            (8) }"

/-- All of it. -/
def section_4_2_1_13 : String := "\n\n".intercalate ([section_4_2_1_13.part1, section_4_2_1_13.part2, section_4_2_1_13.part3, section_4_2_1_13.part4, section_4_2_1_13.part5])

/-- (RFC 5280, 4.2.1.14) -/
def section_4_2_1_14.part1 : String := "   id-ce-inhibitAnyPolicy OBJECT IDENTIFIER ::=  { id-ce 54 }"

/-- (RFC 5280, 4.2.1.14) -/
def section_4_2_1_14.part2 : String := "   InhibitAnyPolicy ::= SkipCerts"

/-- (RFC 5280, 4.2.1.14) -/
def section_4_2_1_14.part3 : String := "   SkipCerts ::= INTEGER (0..MAX)"

/-- All of it. -/
def section_4_2_1_14 : String := "\n\n".intercalate ([section_4_2_1_14.part1, section_4_2_1_14.part2, section_4_2_1_14.part3])

/-- (RFC 5280, 4.2.1.15) -/
def section_4_2_1_15.part1 : String := "   id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }"

/-- (RFC 5280, 4.2.1.15) -/
def section_4_2_1_15.part2 : String := "   FreshestCRL ::= CRLDistributionPoints"

/-- All of it. -/
def section_4_2_1_15 : String := "\n\n".intercalate ([section_4_2_1_15.part1, section_4_2_1_15.part2])

/-- (RFC 5280, 4.2.2) -/
def section_4_2_2.part1 : String := "      id-pkix  OBJECT IDENTIFIER  ::=
               { iso(1) identified-organization(3) dod(6) internet(1)
                       security(5) mechanisms(5) pkix(7) }"

/-- (RFC 5280, 4.2.2) -/
def section_4_2_2.part2 : String := "      id-pe  OBJECT IDENTIFIER  ::=  { id-pkix 1 }"

/-- All of it. -/
def section_4_2_2 : String := "\n\n".intercalate ([section_4_2_2.part1, section_4_2_2.part2])

/-- (see RFC 5280, 4.2.2.1) -/
def section_4_2_2_1.part1 : String := "   id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }"

/-- (see RFC 5280, 4.2.2.1) -/
def section_4_2_2_1.part2 : String := "   AuthorityInfoAccessSyntax  ::=
           SEQUENCE SIZE (1..MAX) OF AccessDescription"

/-- (see RFC 5280, 4.2.2.1) -/
def section_4_2_2_1.part3 : String := "   AccessDescription  ::=  SEQUENCE {
           accessMethod          OBJECT IDENTIFIER,
           accessLocation        GeneralName  }"

/-- (see RFC 5280, 4.2.2.1) -/
def section_4_2_2_1.part4 : String := "   id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }"

/-- (see RFC 5280, 4.2.2.1) -/
def section_4_2_2_1.part5 : String := "   id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }"

/-- (see RFC 5280, 4.2.2.1) -/
def section_4_2_2_1.part6 : String := "   id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }"

/-- All of it. -/
def section_4_2_2_1 : String := "\n\n".intercalate ([section_4_2_2_1.part1, section_4_2_2_1.part2, section_4_2_2_1.part3, section_4_2_2_1.part4, section_4_2_2_1.part5, section_4_2_2_1.part6])

/-- (RFC 5280, 4.2.2.2) -/
def section_4_2_2_2.part1 : String := "   id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }"

/-- (RFC 5280, 4.2.2.2) -/
def section_4_2_2_2.part2 : String := "   SubjectInfoAccessSyntax  ::=
           SEQUENCE SIZE (1..MAX) OF AccessDescription"

/-- (RFC 5280, 4.2.2.2) -/
def section_4_2_2_2.part3 : String := "   AccessDescription  ::=  SEQUENCE {
           accessMethod          OBJECT IDENTIFIER,
           accessLocation        GeneralName  }"

/-- All of it. -/
def section_4_2_2_2 : String := "\n\n".intercalate ([section_4_2_2_2.part1, section_4_2_2_2.part2, section_4_2_2_2.part3])

/-- (RFC 5280, 4.2.2.2) -/
def section_4_2_2_2'1.part1 : String := "   id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }"

/-- (RFC 5280, 4.2.2.2) -/
def section_4_2_2_2'1.part2 : String := "   id-ad-caRepository OBJECT IDENTIFIER ::= { id-ad 5 }"

/-- (RFC 5280, 4.2.2.2) -/
def section_4_2_2_2'1.part3 : String := "   id-ad-timeStamping OBJECT IDENTIFIER ::= { id-ad 3 }"

/-- All of it. -/
def section_4_2_2_2'1 : String := "\n\n".intercalate ([section_4_2_2_2'1.part1, section_4_2_2_2'1.part2, section_4_2_2_2'1.part3])

/-- (RFC 5280, 5.1) -/
def section_5_1.part1 : String := "   CertificateList  ::=  SEQUENCE  {
        tbsCertList          TBSCertList,
        signatureAlgorithm   AlgorithmIdentifier,
        signatureValue       BIT STRING  }"

/-- (RFC 5280, 5.1) -/
def section_5_1.part2 : String := "   TBSCertList  ::=  SEQUENCE  {
        version                 Version OPTIONAL,"

/-- (RFC 5280, 5.1) -/
def section_5_1.part3 : String := "                                     -- if present, MUST be v2
        signature               AlgorithmIdentifier,
        issuer                  Name,
        thisUpdate              Time,
        nextUpdate              Time OPTIONAL,
        revokedCertificates     SEQUENCE OF SEQUENCE  {
             userCertificate         CertificateSerialNumber,
             revocationDate          Time,
             crlEntryExtensions      Extensions OPTIONAL"

/-- (RFC 5280, 5.1) -/
def section_5_1.part4 : String := "                                      -- if present, version MUST be v2
                                  }  OPTIONAL,
        crlExtensions           [0]  EXPLICIT Extensions OPTIONAL"

/-- (RFC 5280, 5.1) -/
def section_5_1.part5 : String := "                                      -- if present, version MUST be v2
                                  }"

/-- All of it. -/
def section_5_1 : String := "\n\n".intercalate ([section_5_1.part1, section_5_1.part2, section_5_1.part3, section_5_1.part4, section_5_1.part5])

/-- (RFC 5280, 5.2.3) -/
def section_5_2_3.part1 : String := "   id-ce-cRLNumber OBJECT IDENTIFIER ::= { id-ce 20 }"

/-- (RFC 5280, 5.2.3) -/
def section_5_2_3.part2 : String := "   CRLNumber ::= INTEGER (0..MAX)"

/-- All of it. -/
def section_5_2_3 : String := "\n\n".intercalate ([section_5_2_3.part1, section_5_2_3.part2])

/-- (RFC 5280, 5.2.4) -/
def section_5_2_4.part1 : String := "   id-ce-deltaCRLIndicator OBJECT IDENTIFIER ::= { id-ce 27 }"

/-- (RFC 5280, 5.2.4) -/
def section_5_2_4.part2 : String := "   BaseCRLNumber ::= CRLNumber"

/-- All of it. -/
def section_5_2_4 : String := "\n\n".intercalate ([section_5_2_4.part1, section_5_2_4.part2])

/-- (RFC 5280, 5.2.5) -/
def section_5_2_5.part1 : String := "   id-ce-issuingDistributionPoint OBJECT IDENTIFIER ::= { id-ce 28 }"

/-- (RFC 5280, 5.2.5) -/
def section_5_2_5.part2 : String := "   IssuingDistributionPoint ::= SEQUENCE {
        distributionPoint          [0] DistributionPointName OPTIONAL,
        onlyContainsUserCerts      [1] BOOLEAN DEFAULT FALSE,
        onlyContainsCACerts        [2] BOOLEAN DEFAULT FALSE,
        onlySomeReasons            [3] ReasonFlags OPTIONAL,
        indirectCRL                [4] BOOLEAN DEFAULT FALSE,
        onlyContainsAttributeCerts [5] BOOLEAN DEFAULT FALSE }"

/-- All of it. -/
def section_5_2_5 : String := "\n\n".intercalate ([section_5_2_5.part1, section_5_2_5.part2])

/-- (RFC 5280, 5.2.6) -/
def section_5_2_6.part1 : String := "   id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }"

/-- (RFC 5280, 5.2.6) -/
def section_5_2_6.part2 : String := "   FreshestCRL ::= CRLDistributionPoints"

/-- All of it. -/
def section_5_2_6 : String := "\n\n".intercalate ([section_5_2_6.part1, section_5_2_6.part2])

/-- (RFC 5280, 5.3.1) -/
def section_5_3_1.part1 : String := "   id-ce-cRLReasons OBJECT IDENTIFIER ::= { id-ce 21 }"

/-- (RFC 5280, 5.3.1) -/
def section_5_3_1.part2 : String := "   -- reasonCode ::= { CRLReason }"

/-- (RFC 5280, 5.3.1) -/
def section_5_3_1.part3 : String := "   CRLReason ::= ENUMERATED {
        unspecified             (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),"

/-- (RFC 5280, 5.3.1) -/
def section_5_3_1.part4 : String := "             -- value 7 is not used
        removeFromCRL           (8),
        privilegeWithdrawn      (9),
        aACompromise           (10) }"

/-- All of it. -/
def section_5_3_1 : String := "\n\n".intercalate ([section_5_3_1.part1, section_5_3_1.part2, section_5_3_1.part3, section_5_3_1.part4])

/-- (RFC 5280, 5.3.2) -/
def section_5_3_2.part1 : String := "   id-ce-invalidityDate OBJECT IDENTIFIER ::= { id-ce 24 }"

/-- (RFC 5280, 5.3.2) -/
def section_5_3_2.part2 : String := "   InvalidityDate ::=  GeneralizedTime"

/-- All of it. -/
def section_5_3_2 : String := "\n\n".intercalate ([section_5_3_2.part1, section_5_3_2.part2])

/-- (RFC 5280, 5.3.3) -/
def section_5_3_3.part1 : String := "   id-ce-certificateIssuer   OBJECT IDENTIFIER ::= { id-ce 29 }"

/-- (RFC 5280, 5.3.3) -/
def section_5_3_3.part2 : String := "   CertificateIssuer ::=     GeneralNames"

/-- All of it. -/
def section_5_3_3 : String := "\n\n".intercalate ([section_5_3_3.part1, section_5_3_3.part2])

end Crypto.Pieces.Rfc5280
