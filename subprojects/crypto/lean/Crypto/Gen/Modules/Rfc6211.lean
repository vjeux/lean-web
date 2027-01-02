/-!
# The modules of RFC 6211

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc6211

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part1 : String := "  CMSAlgorithmProtectionAttribute
    { iso(1) member-body(2) us(840) rsadsi(113549)
      pkcs(1) pkcs-9(9) smime(16) modules(0)
      id-mod-cms-algorithmProtect(52) }
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
   IMPORTS"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part2 : String := "     -- Cryptographic Message Syntax (CMS) [CMS]"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part3 : String := "     DigestAlgorithmIdentifier, MessageAuthenticationCodeAlgorithm,
     SignatureAlgorithmIdentifier
     FROM  CryptographicMessageSyntax-2009
       { iso(1) member-body(2) us(840) rsadsi(113549)
         pkcs(1) pkcs-9(9) smime(16) modules(0) id-mod-cms-2004-02(41) }"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part4 : String := "     -- Common PKIX structures [RFC5912]"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part5 : String := "     ATTRIBUTE
     FROM PKIX-CommonTypes-2009
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-pkixCommon-02(57)};"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part6 : String := "     --
     --  The CMS Algorithm Protection attribute is a Signed Attribute or
     --  an Authenticated Attribute.
     --
     --  Add this attribute to SignedAttributesSet in [CMS]
     --  Add this attribute to AuthAttributeSet in [CMS]
     --"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part7 : String := "     aa-cmsAlgorithmProtection ATTRIBUTE ::= {
        TYPE CMSAlgorithmProtection
        IDENTIFIED BY { id-aa-cmsAlgorithmProtect }
     }"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part8 : String := "     id-aa-cmsAlgorithmProtect OBJECT IDENTIFIER ::= {
        iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
        pkcs9(9) 52 }"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part9 : String := "     CMSAlgorithmProtection ::= SEQUENCE {
        digestAlgorithm         DigestAlgorithmIdentifier,
        signatureAlgorithm  [1] SignatureAlgorithmIdentifier OPTIONAL,
        macAlgorithm        [2] MessageAuthenticationCodeAlgorithm
                                          OPTIONAL
     }
     (WITH COMPONENTS { signatureAlgorithm PRESENT,
                        macAlgorithm ABSENT } |
      WITH COMPONENTS { signatureAlgorithm ABSENT,
                        macAlgorithm PRESENT })"

/-- (RFC 6211, appendix A) -/
def CMSAlgorithmProtectionAttribute.part10 : String := "  END"

/-- All of it. -/
def CMSAlgorithmProtectionAttribute : String := "\n\n".intercalate ([CMSAlgorithmProtectionAttribute.part1, CMSAlgorithmProtectionAttribute.part2, CMSAlgorithmProtectionAttribute.part3, CMSAlgorithmProtectionAttribute.part4, CMSAlgorithmProtectionAttribute.part5, CMSAlgorithmProtectionAttribute.part6, CMSAlgorithmProtectionAttribute.part7, CMSAlgorithmProtectionAttribute.part8, CMSAlgorithmProtectionAttribute.part9, CMSAlgorithmProtectionAttribute.part10])

end Crypto.Modules.Rfc6211
