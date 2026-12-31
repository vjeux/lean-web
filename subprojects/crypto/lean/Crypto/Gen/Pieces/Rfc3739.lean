/-!
# What RFC 3739 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc3739

/-- (RFC 3739, 3.2.6) -/
def section_3_2_6.part1 : String := "      qcStatements  EXTENSION ::= {
          SYNTAX             QCStatements
          IDENTIFIED BY      id-pe-qcStatements }"

/-- (RFC 3739, 3.2.6) -/
def section_3_2_6.part2 : String := "      -- NOTE: This extension does not allow to mix critical and
      -- non-critical Qualified Certificate Statements. Either all
      -- statements must be critical or all statements must be
      -- non-critical."

/-- (RFC 3739, 3.2.6) -/
def section_3_2_6.part3 : String := "      id-pe-qcStatements     OBJECT IDENTIFIER ::= { id-pe 3 }"

/-- (RFC 3739, 3.2.6) -/
def section_3_2_6.part4 : String := "      QCStatements ::= SEQUENCE OF QCStatement
      QCStatement ::= SEQUENCE {
          statementId   QC-STATEMENT.&Id({SupportedStatements}),
          statementInfo QC-STATEMENT.&Type
          ({SupportedStatements}{@statementId}) OPTIONAL }"

/-- (RFC 3739, 3.2.6) -/
def section_3_2_6.part5 : String := "      SupportedStatements QC-STATEMENT ::= { qcStatement-1,...}"

/-- All of it. -/
def section_3_2_6 : String := "\n\n".intercalate ([section_3_2_6.part1, section_3_2_6.part2, section_3_2_6.part3, section_3_2_6.part4, section_3_2_6.part5])

/-- (RFC 3739, 3.2.6.1) -/
def section_3_2_6_1.part1 : String := "      qcStatement-1 QC-STATEMENT ::= { SYNTAX SemanticsInformation
          IDENTIFIED BY id-qcs-pkixQCSyntax-v1 }
      --  This statement identifies conformance with requirements
      --  defined in RFC 3039 (Version 1). This statement may
      --  optionally contain additional semantics information as
      --  specified below."

/-- (RFC 3739, 3.2.6.1) -/
def section_3_2_6_1.part2 : String := "      qcStatement-2 QC-STATEMENT ::= { SYNTAX SemanticsInformation
          IDENTIFIED BY id-qcs-pkixQCSyntax-v2 }
      --  This statement identifies conformance with requirements
      --  defined in this Qualified Certificate profile
      --  (Version 2). This statement may optionally contain
      --  additional semantics information as specified below."

/-- (RFC 3739, 3.2.6.1) -/
def section_3_2_6_1.part3 : String := "      SemanticsInformation ::= SEQUENCE {
          semanticsIdentifier        OBJECT IDENTIFIER   OPTIONAL,
          nameRegistrationAuthorities NameRegistrationAuthorities
                                                          OPTIONAL }
          (WITH COMPONENTS {..., semanticsIdentifier PRESENT}|
           WITH COMPONENTS {..., nameRegistrationAuthorities PRESENT})"

/-- (RFC 3739, 3.2.6.1) -/
def section_3_2_6_1.part4 : String := "      NameRegistrationAuthorities ::=  SEQUENCE SIZE (1..MAX) OF
          GeneralName"

/-- All of it. -/
def section_3_2_6_1 : String := "\n\n".intercalate ([section_3_2_6_1.part1, section_3_2_6_1.part2, section_3_2_6_1.part3, section_3_2_6_1.part4])

end Crypto.Pieces.Rfc3739
