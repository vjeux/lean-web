import IsoC.Text

/-!
# The grammar of C23

Written by `cargo xtask gen` from the text. Do not edit.
-/

namespace IsoC.Grammar

open IsoC

/-- The syntactic categories, in the order of the text. -/
inductive Rule where
  | token
  | preprocessingToken
  | keyword
  | identifier
  | identifierStart
  | identifierContinue
  | nondigit
  | digit
  | universalCharacterName
  | hexQuad
  | «constant»
  | integerConstant
  | decimalConstant
  | octalConstant
  | hexadecimalConstant
  | binaryConstant
  | hexadecimalPrefix
  | binaryPrefix
  | nonzeroDigit
  | octalDigit
  | hexadecimalDigitSequence
  | hexadecimalDigit
  | binaryDigit
  | integerSuffix
  | bitPreciseIntSuffix
  | unsignedSuffix
  | longSuffix
  | longLongSuffix
  | floatingConstant
  | decimalFloatingConstant
  | hexadecimalFloatingConstant
  | fractionalConstant
  | exponentPart
  | sign
  | digitSequence
  | hexadecimalFractionalConstant
  | binaryExponentPart
  | floatingSuffix
  | enumerationConstant
  | characterConstant
  | encodingPrefix
  | cCharSequence
  | cChar
  | escapeSequence
  | simpleEscapeSequence
  | octalEscapeSequence
  | hexadecimalEscapeSequence
  | predefinedConstant
  | stringLiteral
  | sCharSequence
  | sChar
  | punctuator
  | headerName
  | hCharSequence
  | hChar
  | qCharSequence
  | qChar
  | ppNumber
  | primaryExpression
  | genericSelection
  | genericAssocList
  | genericAssociation
  | postfixExpression
  | argumentExpressionList
  | compoundLiteral
  | storageClassSpecifiers
  | unaryExpression
  | unaryOperator
  | castExpression
  | multiplicativeExpression
  | additiveExpression
  | shiftExpression
  | relationalExpression
  | equalityExpression
  | andExpression
  | exclusiveOrExpression
  | inclusiveOrExpression
  | logicalAndExpression
  | logicalOrExpression
  | conditionalExpression
  | assignmentExpression
  | assignmentOperator
  | expression
  | constantExpression
  | «declaration»
  | declarationSpecifiers
  | declarationSpecifier
  | initDeclaratorList
  | initDeclarator
  | attributeDeclaration
  | storageClassSpecifier
  | typeSpecifier
  | structOrUnionSpecifier
  | structOrUnion
  | memberDeclarationList
  | memberDeclaration
  | specifierQualifierList
  | typeSpecifierQualifier
  | memberDeclaratorList
  | memberDeclarator
  | enumSpecifier
  | enumeratorList
  | enumerator
  | enumTypeSpecifier
  | atomicTypeSpecifier
  | typeofSpecifier
  | typeofSpecifierArgument
  | typeQualifier
  | functionSpecifier
  | alignmentSpecifier
  | declarator
  | directDeclarator
  | arrayDeclarator
  | functionDeclarator
  | pointer
  | typeQualifierList
  | parameterTypeList
  | parameterList
  | parameterDeclaration
  | typeName
  | abstractDeclarator
  | directAbstractDeclarator
  | arrayAbstractDeclarator
  | functionAbstractDeclarator
  | typedefName
  | bracedInitializer
  | initializer
  | initializerList
  | designation
  | designatorList
  | designator
  | staticAssertDeclaration
  | attributeSpecifierSequence
  | attributeSpecifier
  | attributeList
  | «attribute»
  | attributeToken
  | standardAttribute
  | attributePrefixedToken
  | attributePrefix
  | attributeArgumentClause
  | balancedTokenSequence
  | balancedToken
  | statement
  | unlabeledStatement
  | primaryBlock
  | secondaryBlock
  | label
  | labeledStatement
  | compoundStatement
  | blockItemList
  | blockItem
  | expressionStatement
  | selectionStatement
  | iterationStatement
  | jumpStatement
  | translationUnit
  | externalDeclaration
  | functionDefinition
  | functionBody
  | preprocessingFile
  | group
  | groupPart
  | ifSection
  | ifGroup
  | elifGroups
  | elifGroup
  | elseGroup
  | endifLine
  | controlLine
  | textLine
  | nonDirective
  | lparen
  | replacementList
  | ppTokens
  | newLine
  | identifierList
  | ppParameter
  | ppParameterName
  | ppStandardParameter
  | ppPrefixedParameter
  | ppParameterClause
  | ppBalancedTokenSequence
  | ppBalancedToken
  | embedParameterSequence
  | standardPragma
  | onOffSwitch
  | direction
  | decDirection
deriving DecidableEq, Repr, Hashable, Inhabited

namespace Rule

/-- What the text calls it. -/
def name : Rule → String
  | .token => "token"
  | .preprocessingToken => "preprocessing-token"
  | .keyword => "keyword"
  | .identifier => "identifier"
  | .identifierStart => "identifier-start"
  | .identifierContinue => "identifier-continue"
  | .nondigit => "nondigit"
  | .digit => "digit"
  | .universalCharacterName => "universal-character-name"
  | .hexQuad => "hex-quad"
  | .«constant» => "constant"
  | .integerConstant => "integer-constant"
  | .decimalConstant => "decimal-constant"
  | .octalConstant => "octal-constant"
  | .hexadecimalConstant => "hexadecimal-constant"
  | .binaryConstant => "binary-constant"
  | .hexadecimalPrefix => "hexadecimal-prefix"
  | .binaryPrefix => "binary-prefix"
  | .nonzeroDigit => "nonzero-digit"
  | .octalDigit => "octal-digit"
  | .hexadecimalDigitSequence => "hexadecimal-digit-sequence"
  | .hexadecimalDigit => "hexadecimal-digit"
  | .binaryDigit => "binary-digit"
  | .integerSuffix => "integer-suffix"
  | .bitPreciseIntSuffix => "bit-precise-int-suffix"
  | .unsignedSuffix => "unsigned-suffix"
  | .longSuffix => "long-suffix"
  | .longLongSuffix => "long-long-suffix"
  | .floatingConstant => "floating-constant"
  | .decimalFloatingConstant => "decimal-floating-constant"
  | .hexadecimalFloatingConstant => "hexadecimal-floating-constant"
  | .fractionalConstant => "fractional-constant"
  | .exponentPart => "exponent-part"
  | .sign => "sign"
  | .digitSequence => "digit-sequence"
  | .hexadecimalFractionalConstant => "hexadecimal-fractional-constant"
  | .binaryExponentPart => "binary-exponent-part"
  | .floatingSuffix => "floating-suffix"
  | .enumerationConstant => "enumeration-constant"
  | .characterConstant => "character-constant"
  | .encodingPrefix => "encoding-prefix"
  | .cCharSequence => "c-char-sequence"
  | .cChar => "c-char"
  | .escapeSequence => "escape-sequence"
  | .simpleEscapeSequence => "simple-escape-sequence"
  | .octalEscapeSequence => "octal-escape-sequence"
  | .hexadecimalEscapeSequence => "hexadecimal-escape-sequence"
  | .predefinedConstant => "predefined-constant"
  | .stringLiteral => "string-literal"
  | .sCharSequence => "s-char-sequence"
  | .sChar => "s-char"
  | .punctuator => "punctuator"
  | .headerName => "header-name"
  | .hCharSequence => "h-char-sequence"
  | .hChar => "h-char"
  | .qCharSequence => "q-char-sequence"
  | .qChar => "q-char"
  | .ppNumber => "pp-number"
  | .primaryExpression => "primary-expression"
  | .genericSelection => "generic-selection"
  | .genericAssocList => "generic-assoc-list"
  | .genericAssociation => "generic-association"
  | .postfixExpression => "postfix-expression"
  | .argumentExpressionList => "argument-expression-list"
  | .compoundLiteral => "compound-literal"
  | .storageClassSpecifiers => "storage-class-specifiers"
  | .unaryExpression => "unary-expression"
  | .unaryOperator => "unary-operator"
  | .castExpression => "cast-expression"
  | .multiplicativeExpression => "multiplicative-expression"
  | .additiveExpression => "additive-expression"
  | .shiftExpression => "shift-expression"
  | .relationalExpression => "relational-expression"
  | .equalityExpression => "equality-expression"
  | .andExpression => "AND-expression"
  | .exclusiveOrExpression => "exclusive-OR-expression"
  | .inclusiveOrExpression => "inclusive-OR-expression"
  | .logicalAndExpression => "logical-AND-expression"
  | .logicalOrExpression => "logical-OR-expression"
  | .conditionalExpression => "conditional-expression"
  | .assignmentExpression => "assignment-expression"
  | .assignmentOperator => "assignment-operator"
  | .expression => "expression"
  | .constantExpression => "constant-expression"
  | .«declaration» => "declaration"
  | .declarationSpecifiers => "declaration-specifiers"
  | .declarationSpecifier => "declaration-specifier"
  | .initDeclaratorList => "init-declarator-list"
  | .initDeclarator => "init-declarator"
  | .attributeDeclaration => "attribute-declaration"
  | .storageClassSpecifier => "storage-class-specifier"
  | .typeSpecifier => "type-specifier"
  | .structOrUnionSpecifier => "struct-or-union-specifier"
  | .structOrUnion => "struct-or-union"
  | .memberDeclarationList => "member-declaration-list"
  | .memberDeclaration => "member-declaration"
  | .specifierQualifierList => "specifier-qualifier-list"
  | .typeSpecifierQualifier => "type-specifier-qualifier"
  | .memberDeclaratorList => "member-declarator-list"
  | .memberDeclarator => "member-declarator"
  | .enumSpecifier => "enum-specifier"
  | .enumeratorList => "enumerator-list"
  | .enumerator => "enumerator"
  | .enumTypeSpecifier => "enum-type-specifier"
  | .atomicTypeSpecifier => "atomic-type-specifier"
  | .typeofSpecifier => "typeof-specifier"
  | .typeofSpecifierArgument => "typeof-specifier-argument"
  | .typeQualifier => "type-qualifier"
  | .functionSpecifier => "function-specifier"
  | .alignmentSpecifier => "alignment-specifier"
  | .declarator => "declarator"
  | .directDeclarator => "direct-declarator"
  | .arrayDeclarator => "array-declarator"
  | .functionDeclarator => "function-declarator"
  | .pointer => "pointer"
  | .typeQualifierList => "type-qualifier-list"
  | .parameterTypeList => "parameter-type-list"
  | .parameterList => "parameter-list"
  | .parameterDeclaration => "parameter-declaration"
  | .typeName => "type-name"
  | .abstractDeclarator => "abstract-declarator"
  | .directAbstractDeclarator => "direct-abstract-declarator"
  | .arrayAbstractDeclarator => "array-abstract-declarator"
  | .functionAbstractDeclarator => "function-abstract-declarator"
  | .typedefName => "typedef-name"
  | .bracedInitializer => "braced-initializer"
  | .initializer => "initializer"
  | .initializerList => "initializer-list"
  | .designation => "designation"
  | .designatorList => "designator-list"
  | .designator => "designator"
  | .staticAssertDeclaration => "static_assert-declaration"
  | .attributeSpecifierSequence => "attribute-specifier-sequence"
  | .attributeSpecifier => "attribute-specifier"
  | .attributeList => "attribute-list"
  | .«attribute» => "attribute"
  | .attributeToken => "attribute-token"
  | .standardAttribute => "standard-attribute"
  | .attributePrefixedToken => "attribute-prefixed-token"
  | .attributePrefix => "attribute-prefix"
  | .attributeArgumentClause => "attribute-argument-clause"
  | .balancedTokenSequence => "balanced-token-sequence"
  | .balancedToken => "balanced-token"
  | .statement => "statement"
  | .unlabeledStatement => "unlabeled-statement"
  | .primaryBlock => "primary-block"
  | .secondaryBlock => "secondary-block"
  | .label => "label"
  | .labeledStatement => "labeled-statement"
  | .compoundStatement => "compound-statement"
  | .blockItemList => "block-item-list"
  | .blockItem => "block-item"
  | .expressionStatement => "expression-statement"
  | .selectionStatement => "selection-statement"
  | .iterationStatement => "iteration-statement"
  | .jumpStatement => "jump-statement"
  | .translationUnit => "translation-unit"
  | .externalDeclaration => "external-declaration"
  | .functionDefinition => "function-definition"
  | .functionBody => "function-body"
  | .preprocessingFile => "preprocessing-file"
  | .group => "group"
  | .groupPart => "group-part"
  | .ifSection => "if-section"
  | .ifGroup => "if-group"
  | .elifGroups => "elif-groups"
  | .elifGroup => "elif-group"
  | .elseGroup => "else-group"
  | .endifLine => "endif-line"
  | .controlLine => "control-line"
  | .textLine => "text-line"
  | .nonDirective => "non-directive"
  | .lparen => "lparen"
  | .replacementList => "replacement-list"
  | .ppTokens => "pp-tokens"
  | .newLine => "new-line"
  | .identifierList => "identifier-list"
  | .ppParameter => "pp-parameter"
  | .ppParameterName => "pp-parameter-name"
  | .ppStandardParameter => "pp-standard-parameter"
  | .ppPrefixedParameter => "pp-prefixed-parameter"
  | .ppParameterClause => "pp-parameter-clause"
  | .ppBalancedTokenSequence => "pp-balanced-token-sequence"
  | .ppBalancedToken => "pp-balanced-token"
  | .embedParameterSequence => "embed-parameter-sequence"
  | .standardPragma => "standard-pragma"
  | .onOffSwitch => "on-off-switch"
  | .direction => "direction"
  | .decDirection => "dec-direction"

/-- The paragraph that defines it. -/
def place : Rule → Place
  | .token => ⟨"6.4.1", 1⟩
  | .preprocessingToken => ⟨"6.4.1", 1⟩
  | .keyword => ⟨"6.4.2", 1⟩
  | .identifier => ⟨"6.4.3.1", 1⟩
  | .identifierStart => ⟨"6.4.3.1", 1⟩
  | .identifierContinue => ⟨"6.4.3.1", 1⟩
  | .nondigit => ⟨"6.4.3.1", 1⟩
  | .digit => ⟨"6.4.3.1", 1⟩
  | .universalCharacterName => ⟨"6.4.4", 1⟩
  | .hexQuad => ⟨"6.4.4", 1⟩
  | .«constant» => ⟨"6.4.5.1", 1⟩
  | .integerConstant => ⟨"6.4.5.2", 1⟩
  | .decimalConstant => ⟨"6.4.5.2", 1⟩
  | .octalConstant => ⟨"6.4.5.2", 1⟩
  | .hexadecimalConstant => ⟨"6.4.5.2", 1⟩
  | .binaryConstant => ⟨"6.4.5.2", 1⟩
  | .hexadecimalPrefix => ⟨"6.4.5.2", 1⟩
  | .binaryPrefix => ⟨"6.4.5.2", 1⟩
  | .nonzeroDigit => ⟨"6.4.5.2", 1⟩
  | .octalDigit => ⟨"6.4.5.2", 1⟩
  | .hexadecimalDigitSequence => ⟨"6.4.5.2", 1⟩
  | .hexadecimalDigit => ⟨"6.4.5.2", 1⟩
  | .binaryDigit => ⟨"6.4.5.2", 1⟩
  | .integerSuffix => ⟨"6.4.5.2", 1⟩
  | .bitPreciseIntSuffix => ⟨"6.4.5.2", 1⟩
  | .unsignedSuffix => ⟨"6.4.5.2", 1⟩
  | .longSuffix => ⟨"6.4.5.2", 1⟩
  | .longLongSuffix => ⟨"6.4.5.2", 1⟩
  | .floatingConstant => ⟨"6.4.5.3", 1⟩
  | .decimalFloatingConstant => ⟨"6.4.5.3", 1⟩
  | .hexadecimalFloatingConstant => ⟨"6.4.5.3", 1⟩
  | .fractionalConstant => ⟨"6.4.5.3", 1⟩
  | .exponentPart => ⟨"6.4.5.3", 1⟩
  | .sign => ⟨"6.4.5.3", 1⟩
  | .digitSequence => ⟨"6.4.5.3", 1⟩
  | .hexadecimalFractionalConstant => ⟨"6.4.5.3", 1⟩
  | .binaryExponentPart => ⟨"6.4.5.3", 1⟩
  | .floatingSuffix => ⟨"6.4.5.3", 1⟩
  | .enumerationConstant => ⟨"6.4.5.4", 1⟩
  | .characterConstant => ⟨"6.4.5.5", 1⟩
  | .encodingPrefix => ⟨"6.4.5.5", 1⟩
  | .cCharSequence => ⟨"6.4.5.5", 1⟩
  | .cChar => ⟨"6.4.5.5", 1⟩
  | .escapeSequence => ⟨"6.4.5.5", 1⟩
  | .simpleEscapeSequence => ⟨"6.4.5.5", 1⟩
  | .octalEscapeSequence => ⟨"6.4.5.5", 1⟩
  | .hexadecimalEscapeSequence => ⟨"6.4.5.5", 1⟩
  | .predefinedConstant => ⟨"6.4.5.6", 1⟩
  | .stringLiteral => ⟨"6.4.6", 1⟩
  | .sCharSequence => ⟨"6.4.6", 1⟩
  | .sChar => ⟨"6.4.6", 1⟩
  | .punctuator => ⟨"6.4.7", 1⟩
  | .headerName => ⟨"6.4.8", 1⟩
  | .hCharSequence => ⟨"6.4.8", 1⟩
  | .hChar => ⟨"6.4.8", 1⟩
  | .qCharSequence => ⟨"6.4.8", 1⟩
  | .qChar => ⟨"6.4.8", 1⟩
  | .ppNumber => ⟨"6.4.9", 1⟩
  | .primaryExpression => ⟨"6.5.2", 1⟩
  | .genericSelection => ⟨"6.5.2.1", 1⟩
  | .genericAssocList => ⟨"6.5.2.1", 1⟩
  | .genericAssociation => ⟨"6.5.2.1", 1⟩
  | .postfixExpression => ⟨"6.5.3.1", 1⟩
  | .argumentExpressionList => ⟨"6.5.3.1", 1⟩
  | .compoundLiteral => ⟨"6.5.3.6", 1⟩
  | .storageClassSpecifiers => ⟨"6.5.3.6", 1⟩
  | .unaryExpression => ⟨"6.5.4.1", 1⟩
  | .unaryOperator => ⟨"6.5.4.1", 1⟩
  | .castExpression => ⟨"6.5.5", 1⟩
  | .multiplicativeExpression => ⟨"6.5.6", 1⟩
  | .additiveExpression => ⟨"6.5.7", 1⟩
  | .shiftExpression => ⟨"6.5.8", 1⟩
  | .relationalExpression => ⟨"6.5.9", 1⟩
  | .equalityExpression => ⟨"6.5.10", 1⟩
  | .andExpression => ⟨"6.5.11", 1⟩
  | .exclusiveOrExpression => ⟨"6.5.12", 1⟩
  | .inclusiveOrExpression => ⟨"6.5.13", 1⟩
  | .logicalAndExpression => ⟨"6.5.14", 1⟩
  | .logicalOrExpression => ⟨"6.5.15", 1⟩
  | .conditionalExpression => ⟨"6.5.16", 1⟩
  | .assignmentExpression => ⟨"6.5.17.1", 1⟩
  | .assignmentOperator => ⟨"6.5.17.1", 1⟩
  | .expression => ⟨"6.5.18", 1⟩
  | .constantExpression => ⟨"6.6", 1⟩
  | .«declaration» => ⟨"6.7.1", 1⟩
  | .declarationSpecifiers => ⟨"6.7.1", 1⟩
  | .declarationSpecifier => ⟨"6.7.1", 1⟩
  | .initDeclaratorList => ⟨"6.7.1", 1⟩
  | .initDeclarator => ⟨"6.7.1", 1⟩
  | .attributeDeclaration => ⟨"6.7.1", 1⟩
  | .storageClassSpecifier => ⟨"6.7.2", 1⟩
  | .typeSpecifier => ⟨"6.7.3.1", 1⟩
  | .structOrUnionSpecifier => ⟨"6.7.3.2", 1⟩
  | .structOrUnion => ⟨"6.7.3.2", 1⟩
  | .memberDeclarationList => ⟨"6.7.3.2", 1⟩
  | .memberDeclaration => ⟨"6.7.3.2", 1⟩
  | .specifierQualifierList => ⟨"6.7.3.2", 1⟩
  | .typeSpecifierQualifier => ⟨"6.7.3.2", 1⟩
  | .memberDeclaratorList => ⟨"6.7.3.2", 1⟩
  | .memberDeclarator => ⟨"6.7.3.2", 1⟩
  | .enumSpecifier => ⟨"6.7.3.3", 1⟩
  | .enumeratorList => ⟨"6.7.3.3", 1⟩
  | .enumerator => ⟨"6.7.3.3", 1⟩
  | .enumTypeSpecifier => ⟨"6.7.3.3", 1⟩
  | .atomicTypeSpecifier => ⟨"6.7.3.5", 1⟩
  | .typeofSpecifier => ⟨"6.7.3.6", 1⟩
  | .typeofSpecifierArgument => ⟨"6.7.3.6", 1⟩
  | .typeQualifier => ⟨"6.7.4.1", 1⟩
  | .functionSpecifier => ⟨"6.7.5", 1⟩
  | .alignmentSpecifier => ⟨"6.7.6", 1⟩
  | .declarator => ⟨"6.7.7.1", 1⟩
  | .directDeclarator => ⟨"6.7.7.1", 1⟩
  | .arrayDeclarator => ⟨"6.7.7.1", 1⟩
  | .functionDeclarator => ⟨"6.7.7.1", 1⟩
  | .pointer => ⟨"6.7.7.1", 1⟩
  | .typeQualifierList => ⟨"6.7.7.1", 1⟩
  | .parameterTypeList => ⟨"6.7.7.1", 1⟩
  | .parameterList => ⟨"6.7.7.1", 1⟩
  | .parameterDeclaration => ⟨"6.7.7.1", 1⟩
  | .typeName => ⟨"6.7.8", 1⟩
  | .abstractDeclarator => ⟨"6.7.8", 1⟩
  | .directAbstractDeclarator => ⟨"6.7.8", 1⟩
  | .arrayAbstractDeclarator => ⟨"6.7.8", 1⟩
  | .functionAbstractDeclarator => ⟨"6.7.8", 1⟩
  | .typedefName => ⟨"6.7.9", 1⟩
  | .bracedInitializer => ⟨"6.7.11", 1⟩
  | .initializer => ⟨"6.7.11", 1⟩
  | .initializerList => ⟨"6.7.11", 1⟩
  | .designation => ⟨"6.7.11", 1⟩
  | .designatorList => ⟨"6.7.11", 1⟩
  | .designator => ⟨"6.7.11", 1⟩
  | .staticAssertDeclaration => ⟨"6.7.12", 1⟩
  | .attributeSpecifierSequence => ⟨"6.7.13.2", 1⟩
  | .attributeSpecifier => ⟨"6.7.13.2", 1⟩
  | .attributeList => ⟨"6.7.13.2", 1⟩
  | .«attribute» => ⟨"6.7.13.2", 1⟩
  | .attributeToken => ⟨"6.7.13.2", 1⟩
  | .standardAttribute => ⟨"6.7.13.2", 1⟩
  | .attributePrefixedToken => ⟨"6.7.13.2", 1⟩
  | .attributePrefix => ⟨"6.7.13.2", 1⟩
  | .attributeArgumentClause => ⟨"6.7.13.2", 1⟩
  | .balancedTokenSequence => ⟨"6.7.13.2", 1⟩
  | .balancedToken => ⟨"6.7.13.2", 1⟩
  | .statement => ⟨"6.8.1", 1⟩
  | .unlabeledStatement => ⟨"6.8.1", 1⟩
  | .primaryBlock => ⟨"6.8.1", 1⟩
  | .secondaryBlock => ⟨"6.8.1", 1⟩
  | .label => ⟨"6.8.2", 1⟩
  | .labeledStatement => ⟨"6.8.2", 1⟩
  | .compoundStatement => ⟨"6.8.3", 1⟩
  | .blockItemList => ⟨"6.8.3", 1⟩
  | .blockItem => ⟨"6.8.3", 1⟩
  | .expressionStatement => ⟨"6.8.4", 1⟩
  | .selectionStatement => ⟨"6.8.5.1", 1⟩
  | .iterationStatement => ⟨"6.8.6.1", 1⟩
  | .jumpStatement => ⟨"6.8.7.1", 1⟩
  | .translationUnit => ⟨"6.9.1", 1⟩
  | .externalDeclaration => ⟨"6.9.1", 1⟩
  | .functionDefinition => ⟨"6.9.2", 1⟩
  | .functionBody => ⟨"6.9.2", 1⟩
  | .preprocessingFile => ⟨"6.10.1", 1⟩
  | .group => ⟨"6.10.1", 1⟩
  | .groupPart => ⟨"6.10.1", 1⟩
  | .ifSection => ⟨"6.10.1", 1⟩
  | .ifGroup => ⟨"6.10.1", 1⟩
  | .elifGroups => ⟨"6.10.1", 1⟩
  | .elifGroup => ⟨"6.10.1", 1⟩
  | .elseGroup => ⟨"6.10.1", 1⟩
  | .endifLine => ⟨"6.10.1", 1⟩
  | .controlLine => ⟨"6.10.1", 1⟩
  | .textLine => ⟨"6.10.1", 1⟩
  | .nonDirective => ⟨"6.10.1", 1⟩
  | .lparen => ⟨"6.10.1", 1⟩
  | .replacementList => ⟨"6.10.1", 1⟩
  | .ppTokens => ⟨"6.10.1", 1⟩
  | .newLine => ⟨"6.10.1", 1⟩
  | .identifierList => ⟨"6.10.1", 1⟩
  | .ppParameter => ⟨"6.10.1", 1⟩
  | .ppParameterName => ⟨"6.10.1", 1⟩
  | .ppStandardParameter => ⟨"6.10.1", 1⟩
  | .ppPrefixedParameter => ⟨"6.10.1", 1⟩
  | .ppParameterClause => ⟨"6.10.1", 1⟩
  | .ppBalancedTokenSequence => ⟨"6.10.1", 1⟩
  | .ppBalancedToken => ⟨"6.10.1", 1⟩
  | .embedParameterSequence => ⟨"6.10.1", 1⟩
  | .standardPragma => ⟨"6.10.8", 2⟩
  | .onOffSwitch => ⟨"6.10.8", 2⟩
  | .direction => ⟨"6.10.8", 2⟩
  | .decDirection => ⟨"6.10.8", 2⟩

/-- What it can be: its productions (C23 6.1p1). What the text says in words has a number: 1 `preprocessing-token`, 2 `preprocessing-token`,
3 `identifier-start`, 4 `identifier-start`, 5 `identifier-continue`, 6 `identifier-continue`, 7 `c-char`, 8 `s-char`, 9 `h-char`, 10 `q-char`,
11 `balanced-token`, 12 `lparen`, 13 `new-line`, 14 `pp-balanced-token`. -/
def ways : Rule → List (List (Sign Rule))
  | .token => [
      [.rule .keyword], [.rule .identifier], [.rule .«constant»], [.rule .stringLiteral], [.rule .punctuator]]
  | .preprocessingToken => [
      [.rule .headerName], [.rule .identifier], [.rule .ppNumber], [.rule .characterConstant], [.rule .stringLiteral], [.rule .punctuator], [.prose 1],
      [.prose 2]]
  | .keyword => [
      [.word "alignas"], [.word "do"], [.word "int"], [.word "struct"], [.word "while"], [.word "alignof"], [.word "double"], [.word "long"], [.word "switch"],
      [.word "_Atomic"], [.word "auto"], [.word "else"], [.word "nullptr"], [.word "thread_local"], [.word "_BitInt"], [.word "bool"], [.word "enum"],
      [.word "register"], [.word "true"], [.word "_Complex"], [.word "break"], [.word "extern"], [.word "restrict"], [.word "typedef"], [.word "_Decimal128"],
      [.word "case"], [.word "false"], [.word "return"], [.word "typeof"], [.word "_Decimal32"], [.word "char"], [.word "float"], [.word "short"],
      [.word "typeof_unqual"], [.word "_Decimal64"], [.word "const"], [.word "for"], [.word "signed"], [.word "union"], [.word "_Generic"], [.word "constexpr"],
      [.word "goto"], [.word "sizeof"], [.word "unsigned"], [.word "_Imaginary"], [.word "continue"], [.word "if"], [.word "static"], [.word "void"],
      [.word "_Noreturn"], [.word "default"], [.word "inline"], [.word "static_assert"], [.word "volatile"]]
  | .identifier => [
      [.rule .identifierStart], [.rule .identifier, .rule .identifierContinue]]
  | .identifierStart => [
      [.rule .nondigit], [.prose 3], [.prose 4]]
  | .identifierContinue => [
      [.rule .digit], [.rule .nondigit], [.prose 5], [.prose 6]]
  | .nondigit => [
      [.word "_"], [.word "a"], [.word "b"], [.word "c"], [.word "d"], [.word "e"], [.word "f"], [.word "g"], [.word "h"], [.word "i"], [.word "j"],
      [.word "k"], [.word "l"], [.word "m"], [.word "n"], [.word "o"], [.word "p"], [.word "q"], [.word "r"], [.word "s"], [.word "t"], [.word "u"],
      [.word "v"], [.word "w"], [.word "x"], [.word "y"], [.word "z"], [.word "A"], [.word "B"], [.word "C"], [.word "D"], [.word "E"], [.word "F"],
      [.word "G"], [.word "H"], [.word "I"], [.word "J"], [.word "K"], [.word "L"], [.word "M"], [.word "N"], [.word "O"], [.word "P"], [.word "Q"],
      [.word "R"], [.word "S"], [.word "T"], [.word "U"], [.word "V"], [.word "W"], [.word "X"], [.word "Y"], [.word "Z"]]
  | .digit => [
      [.word "0"], [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"], [.word "8"], [.word "9"]]
  | .universalCharacterName => [
      [.word "\\u", .rule .hexQuad], [.word "\\U", .rule .hexQuad, .rule .hexQuad]]
  | .hexQuad => [
      [.rule .hexadecimalDigit, .rule .hexadecimalDigit, .rule .hexadecimalDigit, .rule .hexadecimalDigit]]
  | .«constant» => [
      [.rule .integerConstant], [.rule .floatingConstant], [.rule .enumerationConstant], [.rule .characterConstant], [.rule .predefinedConstant]]
  | .integerConstant => [
      [.rule .decimalConstant, .optional (.rule .integerSuffix)], [.rule .octalConstant, .optional (.rule .integerSuffix)],
      [.rule .hexadecimalConstant, .optional (.rule .integerSuffix)], [.rule .binaryConstant, .optional (.rule .integerSuffix)]]
  | .decimalConstant => [
      [.rule .nonzeroDigit], [.rule .decimalConstant, .optional (.word "'"), .rule .digit]]
  | .octalConstant => [
      [.word "0"], [.rule .octalConstant, .optional (.word "'"), .rule .octalDigit]]
  | .hexadecimalConstant => [
      [.rule .hexadecimalPrefix, .rule .hexadecimalDigitSequence]]
  | .binaryConstant => [
      [.rule .binaryPrefix, .rule .binaryDigit], [.rule .binaryConstant, .optional (.word "'"), .rule .binaryDigit]]
  | .hexadecimalPrefix => [
      [.word "0x"], [.word "0X"]]
  | .binaryPrefix => [
      [.word "0b"], [.word "0B"]]
  | .nonzeroDigit => [
      [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"], [.word "8"], [.word "9"]]
  | .octalDigit => [
      [.word "0"], [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"]]
  | .hexadecimalDigitSequence => [
      [.rule .hexadecimalDigit], [.rule .hexadecimalDigitSequence, .optional (.word "'"), .rule .hexadecimalDigit]]
  | .hexadecimalDigit => [
      [.word "0"], [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"], [.word "8"], [.word "9"], [.word "a"],
      [.word "b"], [.word "c"], [.word "d"], [.word "e"], [.word "f"], [.word "A"], [.word "B"], [.word "C"], [.word "D"], [.word "E"], [.word "F"]]
  | .binaryDigit => [
      [.word "0"], [.word "1"]]
  | .integerSuffix => [
      [.rule .unsignedSuffix, .optional (.rule .longSuffix)], [.rule .unsignedSuffix, .rule .longLongSuffix],
      [.rule .unsignedSuffix, .rule .bitPreciseIntSuffix], [.rule .longSuffix, .optional (.rule .unsignedSuffix)],
      [.rule .longLongSuffix, .optional (.rule .unsignedSuffix)], [.rule .bitPreciseIntSuffix, .optional (.rule .unsignedSuffix)]]
  | .bitPreciseIntSuffix => [
      [.word "wb"], [.word "WB"]]
  | .unsignedSuffix => [
      [.word "u"], [.word "U"]]
  | .longSuffix => [
      [.word "l"], [.word "L"]]
  | .longLongSuffix => [
      [.word "ll"], [.word "LL"]]
  | .floatingConstant => [
      [.rule .decimalFloatingConstant], [.rule .hexadecimalFloatingConstant]]
  | .decimalFloatingConstant => [
      [.rule .fractionalConstant, .optional (.rule .exponentPart), .optional (.rule .floatingSuffix)],
      [.rule .digitSequence, .rule .exponentPart, .optional (.rule .floatingSuffix)]]
  | .hexadecimalFloatingConstant => [
      [.rule .hexadecimalPrefix, .rule .hexadecimalFractionalConstant, .rule .binaryExponentPart, .optional (.rule .floatingSuffix)],
      [.rule .hexadecimalPrefix, .rule .hexadecimalDigitSequence, .rule .binaryExponentPart, .optional (.rule .floatingSuffix)]]
  | .fractionalConstant => [
      [.optional (.rule .digitSequence), .word ".", .rule .digitSequence], [.rule .digitSequence, .word "."]]
  | .exponentPart => [
      [.word "e", .optional (.rule .sign), .rule .digitSequence], [.word "E", .optional (.rule .sign), .rule .digitSequence]]
  | .sign => [
      [.word "+"], [.word "-"]]
  | .digitSequence => [
      [.rule .digit], [.rule .digitSequence, .optional (.word "'"), .rule .digit]]
  | .hexadecimalFractionalConstant => [
      [.optional (.rule .hexadecimalDigitSequence), .word ".", .rule .hexadecimalDigitSequence], [.rule .hexadecimalDigitSequence, .word "."]]
  | .binaryExponentPart => [
      [.word "p", .optional (.rule .sign), .rule .digitSequence], [.word "P", .optional (.rule .sign), .rule .digitSequence]]
  | .floatingSuffix => [
      [.word "f"], [.word "l"], [.word "F"], [.word "L"], [.word "df"], [.word "dd"], [.word "dl"], [.word "DF"], [.word "DD"], [.word "DL"]]
  | .enumerationConstant => [
      [.rule .identifier]]
  | .characterConstant => [
      [.optional (.rule .encodingPrefix), .word "'", .rule .cCharSequence, .word "'"]]
  | .encodingPrefix => [
      [.word "u8"], [.word "u"], [.word "U"], [.word "L"]]
  | .cCharSequence => [
      [.rule .cChar], [.rule .cCharSequence, .rule .cChar]]
  | .cChar => [
      [.prose 7], [.rule .escapeSequence]]
  | .escapeSequence => [
      [.rule .simpleEscapeSequence], [.rule .octalEscapeSequence], [.rule .hexadecimalEscapeSequence], [.rule .universalCharacterName]]
  | .simpleEscapeSequence => [
      [.word "\\'"], [.word "\\\""], [.word "\\?"], [.word "\\\\"], [.word "\\a"], [.word "\\b"], [.word "\\f"], [.word "\\n"], [.word "\\r"], [.word "\\t"],
      [.word "\\v"]]
  | .octalEscapeSequence => [
      [.word "\\", .rule .octalDigit], [.word "\\", .rule .octalDigit, .rule .octalDigit], [.word "\\", .rule .octalDigit, .rule .octalDigit, .rule .octalDigit]]
  | .hexadecimalEscapeSequence => [
      [.word "\\x", .rule .hexadecimalDigit], [.rule .hexadecimalEscapeSequence, .rule .hexadecimalDigit]]
  | .predefinedConstant => [
      [.word "false"], [.word "true"], [.word "nullptr"]]
  | .stringLiteral => [
      [.optional (.rule .encodingPrefix), .word "\"", .optional (.rule .sCharSequence), .word "\""]]
  | .sCharSequence => [
      [.rule .sChar], [.rule .sCharSequence, .rule .sChar]]
  | .sChar => [
      [.prose 8], [.rule .escapeSequence]]
  | .punctuator => [
      [.word "["], [.word "]"], [.word "("], [.word ")"], [.word "{"], [.word "}"], [.word "."], [.word "->"], [.word "++"], [.word "--"], [.word "&"],
      [.word "*"], [.word "+"], [.word "-"], [.word "~"], [.word "!"], [.word "/"], [.word "%"], [.word "<<"], [.word ">>"], [.word "<"], [.word ">"],
      [.word "<="], [.word ">="], [.word "=="], [.word "!="], [.word "^"], [.word "|"], [.word "&&"], [.word "||"], [.word "?"], [.word ":"], [.word "::"],
      [.word ";"], [.word "..."], [.word "="], [.word "*="], [.word "/="], [.word "%="], [.word "+="], [.word "-="], [.word "<<="], [.word ">>="], [.word "&="],
      [.word "^="], [.word "|="], [.word ","], [.word "#"], [.word "##"], [.word "<:"], [.word ":>"], [.word "<%"], [.word "%>"], [.word "%:"], [.word "%:%:"]]
  | .headerName => [
      [.word "<", .rule .hCharSequence, .word ">"], [.word "\"", .rule .qCharSequence, .word "\""]]
  | .hCharSequence => [
      [.rule .hChar], [.rule .hCharSequence, .rule .hChar]]
  | .hChar => [
      [.prose 9]]
  | .qCharSequence => [
      [.rule .qChar], [.rule .qCharSequence, .rule .qChar]]
  | .qChar => [
      [.prose 10]]
  | .ppNumber => [
      [.rule .digit], [.word ".", .rule .digit], [.rule .ppNumber, .rule .identifierContinue], [.rule .ppNumber, .word "'", .rule .digit],
      [.rule .ppNumber, .word "'", .rule .nondigit], [.rule .ppNumber, .word "e", .rule .sign], [.rule .ppNumber, .word "E", .rule .sign],
      [.rule .ppNumber, .word "p", .rule .sign], [.rule .ppNumber, .word "P", .rule .sign], [.rule .ppNumber, .word "."]]
  | .primaryExpression => [
      [.rule .identifier], [.rule .«constant»], [.rule .stringLiteral], [.word "(", .rule .expression, .word ")"], [.rule .genericSelection]]
  | .genericSelection => [
      [.word "_Generic", .word "(", .rule .assignmentExpression, .word ",", .rule .genericAssocList, .word ")"]]
  | .genericAssocList => [
      [.rule .genericAssociation], [.rule .genericAssocList, .word ",", .rule .genericAssociation]]
  | .genericAssociation => [
      [.rule .typeName, .word ":", .rule .assignmentExpression], [.word "default", .word ":", .rule .assignmentExpression]]
  | .postfixExpression => [
      [.rule .primaryExpression], [.rule .postfixExpression, .word "[", .rule .expression, .word "]"],
      [.rule .postfixExpression, .word "(", .optional (.rule .argumentExpressionList), .word ")"], [.rule .postfixExpression, .word ".", .rule .identifier],
      [.rule .postfixExpression, .word "->", .rule .identifier], [.rule .postfixExpression, .word "++"], [.rule .postfixExpression, .word "--"],
      [.rule .compoundLiteral]]
  | .argumentExpressionList => [
      [.rule .assignmentExpression], [.rule .argumentExpressionList, .word ",", .rule .assignmentExpression]]
  | .compoundLiteral => [
      [.word "(", .optional (.rule .storageClassSpecifiers), .rule .typeName, .word ")", .rule .bracedInitializer]]
  | .storageClassSpecifiers => [
      [.rule .storageClassSpecifier], [.rule .storageClassSpecifiers, .rule .storageClassSpecifier]]
  | .unaryExpression => [
      [.rule .postfixExpression], [.word "++", .rule .unaryExpression], [.word "--", .rule .unaryExpression], [.rule .unaryOperator, .rule .castExpression],
      [.word "sizeof", .rule .unaryExpression], [.word "sizeof", .word "(", .rule .typeName, .word ")"],
      [.word "alignof", .word "(", .rule .typeName, .word ")"]]
  | .unaryOperator => [
      [.word "&"], [.word "*"], [.word "+"], [.word "-"], [.word "~"], [.word "!"]]
  | .castExpression => [
      [.rule .unaryExpression], [.word "(", .rule .typeName, .word ")", .rule .castExpression]]
  | .multiplicativeExpression => [
      [.rule .castExpression], [.rule .multiplicativeExpression, .word "*", .rule .castExpression],
      [.rule .multiplicativeExpression, .word "/", .rule .castExpression], [.rule .multiplicativeExpression, .word "%", .rule .castExpression]]
  | .additiveExpression => [
      [.rule .multiplicativeExpression], [.rule .additiveExpression, .word "+", .rule .multiplicativeExpression],
      [.rule .additiveExpression, .word "-", .rule .multiplicativeExpression]]
  | .shiftExpression => [
      [.rule .additiveExpression], [.rule .shiftExpression, .word "<<", .rule .additiveExpression],
      [.rule .shiftExpression, .word ">>", .rule .additiveExpression]]
  | .relationalExpression => [
      [.rule .shiftExpression], [.rule .relationalExpression, .word "<", .rule .shiftExpression],
      [.rule .relationalExpression, .word ">", .rule .shiftExpression], [.rule .relationalExpression, .word "<=", .rule .shiftExpression],
      [.rule .relationalExpression, .word ">=", .rule .shiftExpression]]
  | .equalityExpression => [
      [.rule .relationalExpression], [.rule .equalityExpression, .word "==", .rule .relationalExpression],
      [.rule .equalityExpression, .word "!=", .rule .relationalExpression]]
  | .andExpression => [
      [.rule .equalityExpression], [.rule .andExpression, .word "&", .rule .equalityExpression]]
  | .exclusiveOrExpression => [
      [.rule .andExpression], [.rule .exclusiveOrExpression, .word "^", .rule .andExpression]]
  | .inclusiveOrExpression => [
      [.rule .exclusiveOrExpression], [.rule .inclusiveOrExpression, .word "|", .rule .exclusiveOrExpression]]
  | .logicalAndExpression => [
      [.rule .inclusiveOrExpression], [.rule .logicalAndExpression, .word "&&", .rule .inclusiveOrExpression]]
  | .logicalOrExpression => [
      [.rule .logicalAndExpression], [.rule .logicalOrExpression, .word "||", .rule .logicalAndExpression]]
  | .conditionalExpression => [
      [.rule .logicalOrExpression], [.rule .logicalOrExpression, .word "?", .rule .expression, .word ":", .rule .conditionalExpression]]
  | .assignmentExpression => [
      [.rule .conditionalExpression], [.rule .unaryExpression, .rule .assignmentOperator, .rule .assignmentExpression]]
  | .assignmentOperator => [
      [.word "="], [.word "*="], [.word "/="], [.word "%="], [.word "+="], [.word "-="], [.word "<<="], [.word ">>="], [.word "&="], [.word "^="], [.word "|="]]
  | .expression => [
      [.rule .assignmentExpression], [.rule .expression, .word ",", .rule .assignmentExpression]]
  | .constantExpression => [
      [.rule .conditionalExpression]]
  | .«declaration» => [
      [.rule .declarationSpecifiers, .optional (.rule .initDeclaratorList), .word ";"],
      [.rule .attributeSpecifierSequence, .rule .declarationSpecifiers, .rule .initDeclaratorList, .word ";"], [.rule .staticAssertDeclaration],
      [.rule .attributeDeclaration]]
  | .declarationSpecifiers => [
      [.rule .declarationSpecifier, .optional (.rule .attributeSpecifierSequence)], [.rule .declarationSpecifier, .rule .declarationSpecifiers]]
  | .declarationSpecifier => [
      [.rule .storageClassSpecifier], [.rule .typeSpecifierQualifier], [.rule .functionSpecifier]]
  | .initDeclaratorList => [
      [.rule .initDeclarator], [.rule .initDeclaratorList, .word ",", .rule .initDeclarator]]
  | .initDeclarator => [
      [.rule .declarator], [.rule .declarator, .word "=", .rule .initializer]]
  | .attributeDeclaration => [
      [.rule .attributeSpecifierSequence, .word ";"]]
  | .storageClassSpecifier => [
      [.word "auto"], [.word "constexpr"], [.word "extern"], [.word "register"], [.word "static"], [.word "thread_local"], [.word "typedef"]]
  | .typeSpecifier => [
      [.word "void"], [.word "char"], [.word "short"], [.word "int"], [.word "long"], [.word "float"], [.word "double"], [.word "signed"], [.word "unsigned"],
      [.word "_BitInt", .word "(", .rule .constantExpression, .word ")"], [.word "bool"], [.word "_Complex"], [.word "_Decimal32"], [.word "_Decimal64"],
      [.word "_Decimal128"], [.rule .atomicTypeSpecifier], [.rule .structOrUnionSpecifier], [.rule .enumSpecifier], [.rule .typedefName],
      [.rule .typeofSpecifier]]
  | .structOrUnionSpecifier => [
      [.rule .structOrUnion, .optional (.rule .attributeSpecifierSequence), .optional (.rule .identifier), .word "{", .rule .memberDeclarationList, .word "}"],
      [.rule .structOrUnion, .optional (.rule .attributeSpecifierSequence), .rule .identifier]]
  | .structOrUnion => [
      [.word "struct"], [.word "union"]]
  | .memberDeclarationList => [
      [.rule .memberDeclaration], [.rule .memberDeclarationList, .rule .memberDeclaration]]
  | .memberDeclaration => [
      [.optional (.rule .attributeSpecifierSequence), .rule .specifierQualifierList, .optional (.rule .memberDeclaratorList), .word ";"],
      [.rule .staticAssertDeclaration]]
  | .specifierQualifierList => [
      [.rule .typeSpecifierQualifier, .optional (.rule .attributeSpecifierSequence)], [.rule .typeSpecifierQualifier, .rule .specifierQualifierList]]
  | .typeSpecifierQualifier => [
      [.rule .typeSpecifier], [.rule .typeQualifier], [.rule .alignmentSpecifier]]
  | .memberDeclaratorList => [
      [.rule .memberDeclarator], [.rule .memberDeclaratorList, .word ",", .rule .memberDeclarator]]
  | .memberDeclarator => [
      [.rule .declarator], [.optional (.rule .declarator), .word ":", .rule .constantExpression]]
  | .enumSpecifier => [
      [.word "enum", .optional (.rule .attributeSpecifierSequence), .optional (.rule .identifier), .optional (.rule .enumTypeSpecifier), .word "{", .rule .enumeratorList, .word "}"],
      [.word "enum", .optional (.rule .attributeSpecifierSequence), .optional (.rule .identifier), .optional (.rule .enumTypeSpecifier), .word "{", .rule .enumeratorList, .word ",", .word "}"],
      [.word "enum", .rule .identifier, .optional (.rule .enumTypeSpecifier)]]
  | .enumeratorList => [
      [.rule .enumerator], [.rule .enumeratorList, .word ",", .rule .enumerator]]
  | .enumerator => [
      [.rule .enumerationConstant, .optional (.rule .attributeSpecifierSequence)],
      [.rule .enumerationConstant, .optional (.rule .attributeSpecifierSequence), .word "=", .rule .constantExpression]]
  | .enumTypeSpecifier => [
      [.word ":", .rule .specifierQualifierList]]
  | .atomicTypeSpecifier => [
      [.word "_Atomic", .word "(", .rule .typeName, .word ")"]]
  | .typeofSpecifier => [
      [.word "typeof", .word "(", .rule .typeofSpecifierArgument, .word ")"], [.word "typeof_unqual", .word "(", .rule .typeofSpecifierArgument, .word ")"]]
  | .typeofSpecifierArgument => [
      [.rule .expression], [.rule .typeName]]
  | .typeQualifier => [
      [.word "const"], [.word "restrict"], [.word "volatile"], [.word "_Atomic"]]
  | .functionSpecifier => [
      [.word "inline"], [.word "_Noreturn"]]
  | .alignmentSpecifier => [
      [.word "alignas", .word "(", .rule .typeName, .word ")"], [.word "alignas", .word "(", .rule .constantExpression, .word ")"]]
  | .declarator => [
      [.optional (.rule .pointer), .rule .directDeclarator]]
  | .directDeclarator => [
      [.rule .identifier, .optional (.rule .attributeSpecifierSequence)], [.word "(", .rule .declarator, .word ")"],
      [.rule .arrayDeclarator, .optional (.rule .attributeSpecifierSequence)], [.rule .functionDeclarator, .optional (.rule .attributeSpecifierSequence)]]
  | .arrayDeclarator => [
      [.rule .directDeclarator, .word "[", .optional (.rule .typeQualifierList), .optional (.rule .assignmentExpression), .word "]"],
      [.rule .directDeclarator, .word "[", .word "static", .optional (.rule .typeQualifierList), .rule .assignmentExpression, .word "]"],
      [.rule .directDeclarator, .word "[", .rule .typeQualifierList, .word "static", .rule .assignmentExpression, .word "]"],
      [.rule .directDeclarator, .word "[", .optional (.rule .typeQualifierList), .word "*", .word "]"]]
  | .functionDeclarator => [
      [.rule .directDeclarator, .word "(", .optional (.rule .parameterTypeList), .word ")"]]
  | .pointer => [
      [.word "*", .optional (.rule .attributeSpecifierSequence), .optional (.rule .typeQualifierList)],
      [.word "*", .optional (.rule .attributeSpecifierSequence), .optional (.rule .typeQualifierList), .rule .pointer]]
  | .typeQualifierList => [
      [.rule .typeQualifier], [.rule .typeQualifierList, .rule .typeQualifier]]
  | .parameterTypeList => [
      [.rule .parameterList], [.rule .parameterList, .word ",", .word "..."], [.word "..."]]
  | .parameterList => [
      [.rule .parameterDeclaration], [.rule .parameterList, .word ",", .rule .parameterDeclaration]]
  | .parameterDeclaration => [
      [.optional (.rule .attributeSpecifierSequence), .rule .declarationSpecifiers, .rule .declarator],
      [.optional (.rule .attributeSpecifierSequence), .rule .declarationSpecifiers, .optional (.rule .abstractDeclarator)]]
  | .typeName => [
      [.rule .specifierQualifierList, .optional (.rule .abstractDeclarator)]]
  | .abstractDeclarator => [
      [.rule .pointer], [.optional (.rule .pointer), .rule .directAbstractDeclarator]]
  | .directAbstractDeclarator => [
      [.word "(", .rule .abstractDeclarator, .word ")"], [.rule .arrayAbstractDeclarator, .optional (.rule .attributeSpecifierSequence)],
      [.rule .functionAbstractDeclarator, .optional (.rule .attributeSpecifierSequence)]]
  | .arrayAbstractDeclarator => [
      [.optional (.rule .directAbstractDeclarator), .word "[", .optional (.rule .typeQualifierList), .optional (.rule .assignmentExpression), .word "]"],
      [.optional (.rule .directAbstractDeclarator), .word "[", .word "static", .optional (.rule .typeQualifierList), .rule .assignmentExpression, .word "]"],
      [.optional (.rule .directAbstractDeclarator), .word "[", .rule .typeQualifierList, .word "static", .rule .assignmentExpression, .word "]"],
      [.optional (.rule .directAbstractDeclarator), .word "[", .word "*", .word "]"]]
  | .functionAbstractDeclarator => [
      [.optional (.rule .directAbstractDeclarator), .word "(", .optional (.rule .parameterTypeList), .word ")"]]
  | .typedefName => [
      [.rule .identifier]]
  | .bracedInitializer => [
      [.word "{", .word "}"], [.word "{", .rule .initializerList, .word "}"], [.word "{", .rule .initializerList, .word ",", .word "}"]]
  | .initializer => [
      [.rule .assignmentExpression], [.rule .bracedInitializer]]
  | .initializerList => [
      [.optional (.rule .designation), .rule .initializer], [.rule .initializerList, .word ",", .optional (.rule .designation), .rule .initializer]]
  | .designation => [
      [.rule .designatorList, .word "="]]
  | .designatorList => [
      [.rule .designator], [.rule .designatorList, .rule .designator]]
  | .designator => [
      [.word "[", .rule .constantExpression, .word "]"], [.word ".", .rule .identifier]]
  | .staticAssertDeclaration => [
      [.word "static_assert", .word "(", .rule .constantExpression, .word ",", .rule .stringLiteral, .word ")", .word ";"],
      [.word "static_assert", .word "(", .rule .constantExpression, .word ")", .word ";"]]
  | .attributeSpecifierSequence => [
      [.optional (.rule .attributeSpecifierSequence), .rule .attributeSpecifier]]
  | .attributeSpecifier => [
      [.word "[", .word "[", .rule .attributeList, .word "]", .word "]"]]
  | .attributeList => [
      [.optional (.rule .«attribute»)], [.rule .attributeList, .word ",", .optional (.rule .«attribute»)]]
  | .«attribute» => [
      [.rule .attributeToken, .optional (.rule .attributeArgumentClause)]]
  | .attributeToken => [
      [.rule .standardAttribute], [.rule .attributePrefixedToken]]
  | .standardAttribute => [
      [.rule .identifier]]
  | .attributePrefixedToken => [
      [.rule .attributePrefix, .word "::", .rule .identifier]]
  | .attributePrefix => [
      [.rule .identifier]]
  | .attributeArgumentClause => [
      [.word "(", .optional (.rule .balancedTokenSequence), .word ")"]]
  | .balancedTokenSequence => [
      [.rule .balancedToken], [.rule .balancedTokenSequence, .rule .balancedToken]]
  | .balancedToken => [
      [.word "(", .optional (.rule .balancedTokenSequence), .word ")"], [.word "[", .optional (.rule .balancedTokenSequence), .word "]"],
      [.word "{", .optional (.rule .balancedTokenSequence), .word "}"], [.prose 11]]
  | .statement => [
      [.rule .labeledStatement], [.rule .unlabeledStatement]]
  | .unlabeledStatement => [
      [.rule .expressionStatement], [.optional (.rule .attributeSpecifierSequence), .rule .primaryBlock],
      [.optional (.rule .attributeSpecifierSequence), .rule .jumpStatement]]
  | .primaryBlock => [
      [.rule .compoundStatement], [.rule .selectionStatement], [.rule .iterationStatement]]
  | .secondaryBlock => [
      [.rule .statement]]
  | .label => [
      [.optional (.rule .attributeSpecifierSequence), .rule .identifier, .word ":"],
      [.optional (.rule .attributeSpecifierSequence), .word "case", .rule .constantExpression, .word ":"],
      [.optional (.rule .attributeSpecifierSequence), .word "default", .word ":"]]
  | .labeledStatement => [
      [.rule .label, .rule .statement]]
  | .compoundStatement => [
      [.word "{", .optional (.rule .blockItemList), .word "}"]]
  | .blockItemList => [
      [.rule .blockItem], [.rule .blockItemList, .rule .blockItem]]
  | .blockItem => [
      [.rule .«declaration»], [.rule .unlabeledStatement], [.rule .label]]
  | .expressionStatement => [
      [.optional (.rule .expression), .word ";"], [.rule .attributeSpecifierSequence, .rule .expression, .word ";"]]
  | .selectionStatement => [
      [.word "if", .word "(", .rule .expression, .word ")", .rule .secondaryBlock],
      [.word "if", .word "(", .rule .expression, .word ")", .rule .secondaryBlock, .word "else", .rule .secondaryBlock],
      [.word "switch", .word "(", .rule .expression, .word ")", .rule .secondaryBlock]]
  | .iterationStatement => [
      [.word "while", .word "(", .rule .expression, .word ")", .rule .secondaryBlock],
      [.word "do", .rule .secondaryBlock, .word "while", .word "(", .rule .expression, .word ")", .word ";"],
      [.word "for", .word "(", .optional (.rule .expression), .word ";", .optional (.rule .expression), .word ";", .optional (.rule .expression), .word ")", .rule .secondaryBlock],
      [.word "for", .word "(", .rule .«declaration», .optional (.rule .expression), .word ";", .optional (.rule .expression), .word ")", .rule .secondaryBlock]]
  | .jumpStatement => [
      [.word "goto", .rule .identifier, .word ";"], [.word "continue", .word ";"], [.word "break", .word ";"],
      [.word "return", .optional (.rule .expression), .word ";"]]
  | .translationUnit => [
      [.rule .externalDeclaration], [.rule .translationUnit, .rule .externalDeclaration]]
  | .externalDeclaration => [
      [.rule .functionDefinition], [.rule .«declaration»]]
  | .functionDefinition => [
      [.optional (.rule .attributeSpecifierSequence), .rule .declarationSpecifiers, .rule .declarator, .rule .functionBody]]
  | .functionBody => [
      [.rule .compoundStatement]]
  | .preprocessingFile => [
      [.optional (.rule .group)]]
  | .group => [
      [.rule .groupPart], [.rule .group, .rule .groupPart]]
  | .groupPart => [
      [.rule .ifSection], [.rule .controlLine], [.rule .textLine], [.word "#", .rule .nonDirective]]
  | .ifSection => [
      [.rule .ifGroup, .optional (.rule .elifGroups), .optional (.rule .elseGroup), .rule .endifLine]]
  | .ifGroup => [
      [.word "#", .word "if", .rule .constantExpression, .rule .newLine, .optional (.rule .group)],
      [.word "#", .word "ifdef", .rule .identifier, .rule .newLine, .optional (.rule .group)],
      [.word "#", .word "ifndef", .rule .identifier, .rule .newLine, .optional (.rule .group)]]
  | .elifGroups => [
      [.rule .elifGroup], [.rule .elifGroups, .rule .elifGroup]]
  | .elifGroup => [
      [.word "#", .word "elif", .rule .constantExpression, .rule .newLine, .optional (.rule .group)],
      [.word "#", .word "elifdef", .rule .identifier, .rule .newLine, .optional (.rule .group)],
      [.word "#", .word "elifndef", .rule .identifier, .rule .newLine, .optional (.rule .group)]]
  | .elseGroup => [
      [.word "#", .word "else", .rule .newLine, .optional (.rule .group)]]
  | .endifLine => [
      [.word "#", .word "endif", .rule .newLine]]
  | .controlLine => [
      [.word "#", .word "include", .rule .ppTokens, .rule .newLine], [.word "#", .word "embed", .rule .ppTokens, .rule .newLine],
      [.word "#", .word "define", .rule .identifier, .rule .replacementList, .rule .newLine],
      [.word "#", .word "define", .rule .identifier, .rule .lparen, .optional (.rule .identifierList), .word ")", .rule .replacementList, .rule .newLine],
      [.word "#", .word "define", .rule .identifier, .rule .lparen, .word "...", .word ")", .rule .replacementList, .rule .newLine],
      [.word "#", .word "define", .rule .identifier, .rule .lparen, .rule .identifierList, .word ",", .word "...", .word ")", .rule .replacementList, .rule .newLine],
      [.word "#", .word "undef", .rule .identifier, .rule .newLine], [.word "#", .word "line", .rule .ppTokens, .rule .newLine],
      [.word "#", .word "error", .optional (.rule .ppTokens), .rule .newLine], [.word "#", .word "warning", .optional (.rule .ppTokens), .rule .newLine],
      [.word "#", .word "pragma", .optional (.rule .ppTokens), .rule .newLine], [.word "#", .rule .newLine]]
  | .textLine => [
      [.optional (.rule .ppTokens), .rule .newLine]]
  | .nonDirective => [
      [.rule .ppTokens, .rule .newLine]]
  | .lparen => [
      [.prose 12]]
  | .replacementList => [
      [.optional (.rule .ppTokens)]]
  | .ppTokens => [
      [.rule .preprocessingToken], [.rule .ppTokens, .rule .preprocessingToken]]
  | .newLine => [
      [.prose 13]]
  | .identifierList => [
      [.rule .identifier], [.rule .identifierList, .word ",", .rule .identifier]]
  | .ppParameter => [
      [.rule .ppParameterName, .optional (.rule .ppParameterClause)]]
  | .ppParameterName => [
      [.rule .ppStandardParameter], [.rule .ppPrefixedParameter]]
  | .ppStandardParameter => [
      [.rule .identifier]]
  | .ppPrefixedParameter => [
      [.rule .identifier, .word "::", .rule .identifier]]
  | .ppParameterClause => [
      [.word "(", .optional (.rule .ppBalancedTokenSequence), .word ")"]]
  | .ppBalancedTokenSequence => [
      [.rule .ppBalancedToken], [.rule .ppBalancedTokenSequence, .rule .ppBalancedToken]]
  | .ppBalancedToken => [
      [.word "(", .optional (.rule .ppBalancedTokenSequence), .word ")"], [.word "[", .optional (.rule .ppBalancedTokenSequence), .word "]"],
      [.word "{", .optional (.rule .ppBalancedTokenSequence), .word "}"], [.prose 14]]
  | .embedParameterSequence => [
      [.rule .ppParameter], [.rule .embedParameterSequence, .rule .ppParameter]]
  | .standardPragma => [
      [.word "#", .word "pragma", .word "STDC", .word "FP_CONTRACT", .rule .onOffSwitch],
      [.word "#", .word "pragma", .word "STDC", .word "FENV_ACCESS", .rule .onOffSwitch],
      [.word "#", .word "pragma", .word "STDC", .word "FENV_DEC_ROUND", .rule .decDirection],
      [.word "#", .word "pragma", .word "STDC", .word "FENV_ROUND", .rule .direction],
      [.word "#", .word "pragma", .word "STDC", .word "CX_LIMITED_RANGE", .rule .onOffSwitch]]
  | .onOffSwitch => [
      [.word "ON"], [.word "OFF"], [.word "DEFAULT"]]
  | .direction => [
      [.word "FE_DOWNWARD"], [.word "FE_TONEAREST"], [.word "FE_TONEARESTFROMZERO"], [.word "FE_TOWARDZERO"], [.word "FE_UPWARD"], [.word "FE_DYNAMIC"]]
  | .decDirection => [
      [.word "FE_DEC_DOWNWARD"], [.word "FE_DEC_TONEAREST"], [.word "FE_DEC_TONEARESTFROMZERO"], [.word "FE_DEC_TOWARDZERO"], [.word "FE_DEC_UPWARD"],
      [.word "FE_DEC_DYNAMIC"]]

/-- All of them. -/
def all : List Rule := [
  .token, .preprocessingToken, .keyword, .identifier, .identifierStart, .identifierContinue, .nondigit, .digit, .universalCharacterName, .hexQuad, .«constant»,
  .integerConstant, .decimalConstant, .octalConstant, .hexadecimalConstant, .binaryConstant, .hexadecimalPrefix, .binaryPrefix, .nonzeroDigit, .octalDigit,
  .hexadecimalDigitSequence, .hexadecimalDigit, .binaryDigit, .integerSuffix, .bitPreciseIntSuffix, .unsignedSuffix, .longSuffix, .longLongSuffix,
  .floatingConstant, .decimalFloatingConstant, .hexadecimalFloatingConstant, .fractionalConstant, .exponentPart, .sign, .digitSequence,
  .hexadecimalFractionalConstant, .binaryExponentPart, .floatingSuffix, .enumerationConstant, .characterConstant, .encodingPrefix, .cCharSequence, .cChar,
  .escapeSequence, .simpleEscapeSequence, .octalEscapeSequence, .hexadecimalEscapeSequence, .predefinedConstant, .stringLiteral, .sCharSequence, .sChar,
  .punctuator, .headerName, .hCharSequence, .hChar, .qCharSequence, .qChar, .ppNumber, .primaryExpression, .genericSelection, .genericAssocList,
  .genericAssociation, .postfixExpression, .argumentExpressionList, .compoundLiteral, .storageClassSpecifiers, .unaryExpression, .unaryOperator,
  .castExpression, .multiplicativeExpression, .additiveExpression, .shiftExpression, .relationalExpression, .equalityExpression, .andExpression,
  .exclusiveOrExpression, .inclusiveOrExpression, .logicalAndExpression, .logicalOrExpression, .conditionalExpression, .assignmentExpression,
  .assignmentOperator, .expression, .constantExpression, .«declaration», .declarationSpecifiers, .declarationSpecifier, .initDeclaratorList, .initDeclarator,
  .attributeDeclaration, .storageClassSpecifier, .typeSpecifier, .structOrUnionSpecifier, .structOrUnion, .memberDeclarationList, .memberDeclaration,
  .specifierQualifierList, .typeSpecifierQualifier, .memberDeclaratorList, .memberDeclarator, .enumSpecifier, .enumeratorList, .enumerator, .enumTypeSpecifier,
  .atomicTypeSpecifier, .typeofSpecifier, .typeofSpecifierArgument, .typeQualifier, .functionSpecifier, .alignmentSpecifier, .declarator, .directDeclarator,
  .arrayDeclarator, .functionDeclarator, .pointer, .typeQualifierList, .parameterTypeList, .parameterList, .parameterDeclaration, .typeName,
  .abstractDeclarator, .directAbstractDeclarator, .arrayAbstractDeclarator, .functionAbstractDeclarator, .typedefName, .bracedInitializer, .initializer,
  .initializerList, .designation, .designatorList, .designator, .staticAssertDeclaration, .attributeSpecifierSequence, .attributeSpecifier, .attributeList,
  .«attribute», .attributeToken, .standardAttribute, .attributePrefixedToken, .attributePrefix, .attributeArgumentClause, .balancedTokenSequence,
  .balancedToken, .statement, .unlabeledStatement, .primaryBlock, .secondaryBlock, .label, .labeledStatement, .compoundStatement, .blockItemList, .blockItem,
  .expressionStatement, .selectionStatement, .iterationStatement, .jumpStatement, .translationUnit, .externalDeclaration, .functionDefinition, .functionBody,
  .preprocessingFile, .group, .groupPart, .ifSection, .ifGroup, .elifGroups, .elifGroup, .elseGroup, .endifLine, .controlLine, .textLine, .nonDirective,
  .lparen, .replacementList, .ppTokens, .newLine, .identifierList, .ppParameter, .ppParameterName, .ppStandardParameter, .ppPrefixedParameter,
  .ppParameterClause, .ppBalancedTokenSequence, .ppBalancedToken, .embedParameterSequence, .standardPragma, .onOffSwitch, .direction, .decDirection]

end Rule

end IsoC.Grammar
