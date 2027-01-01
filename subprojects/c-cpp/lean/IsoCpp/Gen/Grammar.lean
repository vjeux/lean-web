import IsoC.Text

/-!
# The grammar of C++23

Written by `cargo xtask gen` from the text. Do not edit.
-/

namespace IsoCpp.Grammar

open IsoC

/-- The syntactic categories, in the order of the text. -/
inductive Rule where
  | nChar
  | nCharSequence
  | namedUniversalCharacter
  | hexQuad
  | simpleHexadecimalDigitSequence
  | universalCharacterName
  | preprocessingToken
  | token
  | headerName
  | hCharSequence
  | hChar
  | qCharSequence
  | qChar
  | ppNumber
  | identifier
  | identifierStart
  | identifierContinue
  | nondigit
  | digit
  | keyword
  | preprocessingOpOrPunc
  | preprocessingOperator
  | operatorOrPunctuator
  | literal
  | integerLiteral
  | binaryLiteral
  | octalLiteral
  | decimalLiteral
  | hexadecimalLiteral
  | binaryDigit
  | octalDigit
  | nonzeroDigit
  | hexadecimalPrefix
  | hexadecimalDigitSequence
  | hexadecimalDigit
  | integerSuffix
  | unsignedSuffix
  | longSuffix
  | longLongSuffix
  | sizeSuffix
  | characterLiteral
  | encodingPrefix
  | cCharSequence
  | cChar
  | basicCChar
  | escapeSequence
  | simpleEscapeSequence
  | simpleEscapeSequenceChar
  | numericEscapeSequence
  | simpleOctalDigitSequence
  | octalEscapeSequence
  | hexadecimalEscapeSequence
  | conditionalEscapeSequence
  | conditionalEscapeSequenceChar
  | floatingPointLiteral
  | decimalFloatingPointLiteral
  | hexadecimalFloatingPointLiteral
  | fractionalConstant
  | hexadecimalFractionalConstant
  | exponentPart
  | binaryExponentPart
  | sign
  | digitSequence
  | floatingPointSuffix
  | stringLiteral
  | sCharSequence
  | sChar
  | basicSChar
  | rawString
  | rCharSequence
  | rChar
  | dCharSequence
  | dChar
  | booleanLiteral
  | pointerLiteral
  | userDefinedLiteral
  | userDefinedIntegerLiteral
  | userDefinedFloatingPointLiteral
  | userDefinedStringLiteral
  | userDefinedCharacterLiteral
  | udSuffix
  | translationUnit
  | primaryExpression
  | idExpression
  | unqualifiedId
  | qualifiedId
  | nestedNameSpecifier
  | lambdaExpression
  | lambdaIntroducer
  | lambdaDeclarator
  | lambdaSpecifier
  | lambdaSpecifierSeq
  | lambdaCapture
  | captureDefault
  | captureList
  | capture
  | simpleCapture
  | initCapture
  | foldExpression
  | foldOperator
  | requiresExpression
  | requirementParameterList
  | requirementBody
  | requirementSeq
  | requirement
  | simpleRequirement
  | typeRequirement
  | compoundRequirement
  | returnTypeRequirement
  | nestedRequirement
  | postfixExpression
  | expressionList
  | unaryExpression
  | unaryOperator
  | awaitExpression
  | noexceptExpression
  | newExpression
  | newPlacement
  | newTypeId
  | newDeclarator
  | noptrNewDeclarator
  | newInitializer
  | deleteExpression
  | castExpression
  | pmExpression
  | multiplicativeExpression
  | additiveExpression
  | shiftExpression
  | compareExpression
  | relationalExpression
  | equalityExpression
  | andExpression
  | exclusiveOrExpression
  | inclusiveOrExpression
  | logicalAndExpression
  | logicalOrExpression
  | conditionalExpression
  | yieldExpression
  | throwExpression
  | assignmentExpression
  | assignmentOperator
  | expression
  | constantExpression
  | statement
  | initStatement
  | condition
  | label
  | labeledStatement
  | expressionStatement
  | compoundStatement
  | statementSeq
  | labelSeq
  | selectionStatement
  | iterationStatement
  | forRangeDeclaration
  | forRangeInitializer
  | jumpStatement
  | coroutineReturnStatement
  | declarationStatement
  | declarationSeq
  | «declaration»
  | nameDeclaration
  | specialDeclaration
  | blockDeclaration
  | nodeclspecFunctionDeclaration
  | aliasDeclaration
  | simpleDeclaration
  | staticAssertDeclaration
  | emptyDeclaration
  | attributeDeclaration
  | declSpecifier
  | declSpecifierSeq
  | storageClassSpecifier
  | functionSpecifier
  | explicitSpecifier
  | typedefName
  | typeSpecifier
  | typeSpecifierSeq
  | definingTypeSpecifier
  | definingTypeSpecifierSeq
  | simpleTypeSpecifier
  | typeName
  | elaboratedTypeSpecifier
  | decltypeSpecifier
  | placeholderTypeSpecifier
  | initDeclaratorList
  | initDeclarator
  | declarator
  | ptrDeclarator
  | noptrDeclarator
  | parametersAndQualifiers
  | trailingReturnType
  | ptrOperator
  | cvQualifierSeq
  | cvQualifier
  | refQualifier
  | declaratorId
  | typeId
  | definingTypeId
  | abstractDeclarator
  | ptrAbstractDeclarator
  | noptrAbstractDeclarator
  | abstractPackDeclarator
  | noptrAbstractPackDeclarator
  | parameterDeclarationClause
  | parameterDeclarationList
  | parameterDeclaration
  | initializer
  | braceOrEqualInitializer
  | initializerClause
  | bracedInitList
  | initializerList
  | designatedInitializerList
  | designatedInitializerClause
  | designator
  | exprOrBracedInitList
  | functionDefinition
  | functionBody
  | enumName
  | enumSpecifier
  | enumHead
  | enumHeadName
  | opaqueEnumDeclaration
  | enumKey
  | enumBase
  | enumeratorList
  | enumeratorDefinition
  | enumerator
  | usingEnumDeclaration
  | usingEnumDeclarator
  | namespaceName
  | namespaceDefinition
  | namedNamespaceDefinition
  | unnamedNamespaceDefinition
  | nestedNamespaceDefinition
  | enclosingNamespaceSpecifier
  | namespaceBody
  | namespaceAlias
  | namespaceAliasDefinition
  | qualifiedNamespaceSpecifier
  | usingDirective
  | usingDeclaration
  | usingDeclaratorList
  | usingDeclarator
  | asmDeclaration
  | linkageSpecification
  | attributeSpecifierSeq
  | attributeSpecifier
  | alignmentSpecifier
  | attributeUsingPrefix
  | attributeList
  | «attribute»
  | attributeToken
  | attributeScopedToken
  | attributeNamespace
  | attributeArgumentClause
  | balancedTokenSeq
  | balancedToken
  | moduleDeclaration
  | moduleName
  | modulePartition
  | moduleNameQualifier
  | exportDeclaration
  | moduleImportDeclaration
  | globalModuleFragment
  | privateModuleFragment
  | className
  | classSpecifier
  | classHead
  | classHeadName
  | classVirtSpecifier
  | classKey
  | memberSpecification
  | memberDeclaration
  | memberDeclaratorList
  | memberDeclarator
  | virtSpecifierSeq
  | virtSpecifier
  | pureSpecifier
  | conversionFunctionId
  | conversionTypeId
  | conversionDeclarator
  | baseClause
  | baseSpecifierList
  | baseSpecifier
  | classOrDecltype
  | accessSpecifier
  | ctorInitializer
  | memInitializerList
  | memInitializer
  | memInitializerId
  | operatorFunctionId
  | operator
  | literalOperatorId
  | templateDeclaration
  | templateHead
  | templateParameterList
  | requiresClause
  | constraintLogicalOrExpression
  | constraintLogicalAndExpression
  | templateParameter
  | typeParameter
  | typeParameterKey
  | typeConstraint
  | simpleTemplateId
  | templateId
  | templateName
  | templateArgumentList
  | templateArgument
  | constraintExpression
  | deductionGuide
  | conceptDefinition
  | conceptName
  | typenameSpecifier
  | explicitInstantiation
  | explicitSpecialization
  | tryBlock
  | functionTryBlock
  | handlerSeq
  | handler
  | exceptionDeclaration
  | noexceptSpecifier
  | preprocessingFile
  | moduleFile
  | ppGlobalModuleFragment
  | ppPrivateModuleFragment
  | group
  | groupPart
  | controlLine
  | ifSection
  | ifGroup
  | elifGroups
  | elifGroup
  | elseGroup
  | endifLine
  | textLine
  | conditionallySupportedDirective
  | lparen
  | identifierList
  | replacementList
  | ppTokens
  | newLine
  | definedMacroExpression
  | hPreprocessingToken
  | hPpTokens
  | headerNameTokens
  | hasIncludeExpression
  | hasAttributeExpression
  | ppModule
  | ppImport
  | vaOptReplacement
  | stacktraceEntryFormatSpec
  | replacementField
  | argId
  | positiveInteger
  | nonnegativeInteger
  | formatSpecifier
  | formatSpec
  | stdFormatSpec
  | fillAndAlign
  | fill
  | align
  | formatStringStdSign
  | width
  | precision
  | type
  | rangeFormatSpec
  | rangeFillAndAlign
  | rangeFill
  | rangeType
  | rangeUnderlyingSpec
  | tupleFormatSpec
  | tupleFillAndAlign
  | tupleFill
  | tupleType
  | chronoFormatSpec
  | chronoSpecs
  | literalChar
  | conversionSpec
  | modifier
  | timeFormatType
  | intval
  | units
  | digits
  | floatval
  | fractional
  | exponent
  | e
  | value
  | localeMoneypunctGeneralValue
  | localeMoneypunctGeneralDigits
  | pathname
  | rootName
  | rootDirectory
  | relativePath
  | filename
  | directorySeparator
  | preferredSeparator
  | fallbackSeparator
  | classAtom
  | identityEscape
  | classAtomExClass
  | classAtomCollatingElement
  | classAtomEquivalence
  | reGrammarClassName
  | classNameCharacter
  | threadIdFormatSpec
  | importKeyword
  | moduleKeyword
  | exportKeyword
  | thousandsSep
  | decimalPoint
  | adigit
  | classAtomNoDash
  | sourceCharacter
deriving DecidableEq, Repr, Hashable, Inhabited

namespace Rule

/-- What the text calls it. -/
def name : Rule → String
  | .nChar => "n-char"
  | .nCharSequence => "n-char-sequence"
  | .namedUniversalCharacter => "named-universal-character"
  | .hexQuad => "hex-quad"
  | .simpleHexadecimalDigitSequence => "simple-hexadecimal-digit-sequence"
  | .universalCharacterName => "universal-character-name"
  | .preprocessingToken => "preprocessing-token"
  | .token => "token"
  | .headerName => "header-name"
  | .hCharSequence => "h-char-sequence"
  | .hChar => "h-char"
  | .qCharSequence => "q-char-sequence"
  | .qChar => "q-char"
  | .ppNumber => "pp-number"
  | .identifier => "identifier"
  | .identifierStart => "identifier-start"
  | .identifierContinue => "identifier-continue"
  | .nondigit => "nondigit"
  | .digit => "digit"
  | .keyword => "keyword"
  | .preprocessingOpOrPunc => "preprocessing-op-or-punc"
  | .preprocessingOperator => "preprocessing-operator"
  | .operatorOrPunctuator => "operator-or-punctuator"
  | .literal => "literal"
  | .integerLiteral => "integer-literal"
  | .binaryLiteral => "binary-literal"
  | .octalLiteral => "octal-literal"
  | .decimalLiteral => "decimal-literal"
  | .hexadecimalLiteral => "hexadecimal-literal"
  | .binaryDigit => "binary-digit"
  | .octalDigit => "octal-digit"
  | .nonzeroDigit => "nonzero-digit"
  | .hexadecimalPrefix => "hexadecimal-prefix"
  | .hexadecimalDigitSequence => "hexadecimal-digit-sequence"
  | .hexadecimalDigit => "hexadecimal-digit"
  | .integerSuffix => "integer-suffix"
  | .unsignedSuffix => "unsigned-suffix"
  | .longSuffix => "long-suffix"
  | .longLongSuffix => "long-long-suffix"
  | .sizeSuffix => "size-suffix"
  | .characterLiteral => "character-literal"
  | .encodingPrefix => "encoding-prefix"
  | .cCharSequence => "c-char-sequence"
  | .cChar => "c-char"
  | .basicCChar => "basic-c-char"
  | .escapeSequence => "escape-sequence"
  | .simpleEscapeSequence => "simple-escape-sequence"
  | .simpleEscapeSequenceChar => "simple-escape-sequence-char"
  | .numericEscapeSequence => "numeric-escape-sequence"
  | .simpleOctalDigitSequence => "simple-octal-digit-sequence"
  | .octalEscapeSequence => "octal-escape-sequence"
  | .hexadecimalEscapeSequence => "hexadecimal-escape-sequence"
  | .conditionalEscapeSequence => "conditional-escape-sequence"
  | .conditionalEscapeSequenceChar => "conditional-escape-sequence-char"
  | .floatingPointLiteral => "floating-point-literal"
  | .decimalFloatingPointLiteral => "decimal-floating-point-literal"
  | .hexadecimalFloatingPointLiteral => "hexadecimal-floating-point-literal"
  | .fractionalConstant => "fractional-constant"
  | .hexadecimalFractionalConstant => "hexadecimal-fractional-constant"
  | .exponentPart => "exponent-part"
  | .binaryExponentPart => "binary-exponent-part"
  | .sign => "sign"
  | .digitSequence => "digit-sequence"
  | .floatingPointSuffix => "floating-point-suffix"
  | .stringLiteral => "string-literal"
  | .sCharSequence => "s-char-sequence"
  | .sChar => "s-char"
  | .basicSChar => "basic-s-char"
  | .rawString => "raw-string"
  | .rCharSequence => "r-char-sequence"
  | .rChar => "r-char"
  | .dCharSequence => "d-char-sequence"
  | .dChar => "d-char"
  | .booleanLiteral => "boolean-literal"
  | .pointerLiteral => "pointer-literal"
  | .userDefinedLiteral => "user-defined-literal"
  | .userDefinedIntegerLiteral => "user-defined-integer-literal"
  | .userDefinedFloatingPointLiteral => "user-defined-floating-point-literal"
  | .userDefinedStringLiteral => "user-defined-string-literal"
  | .userDefinedCharacterLiteral => "user-defined-character-literal"
  | .udSuffix => "ud-suffix"
  | .translationUnit => "translation-unit"
  | .primaryExpression => "primary-expression"
  | .idExpression => "id-expression"
  | .unqualifiedId => "unqualified-id"
  | .qualifiedId => "qualified-id"
  | .nestedNameSpecifier => "nested-name-specifier"
  | .lambdaExpression => "lambda-expression"
  | .lambdaIntroducer => "lambda-introducer"
  | .lambdaDeclarator => "lambda-declarator"
  | .lambdaSpecifier => "lambda-specifier"
  | .lambdaSpecifierSeq => "lambda-specifier-seq"
  | .lambdaCapture => "lambda-capture"
  | .captureDefault => "capture-default"
  | .captureList => "capture-list"
  | .capture => "capture"
  | .simpleCapture => "simple-capture"
  | .initCapture => "init-capture"
  | .foldExpression => "fold-expression"
  | .foldOperator => "fold-operator"
  | .requiresExpression => "requires-expression"
  | .requirementParameterList => "requirement-parameter-list"
  | .requirementBody => "requirement-body"
  | .requirementSeq => "requirement-seq"
  | .requirement => "requirement"
  | .simpleRequirement => "simple-requirement"
  | .typeRequirement => "type-requirement"
  | .compoundRequirement => "compound-requirement"
  | .returnTypeRequirement => "return-type-requirement"
  | .nestedRequirement => "nested-requirement"
  | .postfixExpression => "postfix-expression"
  | .expressionList => "expression-list"
  | .unaryExpression => "unary-expression"
  | .unaryOperator => "unary-operator"
  | .awaitExpression => "await-expression"
  | .noexceptExpression => "noexcept-expression"
  | .newExpression => "new-expression"
  | .newPlacement => "new-placement"
  | .newTypeId => "new-type-id"
  | .newDeclarator => "new-declarator"
  | .noptrNewDeclarator => "noptr-new-declarator"
  | .newInitializer => "new-initializer"
  | .deleteExpression => "delete-expression"
  | .castExpression => "cast-expression"
  | .pmExpression => "pm-expression"
  | .multiplicativeExpression => "multiplicative-expression"
  | .additiveExpression => "additive-expression"
  | .shiftExpression => "shift-expression"
  | .compareExpression => "compare-expression"
  | .relationalExpression => "relational-expression"
  | .equalityExpression => "equality-expression"
  | .andExpression => "and-expression"
  | .exclusiveOrExpression => "exclusive-or-expression"
  | .inclusiveOrExpression => "inclusive-or-expression"
  | .logicalAndExpression => "logical-and-expression"
  | .logicalOrExpression => "logical-or-expression"
  | .conditionalExpression => "conditional-expression"
  | .yieldExpression => "yield-expression"
  | .throwExpression => "throw-expression"
  | .assignmentExpression => "assignment-expression"
  | .assignmentOperator => "assignment-operator"
  | .expression => "expression"
  | .constantExpression => "constant-expression"
  | .statement => "statement"
  | .initStatement => "init-statement"
  | .condition => "condition"
  | .label => "label"
  | .labeledStatement => "labeled-statement"
  | .expressionStatement => "expression-statement"
  | .compoundStatement => "compound-statement"
  | .statementSeq => "statement-seq"
  | .labelSeq => "label-seq"
  | .selectionStatement => "selection-statement"
  | .iterationStatement => "iteration-statement"
  | .forRangeDeclaration => "for-range-declaration"
  | .forRangeInitializer => "for-range-initializer"
  | .jumpStatement => "jump-statement"
  | .coroutineReturnStatement => "coroutine-return-statement"
  | .declarationStatement => "declaration-statement"
  | .declarationSeq => "declaration-seq"
  | .«declaration» => "declaration"
  | .nameDeclaration => "name-declaration"
  | .specialDeclaration => "special-declaration"
  | .blockDeclaration => "block-declaration"
  | .nodeclspecFunctionDeclaration => "nodeclspec-function-declaration"
  | .aliasDeclaration => "alias-declaration"
  | .simpleDeclaration => "simple-declaration"
  | .staticAssertDeclaration => "static_assert-declaration"
  | .emptyDeclaration => "empty-declaration"
  | .attributeDeclaration => "attribute-declaration"
  | .declSpecifier => "decl-specifier"
  | .declSpecifierSeq => "decl-specifier-seq"
  | .storageClassSpecifier => "storage-class-specifier"
  | .functionSpecifier => "function-specifier"
  | .explicitSpecifier => "explicit-specifier"
  | .typedefName => "typedef-name"
  | .typeSpecifier => "type-specifier"
  | .typeSpecifierSeq => "type-specifier-seq"
  | .definingTypeSpecifier => "defining-type-specifier"
  | .definingTypeSpecifierSeq => "defining-type-specifier-seq"
  | .simpleTypeSpecifier => "simple-type-specifier"
  | .typeName => "type-name"
  | .elaboratedTypeSpecifier => "elaborated-type-specifier"
  | .decltypeSpecifier => "decltype-specifier"
  | .placeholderTypeSpecifier => "placeholder-type-specifier"
  | .initDeclaratorList => "init-declarator-list"
  | .initDeclarator => "init-declarator"
  | .declarator => "declarator"
  | .ptrDeclarator => "ptr-declarator"
  | .noptrDeclarator => "noptr-declarator"
  | .parametersAndQualifiers => "parameters-and-qualifiers"
  | .trailingReturnType => "trailing-return-type"
  | .ptrOperator => "ptr-operator"
  | .cvQualifierSeq => "cv-qualifier-seq"
  | .cvQualifier => "cv-qualifier"
  | .refQualifier => "ref-qualifier"
  | .declaratorId => "declarator-id"
  | .typeId => "type-id"
  | .definingTypeId => "defining-type-id"
  | .abstractDeclarator => "abstract-declarator"
  | .ptrAbstractDeclarator => "ptr-abstract-declarator"
  | .noptrAbstractDeclarator => "noptr-abstract-declarator"
  | .abstractPackDeclarator => "abstract-pack-declarator"
  | .noptrAbstractPackDeclarator => "noptr-abstract-pack-declarator"
  | .parameterDeclarationClause => "parameter-declaration-clause"
  | .parameterDeclarationList => "parameter-declaration-list"
  | .parameterDeclaration => "parameter-declaration"
  | .initializer => "initializer"
  | .braceOrEqualInitializer => "brace-or-equal-initializer"
  | .initializerClause => "initializer-clause"
  | .bracedInitList => "braced-init-list"
  | .initializerList => "initializer-list"
  | .designatedInitializerList => "designated-initializer-list"
  | .designatedInitializerClause => "designated-initializer-clause"
  | .designator => "designator"
  | .exprOrBracedInitList => "expr-or-braced-init-list"
  | .functionDefinition => "function-definition"
  | .functionBody => "function-body"
  | .enumName => "enum-name"
  | .enumSpecifier => "enum-specifier"
  | .enumHead => "enum-head"
  | .enumHeadName => "enum-head-name"
  | .opaqueEnumDeclaration => "opaque-enum-declaration"
  | .enumKey => "enum-key"
  | .enumBase => "enum-base"
  | .enumeratorList => "enumerator-list"
  | .enumeratorDefinition => "enumerator-definition"
  | .enumerator => "enumerator"
  | .usingEnumDeclaration => "using-enum-declaration"
  | .usingEnumDeclarator => "using-enum-declarator"
  | .namespaceName => "namespace-name"
  | .namespaceDefinition => "namespace-definition"
  | .namedNamespaceDefinition => "named-namespace-definition"
  | .unnamedNamespaceDefinition => "unnamed-namespace-definition"
  | .nestedNamespaceDefinition => "nested-namespace-definition"
  | .enclosingNamespaceSpecifier => "enclosing-namespace-specifier"
  | .namespaceBody => "namespace-body"
  | .namespaceAlias => "namespace-alias"
  | .namespaceAliasDefinition => "namespace-alias-definition"
  | .qualifiedNamespaceSpecifier => "qualified-namespace-specifier"
  | .usingDirective => "using-directive"
  | .usingDeclaration => "using-declaration"
  | .usingDeclaratorList => "using-declarator-list"
  | .usingDeclarator => "using-declarator"
  | .asmDeclaration => "asm-declaration"
  | .linkageSpecification => "linkage-specification"
  | .attributeSpecifierSeq => "attribute-specifier-seq"
  | .attributeSpecifier => "attribute-specifier"
  | .alignmentSpecifier => "alignment-specifier"
  | .attributeUsingPrefix => "attribute-using-prefix"
  | .attributeList => "attribute-list"
  | .«attribute» => "attribute"
  | .attributeToken => "attribute-token"
  | .attributeScopedToken => "attribute-scoped-token"
  | .attributeNamespace => "attribute-namespace"
  | .attributeArgumentClause => "attribute-argument-clause"
  | .balancedTokenSeq => "balanced-token-seq"
  | .balancedToken => "balanced-token"
  | .moduleDeclaration => "module-declaration"
  | .moduleName => "module-name"
  | .modulePartition => "module-partition"
  | .moduleNameQualifier => "module-name-qualifier"
  | .exportDeclaration => "export-declaration"
  | .moduleImportDeclaration => "module-import-declaration"
  | .globalModuleFragment => "global-module-fragment"
  | .privateModuleFragment => "private-module-fragment"
  | .className => "class-name"
  | .classSpecifier => "class-specifier"
  | .classHead => "class-head"
  | .classHeadName => "class-head-name"
  | .classVirtSpecifier => "class-virt-specifier"
  | .classKey => "class-key"
  | .memberSpecification => "member-specification"
  | .memberDeclaration => "member-declaration"
  | .memberDeclaratorList => "member-declarator-list"
  | .memberDeclarator => "member-declarator"
  | .virtSpecifierSeq => "virt-specifier-seq"
  | .virtSpecifier => "virt-specifier"
  | .pureSpecifier => "pure-specifier"
  | .conversionFunctionId => "conversion-function-id"
  | .conversionTypeId => "conversion-type-id"
  | .conversionDeclarator => "conversion-declarator"
  | .baseClause => "base-clause"
  | .baseSpecifierList => "base-specifier-list"
  | .baseSpecifier => "base-specifier"
  | .classOrDecltype => "class-or-decltype"
  | .accessSpecifier => "access-specifier"
  | .ctorInitializer => "ctor-initializer"
  | .memInitializerList => "mem-initializer-list"
  | .memInitializer => "mem-initializer"
  | .memInitializerId => "mem-initializer-id"
  | .operatorFunctionId => "operator-function-id"
  | .operator => "operator"
  | .literalOperatorId => "literal-operator-id"
  | .templateDeclaration => "template-declaration"
  | .templateHead => "template-head"
  | .templateParameterList => "template-parameter-list"
  | .requiresClause => "requires-clause"
  | .constraintLogicalOrExpression => "constraint-logical-or-expression"
  | .constraintLogicalAndExpression => "constraint-logical-and-expression"
  | .templateParameter => "template-parameter"
  | .typeParameter => "type-parameter"
  | .typeParameterKey => "type-parameter-key"
  | .typeConstraint => "type-constraint"
  | .simpleTemplateId => "simple-template-id"
  | .templateId => "template-id"
  | .templateName => "template-name"
  | .templateArgumentList => "template-argument-list"
  | .templateArgument => "template-argument"
  | .constraintExpression => "constraint-expression"
  | .deductionGuide => "deduction-guide"
  | .conceptDefinition => "concept-definition"
  | .conceptName => "concept-name"
  | .typenameSpecifier => "typename-specifier"
  | .explicitInstantiation => "explicit-instantiation"
  | .explicitSpecialization => "explicit-specialization"
  | .tryBlock => "try-block"
  | .functionTryBlock => "function-try-block"
  | .handlerSeq => "handler-seq"
  | .handler => "handler"
  | .exceptionDeclaration => "exception-declaration"
  | .noexceptSpecifier => "noexcept-specifier"
  | .preprocessingFile => "preprocessing-file"
  | .moduleFile => "module-file"
  | .ppGlobalModuleFragment => "pp-global-module-fragment"
  | .ppPrivateModuleFragment => "pp-private-module-fragment"
  | .group => "group"
  | .groupPart => "group-part"
  | .controlLine => "control-line"
  | .ifSection => "if-section"
  | .ifGroup => "if-group"
  | .elifGroups => "elif-groups"
  | .elifGroup => "elif-group"
  | .elseGroup => "else-group"
  | .endifLine => "endif-line"
  | .textLine => "text-line"
  | .conditionallySupportedDirective => "conditionally-supported-directive"
  | .lparen => "lparen"
  | .identifierList => "identifier-list"
  | .replacementList => "replacement-list"
  | .ppTokens => "pp-tokens"
  | .newLine => "new-line"
  | .definedMacroExpression => "defined-macro-expression"
  | .hPreprocessingToken => "h-preprocessing-token"
  | .hPpTokens => "h-pp-tokens"
  | .headerNameTokens => "header-name-tokens"
  | .hasIncludeExpression => "has-include-expression"
  | .hasAttributeExpression => "has-attribute-expression"
  | .ppModule => "pp-module"
  | .ppImport => "pp-import"
  | .vaOptReplacement => "va-opt-replacement"
  | .stacktraceEntryFormatSpec => "stacktrace-entry-format-spec"
  | .replacementField => "replacement-field"
  | .argId => "arg-id"
  | .positiveInteger => "positive-integer"
  | .nonnegativeInteger => "nonnegative-integer"
  | .formatSpecifier => "format-specifier"
  | .formatSpec => "format-spec"
  | .stdFormatSpec => "std-format-spec"
  | .fillAndAlign => "fill-and-align"
  | .fill => "fill"
  | .align => "align"
  | .formatStringStdSign => "format string std sign"
  | .width => "width"
  | .precision => "precision"
  | .type => "type"
  | .rangeFormatSpec => "range-format-spec"
  | .rangeFillAndAlign => "range-fill-and-align"
  | .rangeFill => "range-fill"
  | .rangeType => "range-type"
  | .rangeUnderlyingSpec => "range-underlying-spec"
  | .tupleFormatSpec => "tuple-format-spec"
  | .tupleFillAndAlign => "tuple-fill-and-align"
  | .tupleFill => "tuple-fill"
  | .tupleType => "tuple-type"
  | .chronoFormatSpec => "chrono-format-spec"
  | .chronoSpecs => "chrono-specs"
  | .literalChar => "literal-char"
  | .conversionSpec => "conversion-spec"
  | .modifier => "modifier"
  | .timeFormatType => "time format type"
  | .intval => "intval"
  | .units => "units"
  | .digits => "digits"
  | .floatval => "floatval"
  | .fractional => "fractional"
  | .exponent => "exponent"
  | .e => "e"
  | .value => "value"
  | .localeMoneypunctGeneralValue => "locale moneypunct general value"
  | .localeMoneypunctGeneralDigits => "locale moneypunct general digits"
  | .pathname => "pathname"
  | .rootName => "root-name"
  | .rootDirectory => "root-directory"
  | .relativePath => "relative-path"
  | .filename => "filename"
  | .directorySeparator => "directory-separator"
  | .preferredSeparator => "preferred-separator"
  | .fallbackSeparator => "fallback-separator"
  | .classAtom => "ClassAtom"
  | .identityEscape => "IdentityEscape"
  | .classAtomExClass => "ClassAtomExClass"
  | .classAtomCollatingElement => "ClassAtomCollatingElement"
  | .classAtomEquivalence => "ClassAtomEquivalence"
  | .reGrammarClassName => "re grammar ClassName"
  | .classNameCharacter => "ClassNameCharacter"
  | .threadIdFormatSpec => "thread-id-format-spec"
  | .importKeyword => "import-keyword"
  | .moduleKeyword => "module-keyword"
  | .exportKeyword => "export-keyword"
  | .thousandsSep => "thousands-sep"
  | .decimalPoint => "decimal-point"
  | .adigit => "adigit"
  | .classAtomNoDash => "ClassAtomNoDash"
  | .sourceCharacter => "SourceCharacter"

/-- The paragraph that defines it. -/
def place : Rule → Place
  | .nChar => ⟨"lex.charset", 3⟩
  | .nCharSequence => ⟨"lex.charset", 3⟩
  | .namedUniversalCharacter => ⟨"lex.charset", 3⟩
  | .hexQuad => ⟨"lex.charset", 3⟩
  | .simpleHexadecimalDigitSequence => ⟨"lex.charset", 3⟩
  | .universalCharacterName => ⟨"lex.charset", 3⟩
  | .preprocessingToken => ⟨"lex.pptoken", 0⟩
  | .token => ⟨"lex.token", 0⟩
  | .headerName => ⟨"lex.header", 0⟩
  | .hCharSequence => ⟨"lex.header", 0⟩
  | .hChar => ⟨"lex.header", 0⟩
  | .qCharSequence => ⟨"lex.header", 0⟩
  | .qChar => ⟨"lex.header", 0⟩
  | .ppNumber => ⟨"lex.ppnumber", 0⟩
  | .identifier => ⟨"lex.name", 0⟩
  | .identifierStart => ⟨"lex.name", 0⟩
  | .identifierContinue => ⟨"lex.name", 0⟩
  | .nondigit => ⟨"lex.name", 0⟩
  | .digit => ⟨"lex.name", 0⟩
  | .keyword => ⟨"lex.key", 0⟩
  | .preprocessingOpOrPunc => ⟨"lex.operators", 1⟩
  | .preprocessingOperator => ⟨"lex.operators", 1⟩
  | .operatorOrPunctuator => ⟨"lex.operators", 1⟩
  | .literal => ⟨"lex.literal.kinds", 1⟩
  | .integerLiteral => ⟨"lex.icon", 0⟩
  | .binaryLiteral => ⟨"lex.icon", 0⟩
  | .octalLiteral => ⟨"lex.icon", 0⟩
  | .decimalLiteral => ⟨"lex.icon", 0⟩
  | .hexadecimalLiteral => ⟨"lex.icon", 0⟩
  | .binaryDigit => ⟨"lex.icon", 0⟩
  | .octalDigit => ⟨"lex.icon", 0⟩
  | .nonzeroDigit => ⟨"lex.icon", 0⟩
  | .hexadecimalPrefix => ⟨"lex.icon", 0⟩
  | .hexadecimalDigitSequence => ⟨"lex.icon", 0⟩
  | .hexadecimalDigit => ⟨"lex.icon", 0⟩
  | .integerSuffix => ⟨"lex.icon", 0⟩
  | .unsignedSuffix => ⟨"lex.icon", 0⟩
  | .longSuffix => ⟨"lex.icon", 0⟩
  | .longLongSuffix => ⟨"lex.icon", 0⟩
  | .sizeSuffix => ⟨"lex.icon", 0⟩
  | .characterLiteral => ⟨"lex.ccon", 0⟩
  | .encodingPrefix => ⟨"lex.ccon", 0⟩
  | .cCharSequence => ⟨"lex.ccon", 0⟩
  | .cChar => ⟨"lex.ccon", 0⟩
  | .basicCChar => ⟨"lex.ccon", 0⟩
  | .escapeSequence => ⟨"lex.ccon", 0⟩
  | .simpleEscapeSequence => ⟨"lex.ccon", 0⟩
  | .simpleEscapeSequenceChar => ⟨"lex.ccon", 0⟩
  | .numericEscapeSequence => ⟨"lex.ccon", 0⟩
  | .simpleOctalDigitSequence => ⟨"lex.ccon", 0⟩
  | .octalEscapeSequence => ⟨"lex.ccon", 0⟩
  | .hexadecimalEscapeSequence => ⟨"lex.ccon", 0⟩
  | .conditionalEscapeSequence => ⟨"lex.ccon", 0⟩
  | .conditionalEscapeSequenceChar => ⟨"lex.ccon", 0⟩
  | .floatingPointLiteral => ⟨"lex.fcon", 0⟩
  | .decimalFloatingPointLiteral => ⟨"lex.fcon", 0⟩
  | .hexadecimalFloatingPointLiteral => ⟨"lex.fcon", 0⟩
  | .fractionalConstant => ⟨"lex.fcon", 0⟩
  | .hexadecimalFractionalConstant => ⟨"lex.fcon", 0⟩
  | .exponentPart => ⟨"lex.fcon", 0⟩
  | .binaryExponentPart => ⟨"lex.fcon", 0⟩
  | .sign => ⟨"lex.fcon", 0⟩
  | .digitSequence => ⟨"lex.fcon", 0⟩
  | .floatingPointSuffix => ⟨"lex.fcon", 0⟩
  | .stringLiteral => ⟨"lex.string", 0⟩
  | .sCharSequence => ⟨"lex.string", 0⟩
  | .sChar => ⟨"lex.string", 0⟩
  | .basicSChar => ⟨"lex.string", 0⟩
  | .rawString => ⟨"lex.string", 0⟩
  | .rCharSequence => ⟨"lex.string", 0⟩
  | .rChar => ⟨"lex.string", 0⟩
  | .dCharSequence => ⟨"lex.string", 0⟩
  | .dChar => ⟨"lex.string", 0⟩
  | .booleanLiteral => ⟨"lex.bool", 0⟩
  | .pointerLiteral => ⟨"lex.nullptr", 0⟩
  | .userDefinedLiteral => ⟨"lex.ext", 0⟩
  | .userDefinedIntegerLiteral => ⟨"lex.ext", 0⟩
  | .userDefinedFloatingPointLiteral => ⟨"lex.ext", 0⟩
  | .userDefinedStringLiteral => ⟨"lex.ext", 0⟩
  | .userDefinedCharacterLiteral => ⟨"lex.ext", 0⟩
  | .udSuffix => ⟨"lex.ext", 0⟩
  | .translationUnit => ⟨"basic.link", 1⟩
  | .primaryExpression => ⟨"expr.prim.grammar", 0⟩
  | .idExpression => ⟨"expr.prim.id.general", 0⟩
  | .unqualifiedId => ⟨"expr.prim.id.unqual", 0⟩
  | .qualifiedId => ⟨"expr.prim.id.qual", 0⟩
  | .nestedNameSpecifier => ⟨"expr.prim.id.qual", 0⟩
  | .lambdaExpression => ⟨"expr.prim.lambda.general", 0⟩
  | .lambdaIntroducer => ⟨"expr.prim.lambda.general", 0⟩
  | .lambdaDeclarator => ⟨"expr.prim.lambda.general", 0⟩
  | .lambdaSpecifier => ⟨"expr.prim.lambda.general", 0⟩
  | .lambdaSpecifierSeq => ⟨"expr.prim.lambda.general", 0⟩
  | .lambdaCapture => ⟨"expr.prim.lambda.capture", 0⟩
  | .captureDefault => ⟨"expr.prim.lambda.capture", 0⟩
  | .captureList => ⟨"expr.prim.lambda.capture", 0⟩
  | .capture => ⟨"expr.prim.lambda.capture", 0⟩
  | .simpleCapture => ⟨"expr.prim.lambda.capture", 0⟩
  | .initCapture => ⟨"expr.prim.lambda.capture", 0⟩
  | .foldExpression => ⟨"expr.prim.fold", 1⟩
  | .foldOperator => ⟨"expr.prim.fold", 1⟩
  | .requiresExpression => ⟨"expr.prim.req.general", 1⟩
  | .requirementParameterList => ⟨"expr.prim.req.general", 1⟩
  | .requirementBody => ⟨"expr.prim.req.general", 1⟩
  | .requirementSeq => ⟨"expr.prim.req.general", 1⟩
  | .requirement => ⟨"expr.prim.req.general", 1⟩
  | .simpleRequirement => ⟨"expr.prim.req.simple", 0⟩
  | .typeRequirement => ⟨"expr.prim.req.type", 0⟩
  | .compoundRequirement => ⟨"expr.prim.req.compound", 0⟩
  | .returnTypeRequirement => ⟨"expr.prim.req.compound", 0⟩
  | .nestedRequirement => ⟨"expr.prim.req.nested", 0⟩
  | .postfixExpression => ⟨"expr.post.general", 1⟩
  | .expressionList => ⟨"expr.post.general", 1⟩
  | .unaryExpression => ⟨"expr.unary.general", 1⟩
  | .unaryOperator => ⟨"expr.unary.general", 1⟩
  | .awaitExpression => ⟨"expr.await", 1⟩
  | .noexceptExpression => ⟨"expr.unary.noexcept", 1⟩
  | .newExpression => ⟨"expr.new", 1⟩
  | .newPlacement => ⟨"expr.new", 1⟩
  | .newTypeId => ⟨"expr.new", 1⟩
  | .newDeclarator => ⟨"expr.new", 1⟩
  | .noptrNewDeclarator => ⟨"expr.new", 1⟩
  | .newInitializer => ⟨"expr.new", 1⟩
  | .deleteExpression => ⟨"expr.delete", 1⟩
  | .castExpression => ⟨"expr.cast", 2⟩
  | .pmExpression => ⟨"expr.mptr.oper", 1⟩
  | .multiplicativeExpression => ⟨"expr.mul", 1⟩
  | .additiveExpression => ⟨"expr.add", 1⟩
  | .shiftExpression => ⟨"expr.shift", 1⟩
  | .compareExpression => ⟨"expr.spaceship", 1⟩
  | .relationalExpression => ⟨"expr.rel", 1⟩
  | .equalityExpression => ⟨"expr.eq", 0⟩
  | .andExpression => ⟨"expr.bit.and", 0⟩
  | .exclusiveOrExpression => ⟨"expr.xor", 0⟩
  | .inclusiveOrExpression => ⟨"expr.or", 0⟩
  | .logicalAndExpression => ⟨"expr.log.and", 0⟩
  | .logicalOrExpression => ⟨"expr.log.or", 0⟩
  | .conditionalExpression => ⟨"expr.cond", 0⟩
  | .yieldExpression => ⟨"expr.yield", 0⟩
  | .throwExpression => ⟨"expr.throw", 0⟩
  | .assignmentExpression => ⟨"expr.ass", 1⟩
  | .assignmentOperator => ⟨"expr.ass", 1⟩
  | .expression => ⟨"expr.comma", 1⟩
  | .constantExpression => ⟨"expr.const", 1⟩
  | .statement => ⟨"stmt.pre", 1⟩
  | .initStatement => ⟨"stmt.pre", 1⟩
  | .condition => ⟨"stmt.pre", 1⟩
  | .label => ⟨"stmt.label", 1⟩
  | .labeledStatement => ⟨"stmt.label", 1⟩
  | .expressionStatement => ⟨"stmt.expr", 1⟩
  | .compoundStatement => ⟨"stmt.block", 1⟩
  | .statementSeq => ⟨"stmt.block", 1⟩
  | .labelSeq => ⟨"stmt.block", 1⟩
  | .selectionStatement => ⟨"stmt.select.general", 1⟩
  | .iterationStatement => ⟨"stmt.iter.general", 1⟩
  | .forRangeDeclaration => ⟨"stmt.iter.general", 1⟩
  | .forRangeInitializer => ⟨"stmt.iter.general", 1⟩
  | .jumpStatement => ⟨"stmt.jump.general", 1⟩
  | .coroutineReturnStatement => ⟨"stmt.return.coroutine", 0⟩
  | .declarationStatement => ⟨"stmt.dcl", 1⟩
  | .declarationSeq => ⟨"dcl.pre", 1⟩
  | .«declaration» => ⟨"dcl.pre", 1⟩
  | .nameDeclaration => ⟨"dcl.pre", 1⟩
  | .specialDeclaration => ⟨"dcl.pre", 1⟩
  | .blockDeclaration => ⟨"dcl.pre", 1⟩
  | .nodeclspecFunctionDeclaration => ⟨"dcl.pre", 1⟩
  | .aliasDeclaration => ⟨"dcl.pre", 1⟩
  | .simpleDeclaration => ⟨"dcl.pre", 1⟩
  | .staticAssertDeclaration => ⟨"dcl.pre", 1⟩
  | .emptyDeclaration => ⟨"dcl.pre", 1⟩
  | .attributeDeclaration => ⟨"dcl.pre", 1⟩
  | .declSpecifier => ⟨"dcl.spec.general", 1⟩
  | .declSpecifierSeq => ⟨"dcl.spec.general", 1⟩
  | .storageClassSpecifier => ⟨"dcl.stc", 1⟩
  | .functionSpecifier => ⟨"dcl.fct.spec", 1⟩
  | .explicitSpecifier => ⟨"dcl.fct.spec", 1⟩
  | .typedefName => ⟨"dcl.typedef", 1⟩
  | .typeSpecifier => ⟨"dcl.type.general", 1⟩
  | .typeSpecifierSeq => ⟨"dcl.type.general", 1⟩
  | .definingTypeSpecifier => ⟨"dcl.type.general", 1⟩
  | .definingTypeSpecifierSeq => ⟨"dcl.type.general", 1⟩
  | .simpleTypeSpecifier => ⟨"dcl.type.simple", 1⟩
  | .typeName => ⟨"dcl.type.simple", 1⟩
  | .elaboratedTypeSpecifier => ⟨"dcl.type.elab", 0⟩
  | .decltypeSpecifier => ⟨"dcl.type.decltype", 0⟩
  | .placeholderTypeSpecifier => ⟨"dcl.spec.auto.general", 0⟩
  | .initDeclaratorList => ⟨"dcl.decl.general", 1⟩
  | .initDeclarator => ⟨"dcl.decl.general", 1⟩
  | .declarator => ⟨"dcl.decl.general", 5⟩
  | .ptrDeclarator => ⟨"dcl.decl.general", 5⟩
  | .noptrDeclarator => ⟨"dcl.decl.general", 5⟩
  | .parametersAndQualifiers => ⟨"dcl.decl.general", 5⟩
  | .trailingReturnType => ⟨"dcl.decl.general", 5⟩
  | .ptrOperator => ⟨"dcl.decl.general", 5⟩
  | .cvQualifierSeq => ⟨"dcl.decl.general", 5⟩
  | .cvQualifier => ⟨"dcl.decl.general", 5⟩
  | .refQualifier => ⟨"dcl.decl.general", 5⟩
  | .declaratorId => ⟨"dcl.decl.general", 5⟩
  | .typeId => ⟨"dcl.name", 1⟩
  | .definingTypeId => ⟨"dcl.name", 1⟩
  | .abstractDeclarator => ⟨"dcl.name", 1⟩
  | .ptrAbstractDeclarator => ⟨"dcl.name", 1⟩
  | .noptrAbstractDeclarator => ⟨"dcl.name", 1⟩
  | .abstractPackDeclarator => ⟨"dcl.name", 1⟩
  | .noptrAbstractPackDeclarator => ⟨"dcl.name", 1⟩
  | .parameterDeclarationClause => ⟨"dcl.fct", 3⟩
  | .parameterDeclarationList => ⟨"dcl.fct", 3⟩
  | .parameterDeclaration => ⟨"dcl.fct", 3⟩
  | .initializer => ⟨"dcl.init.general", 1⟩
  | .braceOrEqualInitializer => ⟨"dcl.init.general", 1⟩
  | .initializerClause => ⟨"dcl.init.general", 1⟩
  | .bracedInitList => ⟨"dcl.init.general", 1⟩
  | .initializerList => ⟨"dcl.init.general", 1⟩
  | .designatedInitializerList => ⟨"dcl.init.general", 1⟩
  | .designatedInitializerClause => ⟨"dcl.init.general", 1⟩
  | .designator => ⟨"dcl.init.general", 1⟩
  | .exprOrBracedInitList => ⟨"dcl.init.general", 1⟩
  | .functionDefinition => ⟨"dcl.fct.def.general", 1⟩
  | .functionBody => ⟨"dcl.fct.def.general", 1⟩
  | .enumName => ⟨"dcl.enum", 1⟩
  | .enumSpecifier => ⟨"dcl.enum", 1⟩
  | .enumHead => ⟨"dcl.enum", 1⟩
  | .enumHeadName => ⟨"dcl.enum", 1⟩
  | .opaqueEnumDeclaration => ⟨"dcl.enum", 1⟩
  | .enumKey => ⟨"dcl.enum", 1⟩
  | .enumBase => ⟨"dcl.enum", 1⟩
  | .enumeratorList => ⟨"dcl.enum", 1⟩
  | .enumeratorDefinition => ⟨"dcl.enum", 1⟩
  | .enumerator => ⟨"dcl.enum", 1⟩
  | .usingEnumDeclaration => ⟨"enum.udecl", 0⟩
  | .usingEnumDeclarator => ⟨"enum.udecl", 0⟩
  | .namespaceName => ⟨"namespace.def.general", 0⟩
  | .namespaceDefinition => ⟨"namespace.def.general", 0⟩
  | .namedNamespaceDefinition => ⟨"namespace.def.general", 0⟩
  | .unnamedNamespaceDefinition => ⟨"namespace.def.general", 0⟩
  | .nestedNamespaceDefinition => ⟨"namespace.def.general", 0⟩
  | .enclosingNamespaceSpecifier => ⟨"namespace.def.general", 0⟩
  | .namespaceBody => ⟨"namespace.def.general", 0⟩
  | .namespaceAlias => ⟨"namespace.alias", 1⟩
  | .namespaceAliasDefinition => ⟨"namespace.alias", 1⟩
  | .qualifiedNamespaceSpecifier => ⟨"namespace.alias", 1⟩
  | .usingDirective => ⟨"namespace.udir", 0⟩
  | .usingDeclaration => ⟨"namespace.udecl", 0⟩
  | .usingDeclaratorList => ⟨"namespace.udecl", 0⟩
  | .usingDeclarator => ⟨"namespace.udecl", 0⟩
  | .asmDeclaration => ⟨"dcl.asm", 1⟩
  | .linkageSpecification => ⟨"dcl.link", 2⟩
  | .attributeSpecifierSeq => ⟨"dcl.attr.grammar", 1⟩
  | .attributeSpecifier => ⟨"dcl.attr.grammar", 1⟩
  | .alignmentSpecifier => ⟨"dcl.attr.grammar", 1⟩
  | .attributeUsingPrefix => ⟨"dcl.attr.grammar", 1⟩
  | .attributeList => ⟨"dcl.attr.grammar", 1⟩
  | .«attribute» => ⟨"dcl.attr.grammar", 1⟩
  | .attributeToken => ⟨"dcl.attr.grammar", 1⟩
  | .attributeScopedToken => ⟨"dcl.attr.grammar", 1⟩
  | .attributeNamespace => ⟨"dcl.attr.grammar", 1⟩
  | .attributeArgumentClause => ⟨"dcl.attr.grammar", 1⟩
  | .balancedTokenSeq => ⟨"dcl.attr.grammar", 1⟩
  | .balancedToken => ⟨"dcl.attr.grammar", 1⟩
  | .moduleDeclaration => ⟨"module.unit", 0⟩
  | .moduleName => ⟨"module.unit", 0⟩
  | .modulePartition => ⟨"module.unit", 0⟩
  | .moduleNameQualifier => ⟨"module.unit", 0⟩
  | .exportDeclaration => ⟨"module.interface", 0⟩
  | .moduleImportDeclaration => ⟨"module.import", 0⟩
  | .globalModuleFragment => ⟨"module.global.frag", 0⟩
  | .privateModuleFragment => ⟨"module.private.frag", 0⟩
  | .className => ⟨"class.pre", 1⟩
  | .classSpecifier => ⟨"class.pre", 1⟩
  | .classHead => ⟨"class.pre", 1⟩
  | .classHeadName => ⟨"class.pre", 1⟩
  | .classVirtSpecifier => ⟨"class.pre", 1⟩
  | .classKey => ⟨"class.pre", 1⟩
  | .memberSpecification => ⟨"class.mem.general", 0⟩
  | .memberDeclaration => ⟨"class.mem.general", 0⟩
  | .memberDeclaratorList => ⟨"class.mem.general", 0⟩
  | .memberDeclarator => ⟨"class.mem.general", 0⟩
  | .virtSpecifierSeq => ⟨"class.mem.general", 0⟩
  | .virtSpecifier => ⟨"class.mem.general", 0⟩
  | .pureSpecifier => ⟨"class.mem.general", 0⟩
  | .conversionFunctionId => ⟨"class.conv.fct", 0⟩
  | .conversionTypeId => ⟨"class.conv.fct", 0⟩
  | .conversionDeclarator => ⟨"class.conv.fct", 0⟩
  | .baseClause => ⟨"class.derived.general", 1⟩
  | .baseSpecifierList => ⟨"class.derived.general", 1⟩
  | .baseSpecifier => ⟨"class.derived.general", 1⟩
  | .classOrDecltype => ⟨"class.derived.general", 1⟩
  | .accessSpecifier => ⟨"class.derived.general", 1⟩
  | .ctorInitializer => ⟨"class.base.init", 1⟩
  | .memInitializerList => ⟨"class.base.init", 1⟩
  | .memInitializer => ⟨"class.base.init", 1⟩
  | .memInitializerId => ⟨"class.base.init", 1⟩
  | .operatorFunctionId => ⟨"over.oper.general", 1⟩
  | .operator => ⟨"over.oper.general", 1⟩
  | .literalOperatorId => ⟨"over.literal", 0⟩
  | .templateDeclaration => ⟨"temp.pre", 1⟩
  | .templateHead => ⟨"temp.pre", 1⟩
  | .templateParameterList => ⟨"temp.pre", 1⟩
  | .requiresClause => ⟨"temp.pre", 1⟩
  | .constraintLogicalOrExpression => ⟨"temp.pre", 1⟩
  | .constraintLogicalAndExpression => ⟨"temp.pre", 1⟩
  | .templateParameter => ⟨"temp.param", 1⟩
  | .typeParameter => ⟨"temp.param", 1⟩
  | .typeParameterKey => ⟨"temp.param", 1⟩
  | .typeConstraint => ⟨"temp.param", 1⟩
  | .simpleTemplateId => ⟨"temp.names", 1⟩
  | .templateId => ⟨"temp.names", 1⟩
  | .templateName => ⟨"temp.names", 1⟩
  | .templateArgumentList => ⟨"temp.names", 1⟩
  | .templateArgument => ⟨"temp.names", 1⟩
  | .constraintExpression => ⟨"temp.constr.decl", 1⟩
  | .deductionGuide => ⟨"temp.deduct.guide", 1⟩
  | .conceptDefinition => ⟨"temp.concept", 1⟩
  | .conceptName => ⟨"temp.concept", 1⟩
  | .typenameSpecifier => ⟨"temp.res.general", 2⟩
  | .explicitInstantiation => ⟨"temp.explicit", 2⟩
  | .explicitSpecialization => ⟨"temp.expl.spec", 1⟩
  | .tryBlock => ⟨"except.pre", 1⟩
  | .functionTryBlock => ⟨"except.pre", 1⟩
  | .handlerSeq => ⟨"except.pre", 1⟩
  | .handler => ⟨"except.pre", 1⟩
  | .exceptionDeclaration => ⟨"except.pre", 1⟩
  | .noexceptSpecifier => ⟨"except.spec", 1⟩
  | .preprocessingFile => ⟨"cpp.pre", 0⟩
  | .moduleFile => ⟨"cpp.pre", 0⟩
  | .ppGlobalModuleFragment => ⟨"cpp.pre", 0⟩
  | .ppPrivateModuleFragment => ⟨"cpp.pre", 0⟩
  | .group => ⟨"cpp.pre", 0⟩
  | .groupPart => ⟨"cpp.pre", 0⟩
  | .controlLine => ⟨"cpp.pre", 0⟩
  | .ifSection => ⟨"cpp.pre", 0⟩
  | .ifGroup => ⟨"cpp.pre", 0⟩
  | .elifGroups => ⟨"cpp.pre", 0⟩
  | .elifGroup => ⟨"cpp.pre", 0⟩
  | .elseGroup => ⟨"cpp.pre", 0⟩
  | .endifLine => ⟨"cpp.pre", 0⟩
  | .textLine => ⟨"cpp.pre", 0⟩
  | .conditionallySupportedDirective => ⟨"cpp.pre", 0⟩
  | .lparen => ⟨"cpp.pre", 0⟩
  | .identifierList => ⟨"cpp.pre", 0⟩
  | .replacementList => ⟨"cpp.pre", 0⟩
  | .ppTokens => ⟨"cpp.pre", 0⟩
  | .newLine => ⟨"cpp.pre", 0⟩
  | .definedMacroExpression => ⟨"cpp.cond", 0⟩
  | .hPreprocessingToken => ⟨"cpp.cond", 0⟩
  | .hPpTokens => ⟨"cpp.cond", 0⟩
  | .headerNameTokens => ⟨"cpp.cond", 0⟩
  | .hasIncludeExpression => ⟨"cpp.cond", 0⟩
  | .hasAttributeExpression => ⟨"cpp.cond", 0⟩
  | .ppModule => ⟨"cpp.module", 0⟩
  | .ppImport => ⟨"cpp.import", 0⟩
  | .vaOptReplacement => ⟨"cpp.subst", 0⟩
  | .stacktraceEntryFormatSpec => ⟨"stacktrace.format", 1⟩
  | .replacementField => ⟨"format.string.general", 1⟩
  | .argId => ⟨"format.string.general", 1⟩
  | .positiveInteger => ⟨"format.string.general", 1⟩
  | .nonnegativeInteger => ⟨"format.string.general", 1⟩
  | .formatSpecifier => ⟨"format.string.general", 1⟩
  | .formatSpec => ⟨"format.string.general", 1⟩
  | .stdFormatSpec => ⟨"format.string.std", 1⟩
  | .fillAndAlign => ⟨"format.string.std", 1⟩
  | .fill => ⟨"format.string.std", 1⟩
  | .align => ⟨"format.string.std", 1⟩
  | .formatStringStdSign => ⟨"format.string.std", 1⟩
  | .width => ⟨"format.string.std", 1⟩
  | .precision => ⟨"format.string.std", 1⟩
  | .type => ⟨"format.string.std", 1⟩
  | .rangeFormatSpec => ⟨"format.range.formatter", 2⟩
  | .rangeFillAndAlign => ⟨"format.range.formatter", 2⟩
  | .rangeFill => ⟨"format.range.formatter", 2⟩
  | .rangeType => ⟨"format.range.formatter", 2⟩
  | .rangeUnderlyingSpec => ⟨"format.range.formatter", 2⟩
  | .tupleFormatSpec => ⟨"format.tuple", 2⟩
  | .tupleFillAndAlign => ⟨"format.tuple", 2⟩
  | .tupleFill => ⟨"format.tuple", 2⟩
  | .tupleType => ⟨"format.tuple", 2⟩
  | .chronoFormatSpec => ⟨"time.format", 1⟩
  | .chronoSpecs => ⟨"time.format", 1⟩
  | .literalChar => ⟨"time.format", 1⟩
  | .conversionSpec => ⟨"time.format", 1⟩
  | .modifier => ⟨"time.format", 1⟩
  | .timeFormatType => ⟨"time.format", 1⟩
  | .intval => ⟨"locale.numpunct.general", 2⟩
  | .units => ⟨"locale.numpunct.general", 2⟩
  | .digits => ⟨"locale.numpunct.general", 2⟩
  | .floatval => ⟨"locale.numpunct.general", 2⟩
  | .fractional => ⟨"locale.numpunct.general", 2⟩
  | .exponent => ⟨"locale.numpunct.general", 2⟩
  | .e => ⟨"locale.numpunct.general", 2⟩
  | .value => ⟨"locale.moneypunct.general", 3⟩
  | .localeMoneypunctGeneralValue => ⟨"locale.moneypunct.general", 3⟩
  | .localeMoneypunctGeneralDigits => ⟨"locale.moneypunct.general", 3⟩
  | .pathname => ⟨"fs.path.generic", 0⟩
  | .rootName => ⟨"fs.path.generic", 0⟩
  | .rootDirectory => ⟨"fs.path.generic", 0⟩
  | .relativePath => ⟨"fs.path.generic", 0⟩
  | .filename => ⟨"fs.path.generic", 0⟩
  | .directorySeparator => ⟨"fs.path.generic", 0⟩
  | .preferredSeparator => ⟨"fs.path.generic", 0⟩
  | .fallbackSeparator => ⟨"fs.path.generic", 0⟩
  | .classAtom => ⟨"re.grammar", 3⟩
  | .identityEscape => ⟨"re.grammar", 3⟩
  | .classAtomExClass => ⟨"re.grammar", 4⟩
  | .classAtomCollatingElement => ⟨"re.grammar", 4⟩
  | .classAtomEquivalence => ⟨"re.grammar", 4⟩
  | .reGrammarClassName => ⟨"re.grammar", 4⟩
  | .classNameCharacter => ⟨"re.grammar", 4⟩
  | .threadIdFormatSpec => ⟨"thread.thread.id", 11⟩
  | .importKeyword => ⟨"lex.pptoken", 0⟩
  | .moduleKeyword => ⟨"lex.pptoken", 0⟩
  | .exportKeyword => ⟨"lex.pptoken", 0⟩
  | .thousandsSep => ⟨"locale.numpunct.general", 2⟩
  | .decimalPoint => ⟨"locale.numpunct.general", 2⟩
  | .adigit => ⟨"locale.moneypunct.general", 3⟩
  | .classAtomNoDash => ⟨"re.grammar", 3⟩
  | .sourceCharacter => ⟨"re.grammar", 3⟩

/-- What it can be: its productions (C++23 [syntax]p1). What the text says in words has a number: 1 `n-char`, 2 `preprocessing-token`, 3 `h-char`, 4 `q-char`,
5 `identifier-start`, 6 `identifier-continue`, 7 `keyword`, 8 `basic-c-char`, 9 `conditional-escape-sequence-char`, 10 `conditional-escape-sequence-char`,
11 `conditional-escape-sequence-char`, 12 `basic-s-char`, 13 `r-char`, 14 `d-char`, 15 `balanced-token`, 16 `lparen`, 17 `new-line`, 18 `h-preprocessing-token`,
19 `format-spec`, 20 `fill`, 21 `format string std sign`, 22 `range-fill`, 23 `range-fill`, 24 `range-fill`, 25 `tuple-fill`, 26 `tuple-fill`, 27 `tuple-fill`,
28 `literal-char`, 29 `root-name`, 30 `root-name`, 31 `relative-path`, 32 `filename`, 33 `preferred-separator`, 34 `fallback-separator`, 35 `IdentityEscape`,
36 `ClassNameCharacter`, 37 `ClassNameCharacter`, 38 `ClassNameCharacter`. -/
def ways : Rule → List (List (Sign Rule))
  | .nChar => [
      [.prose 1]]
  | .nCharSequence => [
      [.rule .nChar], [.rule .nCharSequence, .rule .nChar]]
  | .namedUniversalCharacter => [
      [.word "\\N{", .rule .nCharSequence, .word "}"]]
  | .hexQuad => [
      [.rule .hexadecimalDigit, .rule .hexadecimalDigit, .rule .hexadecimalDigit, .rule .hexadecimalDigit]]
  | .simpleHexadecimalDigitSequence => [
      [.rule .hexadecimalDigit], [.rule .simpleHexadecimalDigitSequence, .rule .hexadecimalDigit]]
  | .universalCharacterName => [
      [.word "\\u", .rule .hexQuad], [.word "\\U", .rule .hexQuad, .rule .hexQuad], [.word "\\u{", .rule .simpleHexadecimalDigitSequence, .word "}"],
      [.rule .namedUniversalCharacter]]
  | .preprocessingToken => [
      [.rule .headerName], [.rule .importKeyword], [.rule .moduleKeyword], [.rule .exportKeyword], [.rule .identifier], [.rule .ppNumber],
      [.rule .characterLiteral], [.rule .userDefinedCharacterLiteral], [.rule .stringLiteral], [.rule .userDefinedStringLiteral],
      [.rule .preprocessingOpOrPunc], [.prose 2]]
  | .token => [
      [.rule .identifier], [.rule .keyword], [.rule .literal], [.rule .operatorOrPunctuator]]
  | .headerName => [
      [.word "<", .rule .hCharSequence, .word ">"], [.word "\"", .rule .qCharSequence, .word "\""]]
  | .hCharSequence => [
      [.rule .hChar], [.rule .hCharSequence, .rule .hChar]]
  | .hChar => [
      [.prose 3]]
  | .qCharSequence => [
      [.rule .qChar], [.rule .qCharSequence, .rule .qChar]]
  | .qChar => [
      [.prose 4]]
  | .ppNumber => [
      [.rule .digit], [.word ".", .rule .digit], [.rule .ppNumber, .rule .identifierContinue], [.rule .ppNumber, .word "'", .rule .digit],
      [.rule .ppNumber, .word "'", .rule .nondigit], [.rule .ppNumber, .word "e", .rule .sign], [.rule .ppNumber, .word "E", .rule .sign],
      [.rule .ppNumber, .word "p", .rule .sign], [.rule .ppNumber, .word "P", .rule .sign], [.rule .ppNumber, .word "."]]
  | .identifier => [
      [.rule .identifierStart], [.rule .identifier, .rule .identifierContinue]]
  | .identifierStart => [
      [.rule .nondigit], [.prose 5]]
  | .identifierContinue => [
      [.rule .digit], [.rule .nondigit], [.prose 6]]
  | .nondigit => [
      [.word "a"], [.word "b"], [.word "c"], [.word "d"], [.word "e"], [.word "f"], [.word "g"], [.word "h"], [.word "i"], [.word "j"], [.word "k"],
      [.word "l"], [.word "m"], [.word "n"], [.word "o"], [.word "p"], [.word "q"], [.word "r"], [.word "s"], [.word "t"], [.word "u"], [.word "v"],
      [.word "w"], [.word "x"], [.word "y"], [.word "z"], [.word "A"], [.word "B"], [.word "C"], [.word "D"], [.word "E"], [.word "F"], [.word "G"],
      [.word "H"], [.word "I"], [.word "J"], [.word "K"], [.word "L"], [.word "M"], [.word "N"], [.word "O"], [.word "P"], [.word "Q"], [.word "R"],
      [.word "S"], [.word "T"], [.word "U"], [.word "V"], [.word "W"], [.word "X"], [.word "Y"], [.word "Z"], [.word "_"]]
  | .digit => [
      [.word "0"], [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"], [.word "8"], [.word "9"]]
  | .keyword => [
      [.prose 7], [.rule .importKeyword], [.rule .moduleKeyword], [.rule .exportKeyword]]
  | .preprocessingOpOrPunc => [
      [.rule .preprocessingOperator], [.rule .operatorOrPunctuator]]
  | .preprocessingOperator => [
      [.word "#"], [.word "##"], [.word "%:"], [.word "%:%:"]]
  | .operatorOrPunctuator => [
      [.word "{"], [.word "}"], [.word "["], [.word "]"], [.word "("], [.word ")"], [.word "<:"], [.word ":>"], [.word "<%"], [.word "%>"], [.word ";"],
      [.word ":"], [.word "..."], [.word "?"], [.word "::"], [.word "."], [.word ".*"], [.word "->"], [.word "->*"], [.word "~"], [.word "!"], [.word "+"],
      [.word "-"], [.word "*"], [.word "/"], [.word "%"], [.word "^"], [.word "&"], [.word "|"], [.word "="], [.word "+="], [.word "-="], [.word "*="],
      [.word "/="], [.word "%="], [.word "^="], [.word "&="], [.word "|="], [.word "=="], [.word "!="], [.word "<"], [.word ">"], [.word "<="], [.word ">="],
      [.word "<=>"], [.word "&&"], [.word "||"], [.word "<<"], [.word ">>"], [.word "<<="], [.word ">>="], [.word "++"], [.word "--"], [.word ","],
      [.word "and"], [.word "or"], [.word "xor"], [.word "not"], [.word "bitand"], [.word "bitor"], [.word "compl"], [.word "and_eq"], [.word "or_eq"],
      [.word "xor_eq"], [.word "not_eq"]]
  | .literal => [
      [.rule .integerLiteral], [.rule .characterLiteral], [.rule .floatingPointLiteral], [.rule .stringLiteral], [.rule .booleanLiteral],
      [.rule .pointerLiteral], [.rule .userDefinedLiteral]]
  | .integerLiteral => [
      [.rule .binaryLiteral, .optional (.rule .integerSuffix)], [.rule .octalLiteral, .optional (.rule .integerSuffix)],
      [.rule .decimalLiteral, .optional (.rule .integerSuffix)], [.rule .hexadecimalLiteral, .optional (.rule .integerSuffix)]]
  | .binaryLiteral => [
      [.word "0b", .rule .binaryDigit], [.word "0B", .rule .binaryDigit], [.rule .binaryLiteral, .optional (.word "'"), .rule .binaryDigit]]
  | .octalLiteral => [
      [.word "0"], [.rule .octalLiteral, .optional (.word "'"), .rule .octalDigit]]
  | .decimalLiteral => [
      [.rule .nonzeroDigit], [.rule .decimalLiteral, .optional (.word "'"), .rule .digit]]
  | .hexadecimalLiteral => [
      [.rule .hexadecimalPrefix, .rule .hexadecimalDigitSequence]]
  | .binaryDigit => [
      [.word "0"], [.word "1"]]
  | .octalDigit => [
      [.word "0"], [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"]]
  | .nonzeroDigit => [
      [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"], [.word "8"], [.word "9"]]
  | .hexadecimalPrefix => [
      [.word "0x"], [.word "0X"]]
  | .hexadecimalDigitSequence => [
      [.rule .hexadecimalDigit], [.rule .hexadecimalDigitSequence, .optional (.word "'"), .rule .hexadecimalDigit]]
  | .hexadecimalDigit => [
      [.word "0"], [.word "1"], [.word "2"], [.word "3"], [.word "4"], [.word "5"], [.word "6"], [.word "7"], [.word "8"], [.word "9"], [.word "a"],
      [.word "b"], [.word "c"], [.word "d"], [.word "e"], [.word "f"], [.word "A"], [.word "B"], [.word "C"], [.word "D"], [.word "E"], [.word "F"]]
  | .integerSuffix => [
      [.rule .unsignedSuffix, .optional (.rule .longSuffix)], [.rule .unsignedSuffix, .optional (.rule .longLongSuffix)],
      [.rule .unsignedSuffix, .optional (.rule .sizeSuffix)], [.rule .longSuffix, .optional (.rule .unsignedSuffix)],
      [.rule .longLongSuffix, .optional (.rule .unsignedSuffix)], [.rule .sizeSuffix, .optional (.rule .unsignedSuffix)]]
  | .unsignedSuffix => [
      [.word "u"], [.word "U"]]
  | .longSuffix => [
      [.word "l"], [.word "L"]]
  | .longLongSuffix => [
      [.word "ll"], [.word "LL"]]
  | .sizeSuffix => [
      [.word "z"], [.word "Z"]]
  | .characterLiteral => [
      [.optional (.rule .encodingPrefix), .word "'", .rule .cCharSequence, .word "'"]]
  | .encodingPrefix => [
      [.word "u8"], [.word "u"], [.word "U"], [.word "L"]]
  | .cCharSequence => [
      [.rule .cChar], [.rule .cCharSequence, .rule .cChar]]
  | .cChar => [
      [.rule .basicCChar], [.rule .escapeSequence], [.rule .universalCharacterName]]
  | .basicCChar => [
      [.prose 8]]
  | .escapeSequence => [
      [.rule .simpleEscapeSequence], [.rule .numericEscapeSequence], [.rule .conditionalEscapeSequence]]
  | .simpleEscapeSequence => [
      [.word "\\", .rule .simpleEscapeSequenceChar]]
  | .simpleEscapeSequenceChar => [
      [.word "'"], [.word "\""], [.word "?"], [.word "\\"], [.word "a"], [.word "b"], [.word "f"], [.word "n"], [.word "r"], [.word "t"], [.word "v"]]
  | .numericEscapeSequence => [
      [.rule .octalEscapeSequence], [.rule .hexadecimalEscapeSequence]]
  | .simpleOctalDigitSequence => [
      [.rule .octalDigit], [.rule .simpleOctalDigitSequence, .rule .octalDigit]]
  | .octalEscapeSequence => [
      [.word "\\", .rule .octalDigit], [.word "\\", .rule .octalDigit, .rule .octalDigit],
      [.word "\\", .rule .octalDigit, .rule .octalDigit, .rule .octalDigit], [.word "\\o{", .rule .simpleOctalDigitSequence, .word "}"]]
  | .hexadecimalEscapeSequence => [
      [.word "\\x", .rule .simpleHexadecimalDigitSequence], [.word "\\x{", .rule .simpleHexadecimalDigitSequence, .word "}"]]
  | .conditionalEscapeSequence => [
      [.word "\\", .rule .conditionalEscapeSequenceChar]]
  | .conditionalEscapeSequenceChar => [
      [.prose 9, .rule .octalDigit, .prose 10, .rule .simpleEscapeSequenceChar, .prose 11]]
  | .floatingPointLiteral => [
      [.rule .decimalFloatingPointLiteral], [.rule .hexadecimalFloatingPointLiteral]]
  | .decimalFloatingPointLiteral => [
      [.rule .fractionalConstant, .optional (.rule .exponentPart), .optional (.rule .floatingPointSuffix)],
      [.rule .digitSequence, .rule .exponentPart, .optional (.rule .floatingPointSuffix)]]
  | .hexadecimalFloatingPointLiteral => [
      [.rule .hexadecimalPrefix, .rule .hexadecimalFractionalConstant, .rule .binaryExponentPart, .optional (.rule .floatingPointSuffix)],
      [.rule .hexadecimalPrefix, .rule .hexadecimalDigitSequence, .rule .binaryExponentPart, .optional (.rule .floatingPointSuffix)]]
  | .fractionalConstant => [
      [.optional (.rule .digitSequence), .word ".", .rule .digitSequence], [.rule .digitSequence, .word "."]]
  | .hexadecimalFractionalConstant => [
      [.optional (.rule .hexadecimalDigitSequence), .word ".", .rule .hexadecimalDigitSequence], [.rule .hexadecimalDigitSequence, .word "."]]
  | .exponentPart => [
      [.word "e", .optional (.rule .sign), .rule .digitSequence], [.word "E", .optional (.rule .sign), .rule .digitSequence]]
  | .binaryExponentPart => [
      [.word "p", .optional (.rule .sign), .rule .digitSequence], [.word "P", .optional (.rule .sign), .rule .digitSequence]]
  | .sign => [
      [.word "+"], [.word "-"]]
  | .digitSequence => [
      [.rule .digit], [.rule .digitSequence, .optional (.word "'"), .rule .digit]]
  | .floatingPointSuffix => [
      [.word "f"], [.word "l"], [.word "f16"], [.word "f32"], [.word "f64"], [.word "f128"], [.word "bf16"], [.word "F"], [.word "L"], [.word "F16"],
      [.word "F32"], [.word "F64"], [.word "F128"], [.word "BF16"]]
  | .stringLiteral => [
      [.optional (.rule .encodingPrefix), .word "\"", .optional (.rule .sCharSequence), .word "\""],
      [.optional (.rule .encodingPrefix), .word "R", .rule .rawString]]
  | .sCharSequence => [
      [.rule .sChar], [.rule .sCharSequence, .rule .sChar]]
  | .sChar => [
      [.rule .basicSChar], [.rule .escapeSequence], [.rule .universalCharacterName]]
  | .basicSChar => [
      [.prose 12]]
  | .rawString => [
      [.word "\"", .optional (.rule .dCharSequence), .word "(", .optional (.rule .rCharSequence), .word ")", .optional (.rule .dCharSequence), .word "\""]]
  | .rCharSequence => [
      [.rule .rChar], [.rule .rCharSequence, .rule .rChar]]
  | .rChar => [
      [.prose 13]]
  | .dCharSequence => [
      [.rule .dChar], [.rule .dCharSequence, .rule .dChar]]
  | .dChar => [
      [.prose 14]]
  | .booleanLiteral => [
      [.word "false"], [.word "true"]]
  | .pointerLiteral => [
      [.word "nullptr"]]
  | .userDefinedLiteral => [
      [.rule .userDefinedIntegerLiteral], [.rule .userDefinedFloatingPointLiteral], [.rule .userDefinedStringLiteral], [.rule .userDefinedCharacterLiteral]]
  | .userDefinedIntegerLiteral => [
      [.rule .decimalLiteral, .rule .udSuffix], [.rule .octalLiteral, .rule .udSuffix], [.rule .hexadecimalLiteral, .rule .udSuffix],
      [.rule .binaryLiteral, .rule .udSuffix]]
  | .userDefinedFloatingPointLiteral => [
      [.rule .fractionalConstant, .optional (.rule .exponentPart), .rule .udSuffix], [.rule .digitSequence, .rule .exponentPart, .rule .udSuffix],
      [.rule .hexadecimalPrefix, .rule .hexadecimalFractionalConstant, .rule .binaryExponentPart, .rule .udSuffix],
      [.rule .hexadecimalPrefix, .rule .hexadecimalDigitSequence, .rule .binaryExponentPart, .rule .udSuffix]]
  | .userDefinedStringLiteral => [
      [.rule .stringLiteral, .rule .udSuffix]]
  | .userDefinedCharacterLiteral => [
      [.rule .characterLiteral, .rule .udSuffix]]
  | .udSuffix => [
      [.rule .identifier]]
  | .translationUnit => [
      [.optional (.rule .declarationSeq)],
      [.optional (.rule .globalModuleFragment), .rule .moduleDeclaration, .optional (.rule .declarationSeq), .optional (.rule .privateModuleFragment)]]
  | .primaryExpression => [
      [.rule .literal], [.word "this"], [.word "(", .rule .expression, .word ")"], [.rule .idExpression], [.rule .lambdaExpression], [.rule .foldExpression],
      [.rule .requiresExpression]]
  | .idExpression => [
      [.rule .unqualifiedId], [.rule .qualifiedId]]
  | .unqualifiedId => [
      [.rule .identifier], [.rule .operatorFunctionId], [.rule .conversionFunctionId], [.rule .literalOperatorId], [.word "~", .rule .typeName],
      [.word "~", .rule .decltypeSpecifier], [.rule .templateId]]
  | .qualifiedId => [
      [.rule .nestedNameSpecifier, .optional (.word "template"), .rule .unqualifiedId]]
  | .nestedNameSpecifier => [
      [.word "::"], [.rule .typeName, .word "::"], [.rule .namespaceName, .word "::"], [.rule .decltypeSpecifier, .word "::"],
      [.rule .nestedNameSpecifier, .rule .identifier, .word "::"],
      [.rule .nestedNameSpecifier, .optional (.word "template"), .rule .simpleTemplateId, .word "::"]]
  | .lambdaExpression => [
      [.rule .lambdaIntroducer, .optional (.rule .attributeSpecifierSeq), .rule .lambdaDeclarator, .rule .compoundStatement],
      [.rule .lambdaIntroducer, .word "<", .rule .templateParameterList, .word ">", .optional (.rule .requiresClause), .optional (.rule .attributeSpecifierSeq), .rule .lambdaDeclarator, .rule .compoundStatement]]
  | .lambdaIntroducer => [
      [.word "[", .optional (.rule .lambdaCapture), .word "]"]]
  | .lambdaDeclarator => [
      [.rule .lambdaSpecifierSeq, .optional (.rule .noexceptSpecifier), .optional (.rule .attributeSpecifierSeq), .optional (.rule .trailingReturnType)],
      [.rule .noexceptSpecifier, .optional (.rule .attributeSpecifierSeq), .optional (.rule .trailingReturnType)], [.optional (.rule .trailingReturnType)],
      [.word "(", .rule .parameterDeclarationClause, .word ")", .optional (.rule .lambdaSpecifierSeq), .optional (.rule .noexceptSpecifier), .optional (.rule .attributeSpecifierSeq), .optional (.rule .trailingReturnType), .optional (.rule .requiresClause)]]
  | .lambdaSpecifier => [
      [.word "consteval"], [.word "constexpr"], [.word "mutable"], [.word "static"]]
  | .lambdaSpecifierSeq => [
      [.rule .lambdaSpecifier], [.rule .lambdaSpecifier, .rule .lambdaSpecifierSeq]]
  | .lambdaCapture => [
      [.rule .captureDefault], [.rule .captureList], [.rule .captureDefault, .word ",", .rule .captureList]]
  | .captureDefault => [
      [.word "&"], [.word "="]]
  | .captureList => [
      [.rule .capture], [.rule .captureList, .word ",", .rule .capture]]
  | .capture => [
      [.rule .simpleCapture], [.rule .initCapture]]
  | .simpleCapture => [
      [.rule .identifier, .optional (.word "...")], [.word "&", .rule .identifier, .optional (.word "...")], [.word "this"], [.word "*", .word "this"]]
  | .initCapture => [
      [.optional (.word "..."), .rule .identifier, .rule .initializer], [.word "&", .optional (.word "..."), .rule .identifier, .rule .initializer]]
  | .foldExpression => [
      [.word "(", .rule .castExpression, .rule .foldOperator, .word "...", .word ")"],
      [.word "(", .word "...", .rule .foldOperator, .rule .castExpression, .word ")"],
      [.word "(", .rule .castExpression, .rule .foldOperator, .word "...", .rule .foldOperator, .rule .castExpression, .word ")"]]
  | .foldOperator => [
      [.word "+"], [.word "-"], [.word "*"], [.word "/"], [.word "%"], [.word "^"], [.word "&"], [.word "|"], [.word "<<"], [.word ">>"], [.word "+="],
      [.word "-="], [.word "*="], [.word "/="], [.word "%="], [.word "^="], [.word "&="], [.word "|="], [.word "<<="], [.word ">>="], [.word "="], [.word "=="],
      [.word "!="], [.word "<"], [.word ">"], [.word "<="], [.word ">="], [.word "&&"], [.word "||"], [.word ","], [.word ".*"], [.word "->*"]]
  | .requiresExpression => [
      [.word "requires", .optional (.rule .requirementParameterList), .rule .requirementBody]]
  | .requirementParameterList => [
      [.word "(", .rule .parameterDeclarationClause, .word ")"]]
  | .requirementBody => [
      [.word "{", .rule .requirementSeq, .word "}"]]
  | .requirementSeq => [
      [.rule .requirement], [.rule .requirement, .rule .requirementSeq]]
  | .requirement => [
      [.rule .simpleRequirement], [.rule .typeRequirement], [.rule .compoundRequirement], [.rule .nestedRequirement]]
  | .simpleRequirement => [
      [.rule .expression, .word ";"]]
  | .typeRequirement => [
      [.word "typename", .optional (.rule .nestedNameSpecifier), .rule .typeName, .word ";"]]
  | .compoundRequirement => [
      [.word "{", .rule .expression, .word "}", .optional (.word "noexcept"), .optional (.rule .returnTypeRequirement), .word ";"]]
  | .returnTypeRequirement => [
      [.word "->", .rule .typeConstraint]]
  | .nestedRequirement => [
      [.word "requires", .rule .constraintExpression, .word ";"]]
  | .postfixExpression => [
      [.rule .primaryExpression], [.rule .postfixExpression, .word "[", .optional (.rule .expressionList), .word "]"],
      [.rule .postfixExpression, .word "(", .optional (.rule .expressionList), .word ")"],
      [.rule .simpleTypeSpecifier, .word "(", .optional (.rule .expressionList), .word ")"],
      [.rule .typenameSpecifier, .word "(", .optional (.rule .expressionList), .word ")"], [.rule .simpleTypeSpecifier, .rule .bracedInitList],
      [.rule .typenameSpecifier, .rule .bracedInitList], [.rule .postfixExpression, .word ".", .optional (.word "template"), .rule .idExpression],
      [.rule .postfixExpression, .word "->", .optional (.word "template"), .rule .idExpression], [.rule .postfixExpression, .word "++"],
      [.rule .postfixExpression, .word "--"], [.word "dynamic_cast", .word "<", .rule .typeId, .word ">", .word "(", .rule .expression, .word ")"],
      [.word "static_cast", .word "<", .rule .typeId, .word ">", .word "(", .rule .expression, .word ")"],
      [.word "reinterpret_cast", .word "<", .rule .typeId, .word ">", .word "(", .rule .expression, .word ")"],
      [.word "const_cast", .word "<", .rule .typeId, .word ">", .word "(", .rule .expression, .word ")"],
      [.word "typeid", .word "(", .rule .expression, .word ")"], [.word "typeid", .word "(", .rule .typeId, .word ")"]]
  | .expressionList => [
      [.rule .initializerList]]
  | .unaryExpression => [
      [.rule .postfixExpression], [.rule .unaryOperator, .rule .castExpression], [.word "++", .rule .castExpression], [.word "--", .rule .castExpression],
      [.rule .awaitExpression], [.word "sizeof", .rule .unaryExpression], [.word "sizeof", .word "(", .rule .typeId, .word ")"],
      [.word "sizeof", .word "...", .word "(", .rule .identifier, .word ")"], [.word "alignof", .word "(", .rule .typeId, .word ")"],
      [.rule .noexceptExpression], [.rule .newExpression], [.rule .deleteExpression]]
  | .unaryOperator => [
      [.word "*"], [.word "&"], [.word "+"], [.word "-"], [.word "!"], [.word "~"]]
  | .awaitExpression => [
      [.word "co_await", .rule .castExpression]]
  | .noexceptExpression => [
      [.word "noexcept", .word "(", .rule .expression, .word ")"]]
  | .newExpression => [
      [.optional (.word "::"), .word "new", .optional (.rule .newPlacement), .rule .newTypeId, .optional (.rule .newInitializer)],
      [.optional (.word "::"), .word "new", .optional (.rule .newPlacement), .word "(", .rule .typeId, .word ")", .optional (.rule .newInitializer)]]
  | .newPlacement => [
      [.word "(", .rule .expressionList, .word ")"]]
  | .newTypeId => [
      [.rule .typeSpecifierSeq, .optional (.rule .newDeclarator)]]
  | .newDeclarator => [
      [.rule .ptrOperator, .optional (.rule .newDeclarator)], [.rule .noptrNewDeclarator]]
  | .noptrNewDeclarator => [
      [.word "[", .optional (.rule .expression), .word "]", .optional (.rule .attributeSpecifierSeq)],
      [.rule .noptrNewDeclarator, .word "[", .rule .constantExpression, .word "]", .optional (.rule .attributeSpecifierSeq)]]
  | .newInitializer => [
      [.word "(", .optional (.rule .expressionList), .word ")"], [.rule .bracedInitList]]
  | .deleteExpression => [
      [.optional (.word "::"), .word "delete", .rule .castExpression], [.optional (.word "::"), .word "delete", .word "[", .word "]", .rule .castExpression]]
  | .castExpression => [
      [.rule .unaryExpression], [.word "(", .rule .typeId, .word ")", .rule .castExpression]]
  | .pmExpression => [
      [.rule .castExpression], [.rule .pmExpression, .word ".*", .rule .castExpression], [.rule .pmExpression, .word "->*", .rule .castExpression]]
  | .multiplicativeExpression => [
      [.rule .pmExpression], [.rule .multiplicativeExpression, .word "*", .rule .pmExpression],
      [.rule .multiplicativeExpression, .word "/", .rule .pmExpression], [.rule .multiplicativeExpression, .word "%", .rule .pmExpression]]
  | .additiveExpression => [
      [.rule .multiplicativeExpression], [.rule .additiveExpression, .word "+", .rule .multiplicativeExpression],
      [.rule .additiveExpression, .word "-", .rule .multiplicativeExpression]]
  | .shiftExpression => [
      [.rule .additiveExpression], [.rule .shiftExpression, .word "<<", .rule .additiveExpression],
      [.rule .shiftExpression, .word ">>", .rule .additiveExpression]]
  | .compareExpression => [
      [.rule .shiftExpression], [.rule .compareExpression, .word "<=>", .rule .shiftExpression]]
  | .relationalExpression => [
      [.rule .compareExpression], [.rule .relationalExpression, .word "<", .rule .compareExpression],
      [.rule .relationalExpression, .word ">", .rule .compareExpression], [.rule .relationalExpression, .word "<=", .rule .compareExpression],
      [.rule .relationalExpression, .word ">=", .rule .compareExpression]]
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
      [.rule .logicalOrExpression], [.rule .logicalOrExpression, .word "?", .rule .expression, .word ":", .rule .assignmentExpression]]
  | .yieldExpression => [
      [.word "co_yield", .rule .assignmentExpression], [.word "co_yield", .rule .bracedInitList]]
  | .throwExpression => [
      [.word "throw", .optional (.rule .assignmentExpression)]]
  | .assignmentExpression => [
      [.rule .conditionalExpression], [.rule .yieldExpression], [.rule .throwExpression],
      [.rule .logicalOrExpression, .rule .assignmentOperator, .rule .initializerClause]]
  | .assignmentOperator => [
      [.word "="], [.word "*="], [.word "/="], [.word "%="], [.word "+="], [.word "-="], [.word ">>="], [.word "<<="], [.word "&="], [.word "^="], [.word "|="]]
  | .expression => [
      [.rule .assignmentExpression], [.rule .expression, .word ",", .rule .assignmentExpression]]
  | .constantExpression => [
      [.rule .conditionalExpression]]
  | .statement => [
      [.rule .labeledStatement], [.optional (.rule .attributeSpecifierSeq), .rule .expressionStatement],
      [.optional (.rule .attributeSpecifierSeq), .rule .compoundStatement], [.optional (.rule .attributeSpecifierSeq), .rule .selectionStatement],
      [.optional (.rule .attributeSpecifierSeq), .rule .iterationStatement], [.optional (.rule .attributeSpecifierSeq), .rule .jumpStatement],
      [.rule .declarationStatement], [.optional (.rule .attributeSpecifierSeq), .rule .tryBlock]]
  | .initStatement => [
      [.rule .expressionStatement], [.rule .simpleDeclaration], [.rule .aliasDeclaration]]
  | .condition => [
      [.rule .expression], [.optional (.rule .attributeSpecifierSeq), .rule .declSpecifierSeq, .rule .declarator, .rule .braceOrEqualInitializer]]
  | .label => [
      [.optional (.rule .attributeSpecifierSeq), .rule .identifier, .word ":"],
      [.optional (.rule .attributeSpecifierSeq), .word "case", .rule .constantExpression, .word ":"],
      [.optional (.rule .attributeSpecifierSeq), .word "default", .word ":"]]
  | .labeledStatement => [
      [.rule .label, .rule .statement]]
  | .expressionStatement => [
      [.optional (.rule .expression), .word ";"]]
  | .compoundStatement => [
      [.word "{", .optional (.rule .statementSeq), .optional (.rule .labelSeq), .word "}"]]
  | .statementSeq => [
      [.rule .statement], [.rule .statementSeq, .rule .statement]]
  | .labelSeq => [
      [.rule .label], [.rule .labelSeq, .rule .label]]
  | .selectionStatement => [
      [.word "if", .optional (.word "constexpr"), .word "(", .optional (.rule .initStatement), .rule .condition, .word ")", .rule .statement],
      [.word "if", .optional (.word "constexpr"), .word "(", .optional (.rule .initStatement), .rule .condition, .word ")", .rule .statement, .word "else", .rule .statement],
      [.word "if", .optional (.word "!"), .word "consteval", .rule .compoundStatement],
      [.word "if", .optional (.word "!"), .word "consteval", .rule .compoundStatement, .word "else", .rule .statement],
      [.word "switch", .word "(", .optional (.rule .initStatement), .rule .condition, .word ")", .rule .statement]]
  | .iterationStatement => [
      [.word "while", .word "(", .rule .condition, .word ")", .rule .statement],
      [.word "do", .rule .statement, .word "while", .word "(", .rule .expression, .word ")", .word ";"],
      [.word "for", .word "(", .rule .initStatement, .optional (.rule .condition), .word ";", .optional (.rule .expression), .word ")", .rule .statement],
      [.word "for", .word "(", .optional (.rule .initStatement), .rule .forRangeDeclaration, .word ":", .rule .forRangeInitializer, .word ")", .rule .statement]]
  | .forRangeDeclaration => [
      [.optional (.rule .attributeSpecifierSeq), .rule .declSpecifierSeq, .rule .declarator],
      [.optional (.rule .attributeSpecifierSeq), .rule .declSpecifierSeq, .optional (.rule .refQualifier), .word "[", .rule .identifierList, .word "]"]]
  | .forRangeInitializer => [
      [.rule .exprOrBracedInitList]]
  | .jumpStatement => [
      [.word "break", .word ";"], [.word "continue", .word ";"], [.word "return", .optional (.rule .exprOrBracedInitList), .word ";"],
      [.rule .coroutineReturnStatement], [.word "goto", .rule .identifier, .word ";"]]
  | .coroutineReturnStatement => [
      [.word "co_return", .optional (.rule .exprOrBracedInitList), .word ";"]]
  | .declarationStatement => [
      [.rule .blockDeclaration]]
  | .declarationSeq => [
      [.rule .«declaration»], [.rule .declarationSeq, .rule .«declaration»]]
  | .«declaration» => [
      [.rule .nameDeclaration], [.rule .specialDeclaration]]
  | .nameDeclaration => [
      [.rule .blockDeclaration], [.rule .nodeclspecFunctionDeclaration], [.rule .functionDefinition], [.rule .templateDeclaration], [.rule .deductionGuide],
      [.rule .linkageSpecification], [.rule .namespaceDefinition], [.rule .emptyDeclaration], [.rule .attributeDeclaration], [.rule .moduleImportDeclaration]]
  | .specialDeclaration => [
      [.rule .explicitInstantiation], [.rule .explicitSpecialization], [.rule .exportDeclaration]]
  | .blockDeclaration => [
      [.rule .simpleDeclaration], [.rule .asmDeclaration], [.rule .namespaceAliasDefinition], [.rule .usingDeclaration], [.rule .usingEnumDeclaration],
      [.rule .usingDirective], [.rule .staticAssertDeclaration], [.rule .aliasDeclaration], [.rule .opaqueEnumDeclaration]]
  | .nodeclspecFunctionDeclaration => [
      [.optional (.rule .attributeSpecifierSeq), .rule .declarator, .word ";"]]
  | .aliasDeclaration => [
      [.word "using", .rule .identifier, .optional (.rule .attributeSpecifierSeq), .word "=", .rule .definingTypeId, .word ";"]]
  | .simpleDeclaration => [
      [.rule .declSpecifierSeq, .optional (.rule .initDeclaratorList), .word ";"],
      [.rule .attributeSpecifierSeq, .rule .declSpecifierSeq, .rule .initDeclaratorList, .word ";"],
      [.optional (.rule .attributeSpecifierSeq), .rule .declSpecifierSeq, .optional (.rule .refQualifier), .word "[", .rule .identifierList, .word "]", .rule .initializer, .word ";"]]
  | .staticAssertDeclaration => [
      [.word "static_assert", .word "(", .rule .constantExpression, .word ")", .word ";"],
      [.word "static_assert", .word "(", .rule .constantExpression, .word ",", .rule .stringLiteral, .word ")", .word ";"]]
  | .emptyDeclaration => [
      [.word ";"]]
  | .attributeDeclaration => [
      [.rule .attributeSpecifierSeq, .word ";"]]
  | .declSpecifier => [
      [.rule .storageClassSpecifier], [.rule .definingTypeSpecifier], [.rule .functionSpecifier], [.word "friend"], [.word "typedef"], [.word "constexpr"],
      [.word "consteval"], [.word "constinit"], [.word "inline"]]
  | .declSpecifierSeq => [
      [.rule .declSpecifier, .optional (.rule .attributeSpecifierSeq)], [.rule .declSpecifier, .rule .declSpecifierSeq]]
  | .storageClassSpecifier => [
      [.word "static"], [.word "thread_local"], [.word "extern"], [.word "mutable"]]
  | .functionSpecifier => [
      [.word "virtual"], [.rule .explicitSpecifier]]
  | .explicitSpecifier => [
      [.word "explicit", .word "(", .rule .constantExpression, .word ")"], [.word "explicit"]]
  | .typedefName => [
      [.rule .identifier], [.rule .simpleTemplateId]]
  | .typeSpecifier => [
      [.rule .simpleTypeSpecifier], [.rule .elaboratedTypeSpecifier], [.rule .typenameSpecifier], [.rule .cvQualifier]]
  | .typeSpecifierSeq => [
      [.rule .typeSpecifier, .optional (.rule .attributeSpecifierSeq)], [.rule .typeSpecifier, .rule .typeSpecifierSeq]]
  | .definingTypeSpecifier => [
      [.rule .typeSpecifier], [.rule .classSpecifier], [.rule .enumSpecifier]]
  | .definingTypeSpecifierSeq => [
      [.rule .definingTypeSpecifier, .optional (.rule .attributeSpecifierSeq)], [.rule .definingTypeSpecifier, .rule .definingTypeSpecifierSeq]]
  | .simpleTypeSpecifier => [
      [.optional (.rule .nestedNameSpecifier), .rule .typeName], [.rule .nestedNameSpecifier, .word "template", .rule .simpleTemplateId],
      [.rule .decltypeSpecifier], [.rule .placeholderTypeSpecifier], [.optional (.rule .nestedNameSpecifier), .rule .templateName], [.word "char"],
      [.word "char8_t"], [.word "char16_t"], [.word "char32_t"], [.word "wchar_t"], [.word "bool"], [.word "short"], [.word "int"], [.word "long"],
      [.word "signed"], [.word "unsigned"], [.word "float"], [.word "double"], [.word "void"]]
  | .typeName => [
      [.rule .className], [.rule .enumName], [.rule .typedefName]]
  | .elaboratedTypeSpecifier => [
      [.rule .classKey, .optional (.rule .attributeSpecifierSeq), .optional (.rule .nestedNameSpecifier), .rule .identifier],
      [.rule .classKey, .rule .simpleTemplateId], [.rule .classKey, .rule .nestedNameSpecifier, .optional (.word "template"), .rule .simpleTemplateId],
      [.word "enum", .optional (.rule .nestedNameSpecifier), .rule .identifier]]
  | .decltypeSpecifier => [
      [.word "decltype", .word "(", .rule .expression, .word ")"]]
  | .placeholderTypeSpecifier => [
      [.optional (.rule .typeConstraint), .word "auto"], [.optional (.rule .typeConstraint), .word "decltype", .word "(", .word "auto", .word ")"]]
  | .initDeclaratorList => [
      [.rule .initDeclarator], [.rule .initDeclaratorList, .word ",", .rule .initDeclarator]]
  | .initDeclarator => [
      [.rule .declarator, .optional (.rule .initializer)], [.rule .declarator, .rule .requiresClause]]
  | .declarator => [
      [.rule .ptrDeclarator], [.rule .noptrDeclarator, .rule .parametersAndQualifiers, .rule .trailingReturnType]]
  | .ptrDeclarator => [
      [.rule .noptrDeclarator], [.rule .ptrOperator, .rule .ptrDeclarator]]
  | .noptrDeclarator => [
      [.rule .declaratorId, .optional (.rule .attributeSpecifierSeq)], [.rule .noptrDeclarator, .rule .parametersAndQualifiers],
      [.rule .noptrDeclarator, .word "[", .optional (.rule .constantExpression), .word "]", .optional (.rule .attributeSpecifierSeq)],
      [.word "(", .rule .ptrDeclarator, .word ")"]]
  | .parametersAndQualifiers => [
      [.word "(", .rule .parameterDeclarationClause, .word ")", .optional (.rule .cvQualifierSeq), .optional (.rule .refQualifier), .optional (.rule .noexceptSpecifier), .optional (.rule .attributeSpecifierSeq)]]
  | .trailingReturnType => [
      [.word "->", .rule .typeId]]
  | .ptrOperator => [
      [.word "*", .optional (.rule .attributeSpecifierSeq), .optional (.rule .cvQualifierSeq)], [.word "&", .optional (.rule .attributeSpecifierSeq)],
      [.word "&&", .optional (.rule .attributeSpecifierSeq)],
      [.rule .nestedNameSpecifier, .word "*", .optional (.rule .attributeSpecifierSeq), .optional (.rule .cvQualifierSeq)]]
  | .cvQualifierSeq => [
      [.rule .cvQualifier, .optional (.rule .cvQualifierSeq)]]
  | .cvQualifier => [
      [.word "const"], [.word "volatile"]]
  | .refQualifier => [
      [.word "&"], [.word "&&"]]
  | .declaratorId => [
      [.optional (.word "..."), .rule .idExpression]]
  | .typeId => [
      [.rule .typeSpecifierSeq, .optional (.rule .abstractDeclarator)]]
  | .definingTypeId => [
      [.rule .definingTypeSpecifierSeq, .optional (.rule .abstractDeclarator)]]
  | .abstractDeclarator => [
      [.rule .ptrAbstractDeclarator], [.optional (.rule .noptrAbstractDeclarator), .rule .parametersAndQualifiers, .rule .trailingReturnType],
      [.rule .abstractPackDeclarator]]
  | .ptrAbstractDeclarator => [
      [.rule .noptrAbstractDeclarator], [.rule .ptrOperator, .optional (.rule .ptrAbstractDeclarator)]]
  | .noptrAbstractDeclarator => [
      [.optional (.rule .noptrAbstractDeclarator), .rule .parametersAndQualifiers],
      [.optional (.rule .noptrAbstractDeclarator), .word "[", .optional (.rule .constantExpression), .word "]", .optional (.rule .attributeSpecifierSeq)],
      [.word "(", .rule .ptrAbstractDeclarator, .word ")"]]
  | .abstractPackDeclarator => [
      [.rule .noptrAbstractPackDeclarator], [.rule .ptrOperator, .rule .abstractPackDeclarator]]
  | .noptrAbstractPackDeclarator => [
      [.rule .noptrAbstractPackDeclarator, .rule .parametersAndQualifiers],
      [.rule .noptrAbstractPackDeclarator, .word "[", .optional (.rule .constantExpression), .word "]", .optional (.rule .attributeSpecifierSeq)], [.word "..."]]
  | .parameterDeclarationClause => [
      [.optional (.rule .parameterDeclarationList), .optional (.word "...")], [.rule .parameterDeclarationList, .word ",", .word "..."]]
  | .parameterDeclarationList => [
      [.rule .parameterDeclaration], [.rule .parameterDeclarationList, .word ",", .rule .parameterDeclaration]]
  | .parameterDeclaration => [
      [.optional (.rule .attributeSpecifierSeq), .optional (.word "this"), .rule .declSpecifierSeq, .rule .declarator],
      [.optional (.rule .attributeSpecifierSeq), .rule .declSpecifierSeq, .rule .declarator, .word "=", .rule .initializerClause],
      [.optional (.rule .attributeSpecifierSeq), .optional (.word "this"), .rule .declSpecifierSeq, .optional (.rule .abstractDeclarator)],
      [.optional (.rule .attributeSpecifierSeq), .rule .declSpecifierSeq, .optional (.rule .abstractDeclarator), .word "=", .rule .initializerClause]]
  | .initializer => [
      [.rule .braceOrEqualInitializer], [.word "(", .rule .expressionList, .word ")"]]
  | .braceOrEqualInitializer => [
      [.word "=", .rule .initializerClause], [.rule .bracedInitList]]
  | .initializerClause => [
      [.rule .assignmentExpression], [.rule .bracedInitList]]
  | .bracedInitList => [
      [.word "{", .rule .initializerList, .optional (.word ","), .word "}"], [.word "{", .rule .designatedInitializerList, .optional (.word ","), .word "}"],
      [.word "{", .word "}"]]
  | .initializerList => [
      [.rule .initializerClause, .optional (.word "...")], [.rule .initializerList, .word ",", .rule .initializerClause, .optional (.word "...")]]
  | .designatedInitializerList => [
      [.rule .designatedInitializerClause], [.rule .designatedInitializerList, .word ",", .rule .designatedInitializerClause]]
  | .designatedInitializerClause => [
      [.rule .designator, .rule .braceOrEqualInitializer]]
  | .designator => [
      [.word ".", .rule .identifier]]
  | .exprOrBracedInitList => [
      [.rule .expression], [.rule .bracedInitList]]
  | .functionDefinition => [
      [.optional (.rule .attributeSpecifierSeq), .optional (.rule .declSpecifierSeq), .rule .declarator, .optional (.rule .virtSpecifierSeq), .rule .functionBody],
      [.optional (.rule .attributeSpecifierSeq), .optional (.rule .declSpecifierSeq), .rule .declarator, .rule .requiresClause, .rule .functionBody]]
  | .functionBody => [
      [.optional (.rule .ctorInitializer), .rule .compoundStatement], [.rule .functionTryBlock], [.word "=", .word "default", .word ";"],
      [.word "=", .word "delete", .word ";"]]
  | .enumName => [
      [.rule .identifier]]
  | .enumSpecifier => [
      [.rule .enumHead, .word "{", .optional (.rule .enumeratorList), .word "}"], [.rule .enumHead, .word "{", .rule .enumeratorList, .word ",", .word "}"]]
  | .enumHead => [
      [.rule .enumKey, .optional (.rule .attributeSpecifierSeq), .optional (.rule .enumHeadName), .optional (.rule .enumBase)]]
  | .enumHeadName => [
      [.optional (.rule .nestedNameSpecifier), .rule .identifier]]
  | .opaqueEnumDeclaration => [
      [.rule .enumKey, .optional (.rule .attributeSpecifierSeq), .rule .enumHeadName, .optional (.rule .enumBase), .word ";"]]
  | .enumKey => [
      [.word "enum"], [.word "enum", .word "class"], [.word "enum", .word "struct"]]
  | .enumBase => [
      [.word ":", .rule .typeSpecifierSeq]]
  | .enumeratorList => [
      [.rule .enumeratorDefinition], [.rule .enumeratorList, .word ",", .rule .enumeratorDefinition]]
  | .enumeratorDefinition => [
      [.rule .enumerator], [.rule .enumerator, .word "=", .rule .constantExpression]]
  | .enumerator => [
      [.rule .identifier, .optional (.rule .attributeSpecifierSeq)]]
  | .usingEnumDeclaration => [
      [.word "using", .word "enum", .rule .usingEnumDeclarator, .word ";"]]
  | .usingEnumDeclarator => [
      [.optional (.rule .nestedNameSpecifier), .rule .identifier], [.optional (.rule .nestedNameSpecifier), .rule .simpleTemplateId]]
  | .namespaceName => [
      [.rule .identifier], [.rule .namespaceAlias]]
  | .namespaceDefinition => [
      [.rule .namedNamespaceDefinition], [.rule .unnamedNamespaceDefinition], [.rule .nestedNamespaceDefinition]]
  | .namedNamespaceDefinition => [
      [.optional (.word "inline"), .word "namespace", .optional (.rule .attributeSpecifierSeq), .rule .identifier, .word "{", .rule .namespaceBody, .word "}"]]
  | .unnamedNamespaceDefinition => [
      [.optional (.word "inline"), .word "namespace", .optional (.rule .attributeSpecifierSeq), .word "{", .rule .namespaceBody, .word "}"]]
  | .nestedNamespaceDefinition => [
      [.word "namespace", .rule .enclosingNamespaceSpecifier, .word "::", .optional (.word "inline"), .rule .identifier, .word "{", .rule .namespaceBody, .word "}"]]
  | .enclosingNamespaceSpecifier => [
      [.rule .identifier], [.rule .enclosingNamespaceSpecifier, .word "::", .optional (.word "inline"), .rule .identifier]]
  | .namespaceBody => [
      [.optional (.rule .declarationSeq)]]
  | .namespaceAlias => [
      [.rule .identifier]]
  | .namespaceAliasDefinition => [
      [.word "namespace", .rule .identifier, .word "=", .rule .qualifiedNamespaceSpecifier, .word ";"]]
  | .qualifiedNamespaceSpecifier => [
      [.optional (.rule .nestedNameSpecifier), .rule .namespaceName]]
  | .usingDirective => [
      [.optional (.rule .attributeSpecifierSeq), .word "using", .word "namespace", .optional (.rule .nestedNameSpecifier), .rule .namespaceName, .word ";"]]
  | .usingDeclaration => [
      [.word "using", .rule .usingDeclaratorList, .word ";"]]
  | .usingDeclaratorList => [
      [.rule .usingDeclarator, .optional (.word "...")], [.rule .usingDeclaratorList, .word ",", .rule .usingDeclarator, .optional (.word "...")]]
  | .usingDeclarator => [
      [.optional (.word "typename"), .rule .nestedNameSpecifier, .rule .unqualifiedId]]
  | .asmDeclaration => [
      [.optional (.rule .attributeSpecifierSeq), .word "asm", .word "(", .rule .stringLiteral, .word ")", .word ";"]]
  | .linkageSpecification => [
      [.word "extern", .rule .stringLiteral, .word "{", .optional (.rule .declarationSeq), .word "}"],
      [.word "extern", .rule .stringLiteral, .rule .nameDeclaration]]
  | .attributeSpecifierSeq => [
      [.optional (.rule .attributeSpecifierSeq), .rule .attributeSpecifier]]
  | .attributeSpecifier => [
      [.word "[", .word "[", .optional (.rule .attributeUsingPrefix), .rule .attributeList, .word "]", .word "]"], [.rule .alignmentSpecifier]]
  | .alignmentSpecifier => [
      [.word "alignas", .word "(", .rule .typeId, .optional (.word "..."), .word ")"],
      [.word "alignas", .word "(", .rule .constantExpression, .optional (.word "..."), .word ")"]]
  | .attributeUsingPrefix => [
      [.word "using", .rule .attributeNamespace, .word ":"]]
  | .attributeList => [
      [.optional (.rule .«attribute»)], [.rule .attributeList, .word ",", .optional (.rule .«attribute»)], [.rule .«attribute», .word "..."],
      [.rule .attributeList, .word ",", .rule .«attribute», .word "..."]]
  | .«attribute» => [
      [.rule .attributeToken, .optional (.rule .attributeArgumentClause)]]
  | .attributeToken => [
      [.rule .identifier], [.rule .attributeScopedToken]]
  | .attributeScopedToken => [
      [.rule .attributeNamespace, .word "::", .rule .identifier]]
  | .attributeNamespace => [
      [.rule .identifier]]
  | .attributeArgumentClause => [
      [.word "(", .optional (.rule .balancedTokenSeq), .word ")"]]
  | .balancedTokenSeq => [
      [.rule .balancedToken], [.rule .balancedTokenSeq, .rule .balancedToken]]
  | .balancedToken => [
      [.word "(", .optional (.rule .balancedTokenSeq), .word ")"], [.word "[", .optional (.rule .balancedTokenSeq), .word "]"],
      [.word "{", .optional (.rule .balancedTokenSeq), .word "}"], [.prose 15]]
  | .moduleDeclaration => [
      [.optional (.rule .exportKeyword), .rule .moduleKeyword, .rule .moduleName, .optional (.rule .modulePartition), .optional (.rule .attributeSpecifierSeq), .word ";"]]
  | .moduleName => [
      [.optional (.rule .moduleNameQualifier), .rule .identifier]]
  | .modulePartition => [
      [.word ":", .optional (.rule .moduleNameQualifier), .rule .identifier]]
  | .moduleNameQualifier => [
      [.rule .identifier, .word "."], [.rule .moduleNameQualifier, .rule .identifier, .word "."]]
  | .exportDeclaration => [
      [.word "export", .rule .nameDeclaration], [.word "export", .word "{", .optional (.rule .declarationSeq), .word "}"],
      [.rule .exportKeyword, .rule .moduleImportDeclaration]]
  | .moduleImportDeclaration => [
      [.rule .importKeyword, .rule .moduleName, .optional (.rule .attributeSpecifierSeq), .word ";"],
      [.rule .importKeyword, .rule .modulePartition, .optional (.rule .attributeSpecifierSeq), .word ";"],
      [.rule .importKeyword, .rule .headerName, .optional (.rule .attributeSpecifierSeq), .word ";"]]
  | .globalModuleFragment => [
      [.rule .moduleKeyword, .word ";", .optional (.rule .declarationSeq)]]
  | .privateModuleFragment => [
      [.rule .moduleKeyword, .word ":", .word "private", .word ";", .optional (.rule .declarationSeq)]]
  | .className => [
      [.rule .identifier], [.rule .simpleTemplateId]]
  | .classSpecifier => [
      [.rule .classHead, .word "{", .optional (.rule .memberSpecification), .word "}"]]
  | .classHead => [
      [.rule .classKey, .optional (.rule .attributeSpecifierSeq), .rule .classHeadName, .optional (.rule .classVirtSpecifier), .optional (.rule .baseClause)],
      [.rule .classKey, .optional (.rule .attributeSpecifierSeq), .optional (.rule .baseClause)]]
  | .classHeadName => [
      [.optional (.rule .nestedNameSpecifier), .rule .className]]
  | .classVirtSpecifier => [
      [.word "final"]]
  | .classKey => [
      [.word "class"], [.word "struct"], [.word "union"]]
  | .memberSpecification => [
      [.rule .memberDeclaration, .optional (.rule .memberSpecification)], [.rule .accessSpecifier, .word ":", .optional (.rule .memberSpecification)]]
  | .memberDeclaration => [
      [.optional (.rule .attributeSpecifierSeq), .optional (.rule .declSpecifierSeq), .optional (.rule .memberDeclaratorList), .word ";"],
      [.rule .functionDefinition], [.rule .usingDeclaration], [.rule .usingEnumDeclaration], [.rule .staticAssertDeclaration], [.rule .templateDeclaration],
      [.rule .explicitSpecialization], [.rule .deductionGuide], [.rule .aliasDeclaration], [.rule .opaqueEnumDeclaration], [.rule .emptyDeclaration]]
  | .memberDeclaratorList => [
      [.rule .memberDeclarator], [.rule .memberDeclaratorList, .word ",", .rule .memberDeclarator]]
  | .memberDeclarator => [
      [.rule .declarator, .optional (.rule .virtSpecifierSeq), .optional (.rule .pureSpecifier)], [.rule .declarator, .rule .requiresClause],
      [.rule .declarator, .optional (.rule .braceOrEqualInitializer)],
      [.optional (.rule .identifier), .optional (.rule .attributeSpecifierSeq), .word ":", .rule .constantExpression, .optional (.rule .braceOrEqualInitializer)]]
  | .virtSpecifierSeq => [
      [.rule .virtSpecifier], [.rule .virtSpecifierSeq, .rule .virtSpecifier]]
  | .virtSpecifier => [
      [.word "override"], [.word "final"]]
  | .pureSpecifier => [
      [.word "=", .word "0"]]
  | .conversionFunctionId => [
      [.word "operator", .rule .conversionTypeId]]
  | .conversionTypeId => [
      [.rule .typeSpecifierSeq, .optional (.rule .conversionDeclarator)]]
  | .conversionDeclarator => [
      [.rule .ptrOperator, .optional (.rule .conversionDeclarator)]]
  | .baseClause => [
      [.word ":", .rule .baseSpecifierList]]
  | .baseSpecifierList => [
      [.rule .baseSpecifier, .optional (.word "...")], [.rule .baseSpecifierList, .word ",", .rule .baseSpecifier, .optional (.word "...")]]
  | .baseSpecifier => [
      [.optional (.rule .attributeSpecifierSeq), .rule .classOrDecltype],
      [.optional (.rule .attributeSpecifierSeq), .word "virtual", .optional (.rule .accessSpecifier), .rule .classOrDecltype],
      [.optional (.rule .attributeSpecifierSeq), .rule .accessSpecifier, .optional (.word "virtual"), .rule .classOrDecltype]]
  | .classOrDecltype => [
      [.optional (.rule .nestedNameSpecifier), .rule .typeName], [.rule .nestedNameSpecifier, .word "template", .rule .simpleTemplateId],
      [.rule .decltypeSpecifier]]
  | .accessSpecifier => [
      [.word "private"], [.word "protected"], [.word "public"]]
  | .ctorInitializer => [
      [.word ":", .rule .memInitializerList]]
  | .memInitializerList => [
      [.rule .memInitializer, .optional (.word "...")], [.rule .memInitializerList, .word ",", .rule .memInitializer, .optional (.word "...")]]
  | .memInitializer => [
      [.rule .memInitializerId, .word "(", .optional (.rule .expressionList), .word ")"], [.rule .memInitializerId, .rule .bracedInitList]]
  | .memInitializerId => [
      [.rule .classOrDecltype], [.rule .identifier]]
  | .operatorFunctionId => [
      [.word "operator", .rule .operator]]
  | .operator => [
      [.word "new"], [.word "delete"], [.word "new[]"], [.word "delete[]"], [.word "co_await"], [.word "("], [.word ")"], [.word "["], [.word "]"],
      [.word "->"], [.word "->*"], [.word "~"], [.word "!"], [.word "+"], [.word "-"], [.word "*"], [.word "/"], [.word "%"], [.word "^"], [.word "&"],
      [.word "|"], [.word "="], [.word "+="], [.word "-="], [.word "*="], [.word "/="], [.word "%="], [.word "^="], [.word "&="], [.word "|="], [.word "=="],
      [.word "!="], [.word "<"], [.word ">"], [.word "<="], [.word ">="], [.word "<=>"], [.word "&&"], [.word "||"], [.word "<<"], [.word ">>"], [.word "<<="],
      [.word ">>="], [.word "++"], [.word "--"], [.word ","]]
  | .literalOperatorId => [
      [.word "operator", .rule .stringLiteral, .rule .identifier], [.word "operator", .rule .userDefinedStringLiteral]]
  | .templateDeclaration => [
      [.rule .templateHead, .rule .«declaration»], [.rule .templateHead, .rule .conceptDefinition]]
  | .templateHead => [
      [.word "template", .word "<", .rule .templateParameterList, .word ">", .optional (.rule .requiresClause)]]
  | .templateParameterList => [
      [.rule .templateParameter], [.rule .templateParameterList, .word ",", .rule .templateParameter]]
  | .requiresClause => [
      [.word "requires", .rule .constraintLogicalOrExpression]]
  | .constraintLogicalOrExpression => [
      [.rule .constraintLogicalAndExpression], [.rule .constraintLogicalOrExpression, .word "||", .rule .constraintLogicalAndExpression]]
  | .constraintLogicalAndExpression => [
      [.rule .primaryExpression], [.rule .constraintLogicalAndExpression, .word "&&", .rule .primaryExpression]]
  | .templateParameter => [
      [.rule .typeParameter], [.rule .parameterDeclaration]]
  | .typeParameter => [
      [.rule .typeParameterKey, .optional (.word "..."), .optional (.rule .identifier)],
      [.rule .typeParameterKey, .optional (.rule .identifier), .word "=", .rule .typeId],
      [.rule .typeConstraint, .optional (.word "..."), .optional (.rule .identifier)],
      [.rule .typeConstraint, .optional (.rule .identifier), .word "=", .rule .typeId],
      [.rule .templateHead, .rule .typeParameterKey, .optional (.word "..."), .optional (.rule .identifier)],
      [.rule .templateHead, .rule .typeParameterKey, .optional (.rule .identifier), .word "=", .rule .idExpression]]
  | .typeParameterKey => [
      [.word "class"], [.word "typename"]]
  | .typeConstraint => [
      [.optional (.rule .nestedNameSpecifier), .rule .conceptName],
      [.optional (.rule .nestedNameSpecifier), .rule .conceptName, .word "<", .optional (.rule .templateArgumentList), .word ">"]]
  | .simpleTemplateId => [
      [.rule .templateName, .word "<", .optional (.rule .templateArgumentList), .word ">"]]
  | .templateId => [
      [.rule .simpleTemplateId], [.rule .operatorFunctionId, .word "<", .optional (.rule .templateArgumentList), .word ">"],
      [.rule .literalOperatorId, .word "<", .optional (.rule .templateArgumentList), .word ">"]]
  | .templateName => [
      [.rule .identifier]]
  | .templateArgumentList => [
      [.rule .templateArgument, .optional (.word "...")], [.rule .templateArgumentList, .word ",", .rule .templateArgument, .optional (.word "...")]]
  | .templateArgument => [
      [.rule .constantExpression], [.rule .typeId], [.rule .idExpression]]
  | .constraintExpression => [
      [.rule .logicalOrExpression]]
  | .deductionGuide => [
      [.optional (.rule .explicitSpecifier), .rule .templateName, .word "(", .rule .parameterDeclarationClause, .word ")", .word "->", .rule .simpleTemplateId, .word ";"]]
  | .conceptDefinition => [
      [.word "concept", .rule .conceptName, .optional (.rule .attributeSpecifierSeq), .word "=", .rule .constraintExpression, .word ";"]]
  | .conceptName => [
      [.rule .identifier]]
  | .typenameSpecifier => [
      [.word "typename", .rule .nestedNameSpecifier, .rule .identifier],
      [.word "typename", .rule .nestedNameSpecifier, .word "templateopt", .rule .simpleTemplateId]]
  | .explicitInstantiation => [
      [.optional (.word "extern"), .word "template", .rule .«declaration»]]
  | .explicitSpecialization => [
      [.word "template", .word "<", .word ">", .rule .«declaration»]]
  | .tryBlock => [
      [.word "try", .rule .compoundStatement, .rule .handlerSeq]]
  | .functionTryBlock => [
      [.word "try", .optional (.rule .ctorInitializer), .rule .compoundStatement, .rule .handlerSeq]]
  | .handlerSeq => [
      [.rule .handler, .optional (.rule .handlerSeq)]]
  | .handler => [
      [.word "catch", .word "(", .rule .exceptionDeclaration, .word ")", .rule .compoundStatement]]
  | .exceptionDeclaration => [
      [.optional (.rule .attributeSpecifierSeq), .rule .typeSpecifierSeq, .rule .declarator],
      [.optional (.rule .attributeSpecifierSeq), .rule .typeSpecifierSeq, .optional (.rule .abstractDeclarator)], [.word "..."]]
  | .noexceptSpecifier => [
      [.word "noexcept", .word "(", .rule .constantExpression, .word ")"], [.word "noexcept"]]
  | .preprocessingFile => [
      [.optional (.rule .group)], [.rule .moduleFile]]
  | .moduleFile => [
      [.optional (.rule .ppGlobalModuleFragment), .rule .ppModule, .optional (.rule .group), .optional (.rule .ppPrivateModuleFragment)]]
  | .ppGlobalModuleFragment => [
      [.word "module", .word ";", .rule .newLine, .optional (.rule .group)]]
  | .ppPrivateModuleFragment => [
      [.word "module", .word ":", .word "private", .word ";", .rule .newLine, .optional (.rule .group)]]
  | .group => [
      [.rule .groupPart], [.rule .group, .rule .groupPart]]
  | .groupPart => [
      [.rule .controlLine], [.rule .ifSection], [.rule .textLine], [.word "#", .rule .conditionallySupportedDirective]]
  | .controlLine => [
      [.word "#", .word "include", .rule .ppTokens, .rule .newLine], [.rule .ppImport],
      [.word "#", .word "define", .rule .identifier, .rule .replacementList, .rule .newLine],
      [.word "#", .word "define", .rule .identifier, .rule .lparen, .optional (.rule .identifierList), .word ")", .rule .replacementList, .rule .newLine],
      [.word "#", .word "define", .rule .identifier, .rule .lparen, .word "...", .word ")", .rule .replacementList, .rule .newLine],
      [.word "#", .word "define", .rule .identifier, .rule .lparen, .rule .identifierList, .word ",", .word "...", .word ")", .rule .replacementList, .rule .newLine],
      [.word "#", .word "undef", .rule .identifier, .rule .newLine], [.word "#", .word "line", .rule .ppTokens, .rule .newLine],
      [.word "#", .word "error", .optional (.rule .ppTokens), .rule .newLine], [.word "#", .word "warning", .optional (.rule .ppTokens), .rule .newLine],
      [.word "#", .word "pragma", .optional (.rule .ppTokens), .rule .newLine], [.word "#", .rule .newLine]]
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
  | .textLine => [
      [.optional (.rule .ppTokens), .rule .newLine]]
  | .conditionallySupportedDirective => [
      [.rule .ppTokens, .rule .newLine]]
  | .lparen => [
      [.prose 16]]
  | .identifierList => [
      [.rule .identifier], [.rule .identifierList, .word ",", .rule .identifier]]
  | .replacementList => [
      [.optional (.rule .ppTokens)]]
  | .ppTokens => [
      [.rule .preprocessingToken], [.rule .ppTokens, .rule .preprocessingToken]]
  | .newLine => [
      [.prose 17]]
  | .definedMacroExpression => [
      [.word "defined", .rule .identifier], [.word "defined", .word "(", .rule .identifier, .word ")"]]
  | .hPreprocessingToken => [
      [.prose 18]]
  | .hPpTokens => [
      [.rule .hPreprocessingToken], [.rule .hPpTokens, .rule .hPreprocessingToken]]
  | .headerNameTokens => [
      [.rule .stringLiteral], [.word "<", .rule .hPpTokens, .word ">"]]
  | .hasIncludeExpression => [
      [.word "__has_include", .word "(", .rule .headerName, .word ")"], [.word "__has_include", .word "(", .rule .headerNameTokens, .word ")"]]
  | .hasAttributeExpression => [
      [.word "__has_cpp_attribute", .word "(", .rule .ppTokens, .word ")"]]
  | .ppModule => [
      [.optional (.word "export"), .word "module", .optional (.rule .ppTokens), .word ";", .rule .newLine]]
  | .ppImport => [
      [.optional (.word "export"), .word "import", .rule .headerName, .optional (.rule .ppTokens), .word ";", .rule .newLine],
      [.optional (.word "export"), .word "import", .rule .headerNameTokens, .optional (.rule .ppTokens), .word ";", .rule .newLine],
      [.optional (.word "export"), .word "import", .rule .ppTokens, .word ";", .rule .newLine]]
  | .vaOptReplacement => [
      [.word "__VA_OPT__", .word "(", .optional (.rule .ppTokens), .word ")"]]
  | .stacktraceEntryFormatSpec => [
      [.optional (.rule .fillAndAlign), .optional (.rule .width)]]
  | .replacementField => [
      [.word "{", .optional (.rule .argId), .optional (.rule .formatSpecifier), .word "}"]]
  | .argId => [
      [.word "0"], [.rule .positiveInteger]]
  | .positiveInteger => [
      [.rule .nonzeroDigit], [.rule .positiveInteger, .rule .digit]]
  | .nonnegativeInteger => [
      [.rule .digit], [.rule .nonnegativeInteger, .rule .digit]]
  | .formatSpecifier => [
      [.word ":", .rule .formatSpec]]
  | .formatSpec => [
      [.prose 19]]
  | .stdFormatSpec => [
      [.optional (.rule .fillAndAlign), .optional (.rule .formatStringStdSign), .optional (.word "#"), .optional (.word "0"), .optional (.rule .width), .optional (.rule .precision), .optional (.word "L"), .optional (.rule .type)]]
  | .fillAndAlign => [
      [.optional (.rule .fill), .rule .align]]
  | .fill => [
      [.prose 20]]
  | .align => [
      [.word "<"], [.word ">"], [.word "^"]]
  | .formatStringStdSign => [
      [.word "+"], [.word "-"], [.prose 21]]
  | .width => [
      [.rule .positiveInteger], [.word "{", .optional (.rule .argId), .word "}"]]
  | .precision => [
      [.word ".", .rule .nonnegativeInteger], [.word ".", .word "{", .optional (.rule .argId), .word "}"]]
  | .type => [
      [.word "a"], [.word "A"], [.word "b"], [.word "B"], [.word "c"], [.word "d"], [.word "e"], [.word "E"], [.word "f"], [.word "F"], [.word "g"],
      [.word "G"], [.word "o"], [.word "p"], [.word "s"], [.word "x"], [.word "X"], [.word "?"]]
  | .rangeFormatSpec => [
      [.optional (.rule .rangeFillAndAlign), .optional (.rule .width), .optional (.word "n"), .optional (.rule .rangeType), .optional (.rule .rangeUnderlyingSpec)]]
  | .rangeFillAndAlign => [
      [.optional (.rule .rangeFill), .rule .align]]
  | .rangeFill => [
      [.prose 22, .word "{", .prose 23, .word "}", .prose 24, .word ":"]]
  | .rangeType => [
      [.word "m"], [.word "s"], [.word "?s"]]
  | .rangeUnderlyingSpec => [
      [.word ":", .rule .formatSpec]]
  | .tupleFormatSpec => [
      [.optional (.rule .tupleFillAndAlign), .optional (.rule .width), .optional (.rule .tupleType)]]
  | .tupleFillAndAlign => [
      [.optional (.rule .tupleFill), .rule .align]]
  | .tupleFill => [
      [.prose 25, .word "{", .prose 26, .word "}", .prose 27, .word ":"]]
  | .tupleType => [
      [.word "m"], [.word "n"]]
  | .chronoFormatSpec => [
      [.optional (.rule .fillAndAlign), .optional (.rule .width), .optional (.rule .precision), .optional (.word "L"), .optional (.rule .chronoSpecs)]]
  | .chronoSpecs => [
      [.rule .conversionSpec], [.rule .chronoSpecs, .rule .conversionSpec], [.rule .chronoSpecs, .rule .literalChar]]
  | .literalChar => [
      [.prose 28]]
  | .conversionSpec => [
      [.word "%", .optional (.rule .modifier), .rule .timeFormatType]]
  | .modifier => [
      [.word "E"], [.word "O"]]
  | .timeFormatType => [
      [.word "a"], [.word "A"], [.word "b"], [.word "B"], [.word "c"], [.word "C"], [.word "d"], [.word "D"], [.word "e"], [.word "F"], [.word "g"],
      [.word "G"], [.word "h"], [.word "H"], [.word "I"], [.word "j"], [.word "m"], [.word "M"], [.word "n"], [.word "p"], [.word "q"], [.word "Q"],
      [.word "r"], [.word "R"], [.word "S"], [.word "t"], [.word "T"], [.word "u"], [.word "U"], [.word "V"], [.word "w"], [.word "W"], [.word "x"],
      [.word "X"], [.word "y"], [.word "Y"], [.word "z"], [.word "Z"], [.word "%"]]
  | .intval => [
      [.optional (.rule .sign), .rule .units]]
  | .units => [
      [.rule .digits], [.rule .digits, .rule .thousandsSep, .rule .units]]
  | .digits => [
      [.rule .digit, .optional (.rule .digits)]]
  | .floatval => [
      [.optional (.rule .sign), .rule .units, .optional (.rule .fractional), .optional (.rule .exponent)],
      [.optional (.rule .sign), .rule .decimalPoint, .rule .digits, .optional (.rule .exponent)]]
  | .fractional => [
      [.rule .decimalPoint, .optional (.rule .digits)]]
  | .exponent => [
      [.rule .e, .optional (.rule .sign), .rule .digits]]
  | .e => [
      [.word "e"], [.word "E"]]
  | .value => [
      [.rule .units, .optional (.rule .fractional)], [.rule .decimalPoint, .rule .localeMoneypunctGeneralDigits]]
  | .localeMoneypunctGeneralValue => [
      [.rule .units]]
  | .localeMoneypunctGeneralDigits => [
      [.rule .adigit, .optional (.rule .localeMoneypunctGeneralDigits)]]
  | .pathname => [
      [.optional (.rule .rootName), .optional (.rule .rootDirectory), .rule .relativePath]]
  | .rootName => [
      [.prose 29], [.prose 30]]
  | .rootDirectory => [
      [.rule .directorySeparator]]
  | .relativePath => [
      [.rule .filename], [.rule .filename, .rule .directorySeparator, .rule .relativePath], [.prose 31]]
  | .filename => [
      [.prose 32]]
  | .directorySeparator => [
      [.rule .preferredSeparator, .optional (.rule .directorySeparator)], [.rule .fallbackSeparator, .optional (.rule .directorySeparator)]]
  | .preferredSeparator => [
      [.prose 33]]
  | .fallbackSeparator => [
      [.prose 34]]
  | .classAtom => [
      [.word "-"], [.rule .classAtomNoDash], [.rule .classAtomExClass], [.rule .classAtomCollatingElement], [.rule .classAtomEquivalence]]
  | .identityEscape => [
      [.rule .sourceCharacter, .prose 35, .word "c"]]
  | .classAtomExClass => [
      [.word "[:", .rule .reGrammarClassName, .word ":]"]]
  | .classAtomCollatingElement => [
      [.word "[.", .rule .reGrammarClassName, .word ".]"]]
  | .classAtomEquivalence => [
      [.word "[=", .rule .reGrammarClassName, .word "=]"]]
  | .reGrammarClassName => [
      [.rule .classNameCharacter], [.rule .classNameCharacter, .rule .reGrammarClassName]]
  | .classNameCharacter => [
      [.rule .sourceCharacter, .prose 36, .word ".", .prose 37, .word "=", .prose 38, .word ":"]]
  | .threadIdFormatSpec => [
      [.optional (.rule .fillAndAlign), .optional (.rule .width)]]
  | .importKeyword => [
      ]
  | .moduleKeyword => [
      ]
  | .exportKeyword => [
      ]
  | .thousandsSep => [
      ]
  | .decimalPoint => [
      ]
  | .adigit => [
      ]
  | .classAtomNoDash => [
      ]
  | .sourceCharacter => [
      ]

/-- All of them. -/
def all : List Rule := [
  .nChar, .nCharSequence, .namedUniversalCharacter, .hexQuad, .simpleHexadecimalDigitSequence, .universalCharacterName, .preprocessingToken, .token,
  .headerName, .hCharSequence, .hChar, .qCharSequence, .qChar, .ppNumber, .identifier, .identifierStart, .identifierContinue, .nondigit, .digit, .keyword,
  .preprocessingOpOrPunc, .preprocessingOperator, .operatorOrPunctuator, .literal, .integerLiteral, .binaryLiteral, .octalLiteral, .decimalLiteral,
  .hexadecimalLiteral, .binaryDigit, .octalDigit, .nonzeroDigit, .hexadecimalPrefix, .hexadecimalDigitSequence, .hexadecimalDigit, .integerSuffix,
  .unsignedSuffix, .longSuffix, .longLongSuffix, .sizeSuffix, .characterLiteral, .encodingPrefix, .cCharSequence, .cChar, .basicCChar, .escapeSequence,
  .simpleEscapeSequence, .simpleEscapeSequenceChar, .numericEscapeSequence, .simpleOctalDigitSequence, .octalEscapeSequence, .hexadecimalEscapeSequence,
  .conditionalEscapeSequence, .conditionalEscapeSequenceChar, .floatingPointLiteral, .decimalFloatingPointLiteral, .hexadecimalFloatingPointLiteral,
  .fractionalConstant, .hexadecimalFractionalConstant, .exponentPart, .binaryExponentPart, .sign, .digitSequence, .floatingPointSuffix, .stringLiteral,
  .sCharSequence, .sChar, .basicSChar, .rawString, .rCharSequence, .rChar, .dCharSequence, .dChar, .booleanLiteral, .pointerLiteral, .userDefinedLiteral,
  .userDefinedIntegerLiteral, .userDefinedFloatingPointLiteral, .userDefinedStringLiteral, .userDefinedCharacterLiteral, .udSuffix, .translationUnit,
  .primaryExpression, .idExpression, .unqualifiedId, .qualifiedId, .nestedNameSpecifier, .lambdaExpression, .lambdaIntroducer, .lambdaDeclarator,
  .lambdaSpecifier, .lambdaSpecifierSeq, .lambdaCapture, .captureDefault, .captureList, .capture, .simpleCapture, .initCapture, .foldExpression, .foldOperator,
  .requiresExpression, .requirementParameterList, .requirementBody, .requirementSeq, .requirement, .simpleRequirement, .typeRequirement, .compoundRequirement,
  .returnTypeRequirement, .nestedRequirement, .postfixExpression, .expressionList, .unaryExpression, .unaryOperator, .awaitExpression, .noexceptExpression,
  .newExpression, .newPlacement, .newTypeId, .newDeclarator, .noptrNewDeclarator, .newInitializer, .deleteExpression, .castExpression, .pmExpression,
  .multiplicativeExpression, .additiveExpression, .shiftExpression, .compareExpression, .relationalExpression, .equalityExpression, .andExpression,
  .exclusiveOrExpression, .inclusiveOrExpression, .logicalAndExpression, .logicalOrExpression, .conditionalExpression, .yieldExpression, .throwExpression,
  .assignmentExpression, .assignmentOperator, .expression, .constantExpression, .statement, .initStatement, .condition, .label, .labeledStatement,
  .expressionStatement, .compoundStatement, .statementSeq, .labelSeq, .selectionStatement, .iterationStatement, .forRangeDeclaration, .forRangeInitializer,
  .jumpStatement, .coroutineReturnStatement, .declarationStatement, .declarationSeq, .«declaration», .nameDeclaration, .specialDeclaration, .blockDeclaration,
  .nodeclspecFunctionDeclaration, .aliasDeclaration, .simpleDeclaration, .staticAssertDeclaration, .emptyDeclaration, .attributeDeclaration, .declSpecifier,
  .declSpecifierSeq, .storageClassSpecifier, .functionSpecifier, .explicitSpecifier, .typedefName, .typeSpecifier, .typeSpecifierSeq, .definingTypeSpecifier,
  .definingTypeSpecifierSeq, .simpleTypeSpecifier, .typeName, .elaboratedTypeSpecifier, .decltypeSpecifier, .placeholderTypeSpecifier, .initDeclaratorList,
  .initDeclarator, .declarator, .ptrDeclarator, .noptrDeclarator, .parametersAndQualifiers, .trailingReturnType, .ptrOperator, .cvQualifierSeq, .cvQualifier,
  .refQualifier, .declaratorId, .typeId, .definingTypeId, .abstractDeclarator, .ptrAbstractDeclarator, .noptrAbstractDeclarator, .abstractPackDeclarator,
  .noptrAbstractPackDeclarator, .parameterDeclarationClause, .parameterDeclarationList, .parameterDeclaration, .initializer, .braceOrEqualInitializer,
  .initializerClause, .bracedInitList, .initializerList, .designatedInitializerList, .designatedInitializerClause, .designator, .exprOrBracedInitList,
  .functionDefinition, .functionBody, .enumName, .enumSpecifier, .enumHead, .enumHeadName, .opaqueEnumDeclaration, .enumKey, .enumBase, .enumeratorList,
  .enumeratorDefinition, .enumerator, .usingEnumDeclaration, .usingEnumDeclarator, .namespaceName, .namespaceDefinition, .namedNamespaceDefinition,
  .unnamedNamespaceDefinition, .nestedNamespaceDefinition, .enclosingNamespaceSpecifier, .namespaceBody, .namespaceAlias, .namespaceAliasDefinition,
  .qualifiedNamespaceSpecifier, .usingDirective, .usingDeclaration, .usingDeclaratorList, .usingDeclarator, .asmDeclaration, .linkageSpecification,
  .attributeSpecifierSeq, .attributeSpecifier, .alignmentSpecifier, .attributeUsingPrefix, .attributeList, .«attribute», .attributeToken, .attributeScopedToken,
  .attributeNamespace, .attributeArgumentClause, .balancedTokenSeq, .balancedToken, .moduleDeclaration, .moduleName, .modulePartition, .moduleNameQualifier,
  .exportDeclaration, .moduleImportDeclaration, .globalModuleFragment, .privateModuleFragment, .className, .classSpecifier, .classHead, .classHeadName,
  .classVirtSpecifier, .classKey, .memberSpecification, .memberDeclaration, .memberDeclaratorList, .memberDeclarator, .virtSpecifierSeq, .virtSpecifier,
  .pureSpecifier, .conversionFunctionId, .conversionTypeId, .conversionDeclarator, .baseClause, .baseSpecifierList, .baseSpecifier, .classOrDecltype,
  .accessSpecifier, .ctorInitializer, .memInitializerList, .memInitializer, .memInitializerId, .operatorFunctionId, .operator, .literalOperatorId,
  .templateDeclaration, .templateHead, .templateParameterList, .requiresClause, .constraintLogicalOrExpression, .constraintLogicalAndExpression,
  .templateParameter, .typeParameter, .typeParameterKey, .typeConstraint, .simpleTemplateId, .templateId, .templateName, .templateArgumentList,
  .templateArgument, .constraintExpression, .deductionGuide, .conceptDefinition, .conceptName, .typenameSpecifier, .explicitInstantiation,
  .explicitSpecialization, .tryBlock, .functionTryBlock, .handlerSeq, .handler, .exceptionDeclaration, .noexceptSpecifier, .preprocessingFile, .moduleFile,
  .ppGlobalModuleFragment, .ppPrivateModuleFragment, .group, .groupPart, .controlLine, .ifSection, .ifGroup, .elifGroups, .elifGroup, .elseGroup, .endifLine,
  .textLine, .conditionallySupportedDirective, .lparen, .identifierList, .replacementList, .ppTokens, .newLine, .definedMacroExpression, .hPreprocessingToken,
  .hPpTokens, .headerNameTokens, .hasIncludeExpression, .hasAttributeExpression, .ppModule, .ppImport, .vaOptReplacement, .stacktraceEntryFormatSpec,
  .replacementField, .argId, .positiveInteger, .nonnegativeInteger, .formatSpecifier, .formatSpec, .stdFormatSpec, .fillAndAlign, .fill, .align,
  .formatStringStdSign, .width, .precision, .type, .rangeFormatSpec, .rangeFillAndAlign, .rangeFill, .rangeType, .rangeUnderlyingSpec, .tupleFormatSpec,
  .tupleFillAndAlign, .tupleFill, .tupleType, .chronoFormatSpec, .chronoSpecs, .literalChar, .conversionSpec, .modifier, .timeFormatType, .intval, .units,
  .digits, .floatval, .fractional, .exponent, .e, .value, .localeMoneypunctGeneralValue, .localeMoneypunctGeneralDigits, .pathname, .rootName, .rootDirectory,
  .relativePath, .filename, .directorySeparator, .preferredSeparator, .fallbackSeparator, .classAtom, .identityEscape, .classAtomExClass,
  .classAtomCollatingElement, .classAtomEquivalence, .reGrammarClassName, .classNameCharacter, .threadIdFormatSpec, .importKeyword, .moduleKeyword,
  .exportKeyword, .thousandsSep, .decimalPoint, .adigit, .classAtomNoDash, .sourceCharacter]

end Rule

end IsoCpp.Grammar
