/- Written by `rust-texts gen`, and edited by nobody. -/
import Rust.Grammar.Notation

/-!
# The grammar of the FLS

The 526 productions of the FLS, each as it stands there, with the rule or the section that it is in and its term below.
-/

namespace Rust.Grammar.Fls

open Expr

/-- The names of the productions. -/
inductive Name where
  -- associated-items
  | AssociatedItem
  | AssociatedItemWithVisibility
  -- attributes
  | InnerAttributeOrDoc
  | InnerAttribute
  | OuterAttributeOrDoc
  | OuterAttribute
  | AttributeContent
  | AttributeInput
  | AttributeContentList
  | InnerBuiltinAttribute
  | OuterBuiltinAttribute
  | BuiltinAttributeContent
  | ColdContent
  | InlineContent
  | InlineHint
  | NoBuiltinsContent
  | TargetFeatureContent
  | FeatureList
  | TrackCallerContent
  | NakedContent
  | CfgContent
  | ConfigurationPredicate
  | ConfigurationOption
  | ConfigurationOptionName
  | ConfigurationOptionValue
  | ConfigurationPredicateAll
  | ConfigurationPredicateAny
  | ConfigurationPredicateNot
  | ConfigurationPredicateList
  | CfgAttrContent
  | AutomaticallyDerivedContent
  | DeriveContent
  | DocContent
  | DocInput
  | CrateNameContent
  | CrateTypeContent
  | CrateType
  | ExportNameContent
  | LinkContent
  | LinkOption
  | NativeLibraryName
  | NativeLibraryNameWithKind
  | WebAssemblyModuleName
  | NativeLibraryKind
  | NativeLibraryKindType
  | LinkNameContent
  | LinkOrdinalContent
  | LinkSectionContent
  | NoLinkContent
  | NoMainContent
  | NoMangleContent
  | ReprContent
  | RepresentationList
  | Representation
  | RepresentationKind
  | Alignment
  | PrimitiveRepresentation
  | AlignmentDecrease
  | AlignmentIncrease
  | AlignmentValue
  | UnsafeContent
  | UsedContent
  | RecursionLimitContent
  | TypeLengthLimitContent
  | CollapseDebuginfoContent
  | CollapseDebuginfoKind
  | MacroExportContent
  | MacroUseContent
  | ImportedMacroList
  | ProcMacroContent
  | ProcMacroAttributeContent
  | ProcMacroDeriveContent
  | DeriveName
  | HelperAttributeList
  | PathContent
  | NoImplicitPreludeContent
  | NoStdContent
  | GlobalAllocatorContent
  | PanicHandlerContent
  | WindowsSubsystemContent
  | SubsystemKind
  | IgnoreContent
  | IgnoreReason
  | ShouldPanicContent
  | ExpectedPanicMessage
  | TestContent
  | NonExhaustiveContent
  -- entities-and-resolution
  | Name
  | VisibilityModifier
  | CratePublicModifier
  | SelfPublicModifier
  | SimplePathPublicModifier
  | SimplePublicModifier
  | SuperPublicModifier
  | SimplePath
  | SimplePathSegment
  | SimplePathList
  | QualifiedType
  | QualifyingTrait
  | UnqualifiedPathExpression
  | PathExpressionSegment
  | PathSegment
  | QualifiedPathExpression
  | TypePath
  | TypePathSegment
  | QualifiedFnTrait
  | QualifiedTypePath
  | UseImport
  | UseImportContent
  | GlobImport
  | NestingImport
  | SimpleImport
  | CommonPathPrefix
  | UseImportContentList
  -- expressions
  | Expression
  | ExpressionWithBlock
  | ExpressionWithoutBlock
  | ExpressionList
  | Operand
  | LeftOperand
  | RightOperand
  | LiteralExpression
  | PathExpression
  | BlockExpression
  | StatementList
  | AsyncBlockExpression
  | ConstBlockExpression
  | NamedBlockExpression
  | UnsafeBlockExpression
  | OperatorExpression
  | BorrowExpression
  | RawBorrowExpression
  | DereferenceExpression
  | ErrorPropagationExpression
  | NegationExpression
  | NegationOperator
  | BitwiseNegationOperator
  | SignNegationOperator
  | ArithmeticExpression
  | AdditionExpression
  | DivisionExpression
  | MultiplicationExpression
  | RemainderExpression
  | SubtractionExpression
  | BitExpression
  | BitAndExpression
  | BitOrExpression
  | BitXorExpression
  | ShiftLeftExpression
  | ShiftRightExpression
  | ComparisonExpression
  | EqualsExpression
  | GreaterThanExpression
  | GreaterThanOrEqualsExpression
  | LessThanExpression
  | LessThanOrEqualsExpression
  | NotEqualsExpression
  | LazyBooleanExpression
  | LazyAndExpression
  | LazyOrExpression
  | TypeCastExpression
  | AssignmentExpression
  | AssigneeOperand
  | ValueOperand
  | CompoundAssignmentExpression
  | AdditionAssignmentExpression
  | BitAndAssignmentExpression
  | BitOrAssignmentExpression
  | BitXorAssignmentExpression
  | DivisionAssignmentExpression
  | MultiplicationAssignmentExpression
  | RemainderAssignmentExpression
  | ShiftLeftAssignmentExpression
  | ShiftRightAssignmentExpression
  | SubtractionAssignmentExpression
  | AssignedOperand
  | ModifyingOperand
  | UnderscoreExpression
  | ParenthesizedExpression
  | ArrayExpression
  | ArrayElementExpression
  | ArrayElementConstructor
  | ArrayRepetitionConstructor
  | RepeatOperand
  | SizeOperand
  | IndexExpression
  | IndexedOperand
  | IndexingOperand
  | TupleExpression
  | TupleInitializerList
  | StructExpression
  | Constructee
  | StructExpressionContent
  | BaseInitializer
  | FieldInitializerList
  | FieldInitializer
  | IndexedInitializer
  | NamedInitializer
  | ShorthandInitializer
  | CallExpression
  | CallOperand
  | ArgumentOperandList
  | MethodCallExpression
  | ReceiverOperand
  | MethodOperand
  | FieldAccessExpression
  | ContainerOperand
  | FieldSelector
  | IndexedFieldSelector
  | NamedFieldSelector
  | ClosureExpression
  | ClosureBody
  | ClosureBodyWithReturnType
  | ReturnTypeWithoutBounds
  | ClosureParameterList
  | ClosureParameter
  | LoopExpression
  | Label
  | LoopContent
  | LoopBody
  | ForLoopExpression
  | InfiniteLoopExpression
  | WhileLoopExpression
  | IterationExpression
  | WhileLetLoopExpression
  | LabelIndication
  | BreakExpression
  | ContinueExpression
  | RangeExpression
  | RangeFromExpression
  | RangeFromToExpression
  | RangeFullExpression
  | RangeInclusiveExpression
  | RangeToExpression
  | RangeToInclusiveExpression
  | RangeExpressionLowBound
  | RangeExpressionHighBound
  | IfExpression
  | ElseExpression
  | IfLetExpression
  | MatchExpression
  | MatchArmList
  | IntermediateMatchArm
  | FinalMatchArm
  | MatchArmMatcher
  | MatchArmGuard
  | MatchArmGuardConditions
  | MatchArmGuardChain
  | MatchArmGuardCondition
  | MatchArmGuardLetPattern
  | MatchArmGuardOperand
  | ReturnExpression
  | AwaitExpression
  | FutureOperand
  -- ffi
  | AbiSpecification
  | AbiKind
  | ExternalBlock
  | ExternItem
  | ExternalItemWithVisibility
  -- functions
  | FunctionDeclaration
  | FunctionQualifierList
  | FunctionParameterList
  | FunctionParameter
  | FunctionParameterCore
  | ReturnType
  | FunctionBody
  | SelfParameter
  | ShorthandSelf
  | TypedSelf
  | VariadicPart
  -- generics
  | GenericParameterList
  | GenericParameter
  | ConstantParameter
  | ConstantParameterInitializer
  | LifetimeParameter
  | TypeParameter
  | TypeParameterInitializer
  | WhereClause
  | WhereClausePredicateList
  | WhereClausePredicate
  | LifetimeBoundPredicate
  | TypeBoundPredicate
  | GenericArgumentList
  | GenericArgument
  | BindingArgument
  | BindingBoundArgument
  | ConstantArgument
  | LifetimeArgument
  | TypeArgument
  -- implementations
  | Implementation
  | InherentImplementation
  | TraitImplementation
  | ImplementingType
  | ImplementedTrait
  | ImplementationBody
  -- inline-assembly
  | RegisterName
  | ExplicitRegisterName
  | RegisterClassName
  | RegisterArgument
  | DirectionModifier
  | RegisterExpression
  | InputOutputRegisterExpression
  | InputRegisterExpression
  | OutputRegisterExpression
  | SimpleRegisterExpression
  | ConstRegisterExpression
  | SymPathExpression
  | AssemblyCodeBlock
  | AssemblyTemplate
  | AssemblyInstruction
  | AbiClobber
  | AbiKindList
  | AssemblyOption
  | OptionList
  | Option
  | AsmArguments
  | GlobalAsmArguments
  | AssemblyAttributeRegisterArgument
  | AssemblyAttributeAbiClobber
  | AssemblyAttributeAssemblyOption
  | LabelBlock
  -- items
  | Item
  | ItemWithVisibility
  | MacroItem
  | ItemSafety
  -- lexical-elements
  | LexicalElement
  | Punctuation
  | Delimiter
  | Identifier
  | IdentifierList
  | NonKeywordIdentifier
  | RawIdentifier
  | PureIdentifier
  | IdentifierOrUnderscore
  | Renaming
  | Literal
  | ByteLiteral
  | ByteContent
  | ByteEscape
  | ByteStringLiteral
  | SimpleByteStringLiteral
  | SimpleByteStringContent
  | RawByteStringLiteral
  | RawByteStringContent
  | NestedRawByteStringContent
  | CStringLiteral
  | SimpleCStringLiteral
  | SimpleCStringContent
  | RawCStringLiteral
  | RawCStringContent
  | NestedRawCStringContent
  | NumericLiteral
  | IntegerLiteral
  | IntegerContent
  | BinaryLiteral
  | BinaryDigitOrUnderscore
  | BinaryDigit
  | DecimalLiteral
  | DecimalDigitOrUnderscore
  | DecimalDigit
  | HexadecimalLiteral
  | HexadecimalDigitOrUnderscore
  | HexadecimalDigit
  | OctalLiteral
  | OctalDigitOrUnderscore
  | OctalDigit
  | IntegerSuffix
  | SignedIntegerSuffix
  | UnsignedIntegerSuffix
  | FloatLiteral
  | FloatExponent
  | ExponentLetter
  | ExponentSign
  | ExponentMagnitude
  | FloatSuffix
  | CharacterLiteral
  | CharacterContent
  | AsciiEscape
  | StringLiteral
  | SimpleStringLiteral
  | SimpleStringContent
  | RawStringLiteral
  | RawStringContent
  | NestedRawStringContent
  | BooleanLiteral
  | Comment
  | BlockCommentOrDoc
  | LineCommentOrDoc
  | LineComment
  | BlockComment
  | InnerBlockDoc
  | InnerLineDoc
  | OuterBlockDoc
  | OuterLineDoc
  | Keyword
  | StrictKeyword
  | ReservedKeyword
  | WeakKeyword
  -- macros
  | MacroRulesDeclaration
  | MacroRulesDefinition
  | MacroRuleList
  | MacroRule
  | MacroMatcher
  | MacroTranscriber
  | MacroMatch
  | MacroMetavariableMatch
  | MacroMetavariable
  | MacroFragmentSpecifier
  | MacroMetavariableIndication
  | MacroRepetitionMatch
  | MacroRepetitionMatchContent
  | MacroRepetitionTranscriber
  | MacroRepetitionOperator
  | MacroInvocation
  | DelimitedTokenTree
  | TokenTree
  | TerminatedMacroInvocation
  -- patterns
  | Pattern
  | PatternList
  | PatternWithoutAlternation
  | PatternWithoutRange
  | IdentifierPattern
  | BoundPattern
  | LiteralPattern
  | ParenthesizedPattern
  | PathPattern
  | RangePattern
  | HalfOpenRangePattern
  | InclusiveRangePattern
  | ExclusiveRangePattern
  | ObsoleteRangePattern
  | RangePatternLowBound
  | RangePatternHighBound
  | RangePatternBound
  | ReferencePattern
  | RestPattern
  | SlicePattern
  | StructPattern
  | Deconstructee
  | RecordStructPattern
  | RecordStructPatternContent
  | RecordStructRestPattern
  | FieldDeconstructorList
  | FieldDeconstructor
  | IndexedDeconstructor
  | NamedDeconstructor
  | ShorthandDeconstructor
  | FieldIndex
  | TupleStructPattern
  | TuplePattern
  | UnderscorePattern
  | Binding
  -- program-structure-and-compilation
  | SourceFile
  | ZeroWidthNoBreakSpace
  | Shebang
  | NewLine
  | ModuleDeclaration
  | ModuleSpecification
  | InlineModuleSpecification
  | OutlineModuleSpecification
  | ExternalCrateImport
  | CrateIndication
  -- statements
  | Statement
  | LetStatement
  | LetInitializer
  | ExpressionStatement
  -- types-and-traits
  | TypeSpecification
  | TypeSpecificationList
  | TypeSpecificationWithoutBounds
  | TypeAscription
  | ArrayTypeSpecification
  | ElementType
  | SliceTypeSpecification
  | TupleTypeSpecification
  | TupleFieldList
  | TupleField
  | EnumDeclaration
  | EnumVariantList
  | EnumVariant
  | EnumVariantKind
  | DiscriminantInitializer
  | StructDeclaration
  | RecordStructDeclaration
  | RecordStructFieldList
  | RecordStructField
  | TupleStructDeclaration
  | TupleStructFieldList
  | TupleStructField
  | UnitStructDeclaration
  | UnionDeclaration
  | RawPointerTypeSpecification
  | ReferenceTypeSpecification
  | FunctionPointerTypeSpecification
  | FunctionPointerTypeQualifierList
  | FunctionPointerTypeParameterList
  | FunctionPointerTypeParameter
  | FunctionPointerTypeParameterCore
  | ImplTraitTypeSpecification
  | ImplTraitTypeSpecificationOneBound
  | UseCaptures
  | UseCapturesGenericArgs
  | UseCapturesGenericArg
  | TraitObjectTypeSpecification
  | TraitObjectTypeSpecificationOneBound
  | InferredType
  | NeverType
  | ParenthesizedTypeSpecification
  | TypeAliasDeclaration
  | InitializationType
  | TraitDeclaration
  | SupertraitList
  | TraitBody
  | TypeBoundList
  | TypeBound
  | LifetimeIndication
  | LifetimeIndicationList
  | ParenthesizedTraitBound
  | TraitBound
  | ForGenericParameterList
  | Lifetime
  | AttributedLifetime
  | AttributedLifetimeList
  -- values
  | ConstantDeclaration
  | ConstantInitializer
  | StaticDeclaration
  | StaticInitializer
  -- What is said in words.
  | Feature
  | SubjectExpression
  | SubjectLetExpression
  | MatchArmGuardConditionOperand
  | MatchArmGuardScrutinee
  | AsciiCharacter
  | RawIdentifierKeyword
  | XID_Start
  | XID_Continue
  | ByteCharacter
  | SimpleByteStringCharacter
  | CharacterLiteralCharacter
  | UnicodeEscape
  | SimpleStringCharacter
  | StringContinuation
  | MacroMatchToken
  | MacroRepetitionSeparator
  | NonDelimitedToken
  deriving DecidableEq, Repr

/-- What each production says. -/
def rule : Name → Expr Name
  -- associated-items.syntax:
  -- AssociatedItem ::=
  --     OuterAttributeOrDoc* (AssociatedItemWithVisibility | TerminatedMacroInvocation)
  | .AssociatedItem =>
    seq [any (name .OuterAttributeOrDoc), choice [name .AssociatedItemWithVisibility, name .TerminatedMacroInvocation]]
  -- associated-items.syntax:
  -- AssociatedItemWithVisibility ::=
  --     VisibilityModifier? (
  --         ConstantDeclaration
  --       | FunctionDeclaration
  --       | TypeAliasDeclaration
  --     )
  | .AssociatedItemWithVisibility =>
    seq [optional (name .VisibilityModifier), choice [name .ConstantDeclaration, name .FunctionDeclaration, name .TypeAliasDeclaration]]
  -- attributes.syntax:
  -- InnerAttributeOrDoc ::=
  --     InnerAttribute
  --   | InnerBuiltinAttribute
  --   | InnerBlockDoc
  --   | InnerLineDoc
  | .InnerAttributeOrDoc =>
    choice [name .InnerAttribute, name .InnerBuiltinAttribute, name .InnerBlockDoc, name .InnerLineDoc]
  -- attributes.syntax:
  -- InnerAttribute ::=
  --     $$#![$$ AttributeContent $$]$$
  | .InnerAttribute =>
    seq [text "#![", name .AttributeContent, text "]"]
  -- attributes.syntax:
  -- OuterAttributeOrDoc ::=
  --     OuterAttribute
  --   | OuterBuiltinAttribute
  --   | OuterBlockDoc
  --   | OuterLineDoc
  | .OuterAttributeOrDoc =>
    choice [name .OuterAttribute, name .OuterBuiltinAttribute, name .OuterBlockDoc, name .OuterLineDoc]
  -- attributes.syntax:
  -- OuterAttribute ::=
  --     $$#[$$ AttributeContent $$]$$
  | .OuterAttribute =>
    seq [text "#[", name .AttributeContent, text "]"]
  -- attributes.syntax:
  -- AttributeContent ::=
  --     SimplePath AttributeInput?
  | .AttributeContent =>
    seq [name .SimplePath, optional (name .AttributeInput)]
  -- attributes.syntax:
  -- AttributeInput ::=
  --     $$($$ TokenTree* $$)$$
  --   | $$=$$ Expression
  | .AttributeInput =>
    choice [seq [text "(", any (name .TokenTree), text ")"], seq [text "=", name .Expression]]
  -- attributes.syntax:
  -- AttributeContentList ::=
  --     AttributeContent ($$,$$ AttributeContent)* $$,$$?
  | .AttributeContentList =>
    seq [name .AttributeContent, any (seq [text ",", name .AttributeContent]), optional (text ",")]
  -- attributes.fls_ahmnqhm8anlb.syntax:
  -- InnerBuiltinAttribute ::=
  --     $$#![$$ BuiltinAttributeContent $$]$$
  | .InnerBuiltinAttribute =>
    seq [text "#![", name .BuiltinAttributeContent, text "]"]
  -- attributes.fls_ahmnqhm8anlb.syntax:
  -- OuterBuiltinAttribute ::=
  --     $$#[$$ BuiltinAttributeContent $$]$$
  | .OuterBuiltinAttribute =>
    seq [text "#[", name .BuiltinAttributeContent, text "]"]
  -- attributes.fls_ahmnqhm8anlb.syntax:
  -- BuiltinAttributeContent ::=
  --     AutomaticallyDerivedContent
  --   | CfgAttrContent
  --   | CfgContent
  --   | CollapseDebuginfoContent
  --   | ColdContent
  --   | CrateNameContent
  --   | CrateTypeContent
  --   | DeriveContent
  --   | DocContent
  --   | ExportNameContent
  --   | GlobalAllocatorContent
  --   | InlineContent
  --   | IgnoreContent
  --   | LinkContent
  --   | LinkNameContent
  --   | LinkSectionContent
  --   | LinkOrdinalContent
  --   | MacroExportContent
  --   | MacroUseContent
  --   | NakedContent
  --   | NoBuiltinsContent
  --   | NoImplicitPreludeContent
  --   | NoLinkContent
  --   | NoMainContent
  --   | NoMangleContent
  --   | NonExhaustiveContent
  --   | NoStdContent
  --   | PanicHandlerContent
  --   | PathContent
  --   | ProcMacroAttributeContent
  --   | ProcMacroContent
  --   | ProcMacroDeriveContent
  --   | RecursionLimitContent
  --   | ReprContent
  --   | ShouldPanicContent
  --   | TargetFeatureContent
  --   | TestContent
  --   | TrackCallerContent
  --   | TypeLengthLimitContent
  --   | UnsafeContent
  --   | UsedContent
  --   | WindowsSubsystemContent
  | .BuiltinAttributeContent =>
    choice [name .AutomaticallyDerivedContent, name .CfgAttrContent, name .CfgContent, name .CollapseDebuginfoContent, name .ColdContent, name .CrateNameContent, name .CrateTypeContent, name .DeriveContent, name .DocContent, name .ExportNameContent, name .GlobalAllocatorContent, name .InlineContent, name .IgnoreContent, name .LinkContent, name .LinkNameContent, name .LinkSectionContent, name .LinkOrdinalContent, name .MacroExportContent, name .MacroUseContent, name .NakedContent, name .NoBuiltinsContent, name .NoImplicitPreludeContent, name .NoLinkContent, name .NoMainContent, name .NoMangleContent, name .NonExhaustiveContent, name .NoStdContent, name .PanicHandlerContent, name .PathContent, name .ProcMacroAttributeContent, name .ProcMacroContent, name .ProcMacroDeriveContent, name .RecursionLimitContent, name .ReprContent, name .ShouldPanicContent, name .TargetFeatureContent, name .TestContent, name .TrackCallerContent, name .TypeLengthLimitContent, name .UnsafeContent, name .UsedContent, name .WindowsSubsystemContent]
  -- attributes.fls_kpwbpp5hc00s.syntax:
  -- ColdContent ::=
  --     $$cold$$
  | .ColdContent =>
    text "cold"
  -- attributes.fls_ypio6boj3pwf.syntax:
  -- InlineContent ::=
  --     $$inline$$ InlineHint?
  | .InlineContent =>
    seq [text "inline", optional (name .InlineHint)]
  -- attributes.fls_ypio6boj3pwf.syntax:
  -- InlineHint ::=
  --     $$($$ ($$always$$ | $$never$$) $$)$$
  | .InlineHint =>
    seq [text "(", choice [text "always", text "never"], text ")"]
  -- attributes.fls_zakwockktml8.syntax:
  -- NoBuiltinsContent ::=
  --     $$no_builtins$$
  | .NoBuiltinsContent =>
    text "no_builtins"
  -- attributes.fls_spdmit5fy7el.syntax:
  -- TargetFeatureContent ::=
  --     $$target_feature$$ $$($$ $$enable$$ $$=$$ $$"$$ FeatureList $$"$$ $$)$$
  | .TargetFeatureContent =>
    seq [text "target_feature", text "(", text "enable", text "=", text "\"", name .FeatureList, text "\"", text ")"]
  -- attributes.fls_spdmit5fy7el.syntax:
  -- FeatureList ::=
  --     Feature ($$,$$ Feature)*
  | .FeatureList =>
    seq [name .Feature, any (seq [text ",", name .Feature])]
  -- attributes.fls_6qj249hphj1s.syntax:
  -- TrackCallerContent ::=
  --     $$track_caller$$
  | .TrackCallerContent =>
    text "track_caller"
  -- attributes.fls_Sd6rUmpEb355.syntax:
  -- NakedContent ::=
  --     $$naked$$
  | .NakedContent =>
    text "naked"
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- CfgContent ::=
  --     $$cfg$$ $$($$ ConfigurationPredicate $$)$$
  | .CfgContent =>
    seq [text "cfg", text "(", name .ConfigurationPredicate, text ")"]
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationPredicate ::=
  --     ConfigurationOption
  --   | ConfigurationPredicateAll
  --   | ConfigurationPredicateAny
  --   | ConfigurationPredicateNot
  --   | $$true$$
  --   | $$false$$
  | .ConfigurationPredicate =>
    choice [name .ConfigurationOption, name .ConfigurationPredicateAll, name .ConfigurationPredicateAny, name .ConfigurationPredicateNot, text "true", text "false"]
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationOption ::=
  --     ConfigurationOptionName ConfigurationOptionValue?
  | .ConfigurationOption =>
    seq [name .ConfigurationOptionName, optional (name .ConfigurationOptionValue)]
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationOptionName ::=
  --     Identifier
  | .ConfigurationOptionName =>
    name .Identifier
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationOptionValue ::=
  --     $$=$$ StringLiteral
  | .ConfigurationOptionValue =>
    seq [text "=", name .StringLiteral]
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationPredicateAll ::=
  --     $$all$$ $$($$ ConfigurationPredicateList? $$)$$
  | .ConfigurationPredicateAll =>
    seq [text "all", text "(", optional (name .ConfigurationPredicateList), text ")"]
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationPredicateAny ::=
  --     $$any$$ $$($$ ConfigurationPredicateList? $$)$$
  | .ConfigurationPredicateAny =>
    seq [text "any", text "(", optional (name .ConfigurationPredicateList), text ")"]
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationPredicateNot ::=
  --     $$not$$ $$($$ ConfigurationPredicate $$)$$
  | .ConfigurationPredicateNot =>
    seq [text "not", text "(", name .ConfigurationPredicate, text ")"]
  -- attributes.fls_fymvsy6ig99a.syntax:
  -- ConfigurationPredicateList ::=
  --     ConfigurationPredicate ($$,$$ ConfigurationPredicate)* $$,$$?
  | .ConfigurationPredicateList =>
    seq [name .ConfigurationPredicate, any (seq [text ",", name .ConfigurationPredicate]), optional (text ",")]
  -- attributes.fls_dd9xh3wdjudo.syntax:
  -- CfgAttrContent ::=
  --     $$cfg_attr$$ $$($$ ConfigurationPredicate $$,$$ AttributeContentList $$)$$
  | .CfgAttrContent =>
    seq [text "cfg_attr", text "(", name .ConfigurationPredicate, text ",", name .AttributeContentList, text ")"]
  -- attributes.fls_bqw87nz4qbrb.syntax:
  -- AutomaticallyDerivedContent ::=
  --     $$automatically_derived$$
  | .AutomaticallyDerivedContent =>
    text "automatically_derived"
  -- attributes.fls_r6gj1p4gajnq.syntax:
  -- DeriveContent ::=
  --     $$derive$$ $$($$ SimplePathList? $$)$$
  | .DeriveContent =>
    seq [text "derive", text "(", optional (name .SimplePathList), text ")"]
  -- attributes.fls_63v1fqedzwfd.syntax:
  -- DocContent ::=
  --     $$doc$$ DocInput
  | .DocContent =>
    seq [text "doc", name .DocInput]
  -- attributes.fls_63v1fqedzwfd.syntax:
  -- DocInput ::=
  --     $$=$$ MacroInvocation
  --   | $$=$$ StringLiteral
  --   | $$($$ TokenTree* $$)$$
  | .DocInput =>
    choice [seq [text "=", name .MacroInvocation], seq [text "=", name .StringLiteral], seq [text "(", any (name .TokenTree), text ")"]]
  -- attributes.fls_sun645voqex6.syntax:
  -- CrateNameContent ::=
  --     $$crate_name$$ $$=$$ StringLiteral
  | .CrateNameContent =>
    seq [text "crate_name", text "=", name .StringLiteral]
  -- attributes.fls_ujig607lmwbm.syntax:
  -- CrateTypeContent ::=
  --     $$crate_type$$ $$=$$ $$"$$ CrateType $$"$$
  | .CrateTypeContent =>
    seq [text "crate_type", text "=", text "\"", name .CrateType, text "\""]
  -- attributes.fls_ujig607lmwbm.syntax:
  -- CrateType ::=
  --     $$bin$$
  --   | $$cdylib$$
  --   | $$dylib$$
  --   | $$lib$$
  --   | $$proc-macro$$
  --   | $$rlib$$
  --   | $$staticlib$$
  | .CrateType =>
    choice [text "bin", text "cdylib", text "dylib", text "lib", text "proc-macro", text "rlib", text "staticlib"]
  -- attributes.fls_olzilmy8n0nl.syntax:
  -- ExportNameContent ::=
  --     $$export_name$$ $$=$$ StringLiteral
  | .ExportNameContent =>
    seq [text "export_name", text "=", name .StringLiteral]
  -- attributes.fls_o0f9ae22ug1x.syntax:
  -- LinkContent ::=
  --     $$link$$ $$($$ LinkOption $$)$$
  | .LinkContent =>
    seq [text "link", text "(", name .LinkOption, text ")"]
  -- attributes.fls_o0f9ae22ug1x.syntax:
  -- LinkOption ::=
  --     NativeLibraryName
  --   | NativeLibraryNameWithKind
  --   | WebAssemblyModuleName
  | .LinkOption =>
    choice [name .NativeLibraryName, name .NativeLibraryNameWithKind, name .WebAssemblyModuleName]
  -- attributes.fls_o0f9ae22ug1x.syntax:
  -- NativeLibraryName ::=
  --     $$name$$ $$=$$ StringLiteral
  | .NativeLibraryName =>
    seq [text "name", text "=", name .StringLiteral]
  -- attributes.fls_o0f9ae22ug1x.syntax:
  -- NativeLibraryNameWithKind ::=
  --     NativeLibraryName $$,$$ NativeLibraryKind
  | .NativeLibraryNameWithKind =>
    seq [name .NativeLibraryName, text ",", name .NativeLibraryKind]
  -- attributes.fls_o0f9ae22ug1x.syntax:
  -- WebAssemblyModuleName ::=
  --     $$wasm_import_module$$ $$=$$ StringLiteral
  | .WebAssemblyModuleName =>
    seq [text "wasm_import_module", text "=", name .StringLiteral]
  -- attributes.fls_o0f9ae22ug1x.syntax:
  -- NativeLibraryKind ::=
  --     $$kind$$ $$=$$ $$"$$ NativeLibraryKindType $$"$$
  | .NativeLibraryKind =>
    seq [text "kind", text "=", text "\"", name .NativeLibraryKindType, text "\""]
  -- attributes.fls_o0f9ae22ug1x.syntax:
  -- NativeLibraryKindType ::=
  --     $$dylib$$
  --   | $$raw-dylib$$
  --   | $$framework$$
  --   | $$static$$
  | .NativeLibraryKindType =>
    choice [text "dylib", text "raw-dylib", text "framework", text "static"]
  -- attributes.fls_p44fky7fifc.syntax:
  -- LinkNameContent ::=
  --     $$link_name$$ $$=$$ StringLiteral
  | .LinkNameContent =>
    seq [text "link_name", text "=", name .StringLiteral]
  -- attributes.fls_Obik2w9gvhLN.syntax:
  -- LinkOrdinalContent ::=
  --     $$link_ordinal$$ $$($$ DecimalLiteral $$)$$
  | .LinkOrdinalContent =>
    seq [text "link_ordinal", text "(", name .DecimalLiteral, text ")"]
  -- attributes.fls_hffpo88r61rh.syntax:
  -- LinkSectionContent ::=
  --     $$link_section$$ $$=$$ StringLiteral
  | .LinkSectionContent =>
    seq [text "link_section", text "=", name .StringLiteral]
  -- attributes.fls_ch9nkxkloozv.syntax:
  -- NoLinkContent ::=
  --     $$no_link$$
  | .NoLinkContent =>
    text "no_link"
  -- attributes.fls_fh27ljezn3qz.syntax:
  -- NoMainContent ::=
  --     $$no_main$$
  | .NoMainContent =>
    text "no_main"
  -- attributes.fls_mvd7nz8k3wcy.syntax:
  -- NoMangleContent ::=
  --     $$no_mangle$$
  | .NoMangleContent =>
    text "no_mangle"
  -- attributes.fls_aibb2quva4mn.syntax:
  -- ReprContent ::=
  --     $$repr$$ $$($$ RepresentationList $$)$$
  | .ReprContent =>
    seq [text "repr", text "(", name .RepresentationList, text ")"]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- RepresentationList ::=
  --     Representation ($$,$$ Representation)* $$,$$?
  | .RepresentationList =>
    seq [name .Representation, any (seq [text ",", name .Representation]), optional (text ",")]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- Representation ::=
  --     RepresentationKind
  --   | Alignment
  | .Representation =>
    choice [name .RepresentationKind, name .Alignment]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- RepresentationKind ::=
  --     PrimitiveRepresentation
  --   | $$C$$
  --   | $$Rust$$
  --   | $$transparent$$
  | .RepresentationKind =>
    choice [name .PrimitiveRepresentation, text "C", text "Rust", text "transparent"]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- Alignment ::=
  --     AlignmentDecrease
  --   | AlignmentIncrease
  | .Alignment =>
    choice [name .AlignmentDecrease, name .AlignmentIncrease]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- PrimitiveRepresentation ::=
  --     $$i8$$
  --   | $$i16$$
  --   | $$i32$$
  --   | $$i64$$
  --   | $$i128$$
  --   | $$isize$$
  --   | $$u8$$
  --   | $$u16$$
  --   | $$u32$$
  --   | $$u64$$
  --   | $$u128$$
  --   | $$usize$$
  | .PrimitiveRepresentation =>
    choice [text "i8", text "i16", text "i32", text "i64", text "i128", text "isize", text "u8", text "u16", text "u32", text "u64", text "u128", text "usize"]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- AlignmentDecrease ::=
  --     $$packed$$ AlignmentValue?
  | .AlignmentDecrease =>
    seq [text "packed", optional (name .AlignmentValue)]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- AlignmentIncrease ::=
  --     $$align$$ AlignmentValue
  | .AlignmentIncrease =>
    seq [text "align", name .AlignmentValue]
  -- attributes.fls_aibb2quva4mn.syntax:
  -- AlignmentValue ::=
  --     $$($$ DecimalLiteral $$)$$
  | .AlignmentValue =>
    seq [text "(", name .DecimalLiteral, text ")"]
  -- attributes.fls_19LnTi3WabFd.syntax:
  -- UnsafeContent ::=
  --     $$unsafe$$ $$($$ BuiltinAttributeContent $$)$$
  | .UnsafeContent =>
    seq [text "unsafe", text "(", name .BuiltinAttributeContent, text ")"]
  -- attributes.fls_7skf24auayqy.syntax:
  -- UsedContent ::=
  --     $$used$$
  | .UsedContent =>
    text "used"
  -- attributes.fls_u2hzlzpzh7yy.syntax:
  -- RecursionLimitContent ::=
  --     $$recursion_limit$$ $$=$$ $$"$$ DecimalLiteral $$"$$
  | .RecursionLimitContent =>
    seq [text "recursion_limit", text "=", text "\"", name .DecimalLiteral, text "\""]
  -- attributes.fls_tdjjuwbr7mkg.syntax:
  -- TypeLengthLimitContent ::=
  --     $$type_length_limit$$ $$=$$ $$"$$ DecimalLiteral $$"$$
  | .TypeLengthLimitContent =>
    seq [text "type_length_limit", text "=", text "\"", name .DecimalLiteral, text "\""]
  -- attributes.fls_qyudjGHZfyJH.syntax:
  -- CollapseDebuginfoContent ::=
  --     $$collapse_debuginfo$$  $$($$ CollapseDebuginfoKind $$)$$
  | .CollapseDebuginfoContent =>
    seq [text "collapse_debuginfo", text "(", name .CollapseDebuginfoKind, text ")"]
  -- attributes.fls_qyudjGHZfyJH.syntax:
  -- CollapseDebuginfoKind ::=
  --     $$no$$
  --   | $$external$$
  --   | $$yes$$
  | .CollapseDebuginfoKind =>
    choice [text "no", text "external", text "yes"]
  -- attributes.fls_e0a96eb6ux3y.syntax:
  -- MacroExportContent ::=
  --     $$macro_export$$
  | .MacroExportContent =>
    text "macro_export"
  -- attributes.fls_qxjy0f758x5s.syntax:
  -- MacroUseContent ::=
  --     $$macro_use$$ ImportedMacroList?
  | .MacroUseContent =>
    seq [text "macro_use", optional (name .ImportedMacroList)]
  -- attributes.fls_qxjy0f758x5s.syntax:
  -- ImportedMacroList ::=
  --     $$($$ IdentifierList $$)$$
  | .ImportedMacroList =>
    seq [text "(", name .IdentifierList, text ")"]
  -- attributes.fls_qkmkev85o5jf.syntax:
  -- ProcMacroContent ::=
  --     $$proc_macro$$
  | .ProcMacroContent =>
    text "proc_macro"
  -- attributes.fls_ejhlylrcajo.syntax:
  -- ProcMacroAttributeContent ::=
  --     $$proc_macro_attribute$$
  | .ProcMacroAttributeContent =>
    text "proc_macro_attribute"
  -- attributes.fls_q6qecp6e413.syntax:
  -- ProcMacroDeriveContent ::=
  --     $$proc_macro_derive$$ $$($$ DeriveName ($$,$$ HelperAttributeList)? $$)$$
  | .ProcMacroDeriveContent =>
    seq [text "proc_macro_derive", text "(", name .DeriveName, optional (seq [text ",", name .HelperAttributeList]), text ")"]
  -- attributes.fls_q6qecp6e413.syntax:
  -- DeriveName ::=
  --     Name
  | .DeriveName =>
    name .Name
  -- attributes.fls_q6qecp6e413.syntax:
  -- HelperAttributeList ::=
  --     $$attributes$$ $$($$ IdentifierList $$)$$
  | .HelperAttributeList =>
    seq [text "attributes", text "(", name .IdentifierList, text ")"]
  -- attributes.fls_1zbaajz5prpn.syntax:
  -- PathContent ::=
  --     $$path$$ $$=$$ StringLiteral
  | .PathContent =>
    seq [text "path", text "=", name .StringLiteral]
  -- attributes.fls_iikmhqsp1r5a.syntax:
  -- NoImplicitPreludeContent ::=
  --     $$no_implicit_prelude$$
  | .NoImplicitPreludeContent =>
    text "no_implicit_prelude"
  -- attributes.fls_9xnaxd7qbakp.syntax:
  -- NoStdContent ::=
  --     $$no_std$$
  | .NoStdContent =>
    text "no_std"
  -- attributes.fls_fs0lcfllamj.syntax:
  -- GlobalAllocatorContent ::=
  --     $$global_allocator$$
  | .GlobalAllocatorContent =>
    text "global_allocator"
  -- attributes.fls_ls5eryuoxlp9.syntax:
  -- PanicHandlerContent ::=
  --     $$panic_handler$$
  | .PanicHandlerContent =>
    text "panic_handler"
  -- attributes.fls_1l4mnlfk5rr2.syntax:
  -- WindowsSubsystemContent ::=
  --     $$windows_subsystem$$ $$=$$ $$"$$ SubsystemKind $$"$$
  | .WindowsSubsystemContent =>
    seq [text "windows_subsystem", text "=", text "\"", name .SubsystemKind, text "\""]
  -- attributes.fls_1l4mnlfk5rr2.syntax:
  -- SubsystemKind ::=
  --     $$console$$
  --   | $$windows$$
  | .SubsystemKind =>
    choice [text "console", text "windows"]
  -- attributes.fls_x849a4u7h82j.syntax:
  -- IgnoreContent ::=
  --     $$ignore$$ IgnoreReason?
  | .IgnoreContent =>
    seq [text "ignore", optional (name .IgnoreReason)]
  -- attributes.fls_x849a4u7h82j.syntax:
  -- IgnoreReason ::=
  --     $$=$$ StringLiteral
  | .IgnoreReason =>
    seq [text "=", name .StringLiteral]
  -- attributes.fls_aes2d94g12b9.syntax:
  -- ShouldPanicContent ::=
  --     $$should_panic$$ ExpectedPanicMessage?
  | .ShouldPanicContent =>
    seq [text "should_panic", optional (name .ExpectedPanicMessage)]
  -- attributes.fls_aes2d94g12b9.syntax:
  -- ExpectedPanicMessage ::=
  --     $$($$ $$expected$$ $$=$$ StringLiteral $$)$$
  | .ExpectedPanicMessage =>
    seq [text "(", text "expected", text "=", name .StringLiteral, text ")"]
  -- attributes.fls_dv2j1fvvnk1t.syntax:
  -- TestContent ::=
  --     $$test$$
  | .TestContent =>
    text "test"
  -- attributes.fls_9tmvuqrmk3ug.syntax:
  -- NonExhaustiveContent ::=
  --     $$non_exhaustive$$
  | .NonExhaustiveContent =>
    text "non_exhaustive"
  -- entities-and-resolution.fls_151r19d7xbgz.syntax:
  -- Name ::=
  --     Identifier
  | .Name =>
    name .Identifier
  -- entities-and-resolution.fls_jdknpu3kf865.syntax:
  -- VisibilityModifier ::=
  --     CratePublicModifier
  --   | SelfPublicModifier
  --   | SimplePathPublicModifier
  --   | SimplePublicModifier
  --   | SuperPublicModifier
  | .VisibilityModifier =>
    choice [name .CratePublicModifier, name .SelfPublicModifier, name .SimplePathPublicModifier, name .SimplePublicModifier, name .SuperPublicModifier]
  -- entities-and-resolution.fls_jdknpu3kf865.syntax:
  -- CratePublicModifier ::=
  --     $$pub$$ $$($$ $$crate$$ $$)$$
  | .CratePublicModifier =>
    seq [text "pub", text "(", text "crate", text ")"]
  -- entities-and-resolution.fls_jdknpu3kf865.syntax:
  -- SelfPublicModifier ::=
  --     $$pub$$ $$($$ $$self$$ $$)$$
  | .SelfPublicModifier =>
    seq [text "pub", text "(", text "self", text ")"]
  -- entities-and-resolution.fls_jdknpu3kf865.syntax:
  -- SimplePathPublicModifier ::=
  --     $$pub$$ $$($$ $$in$$ SimplePath $$)$$
  | .SimplePathPublicModifier =>
    seq [text "pub", text "(", text "in", name .SimplePath, text ")"]
  -- entities-and-resolution.fls_jdknpu3kf865.syntax:
  -- SimplePublicModifier ::=
  --     $$pub$$
  | .SimplePublicModifier =>
    text "pub"
  -- entities-and-resolution.fls_jdknpu3kf865.syntax:
  -- SuperPublicModifier ::=
  --     $$pub$$ $$($$ $$super$$ $$)$$
  | .SuperPublicModifier =>
    seq [text "pub", text "(", text "super", text ")"]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- SimplePath ::=
  --     $$::$$? SimplePathSegment ($$::$$ SimplePathSegment)*
  | .SimplePath =>
    seq [optional (text "::"), name .SimplePathSegment, any (seq [text "::", name .SimplePathSegment])]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- SimplePathSegment ::=
  --     Identifier
  --   | $$crate$$
  --   | $$$crate$$
  --   | $$self$$
  --   | $$super$$
  | .SimplePathSegment =>
    choice [name .Identifier, text "crate", text "$crate", text "self", text "super"]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- SimplePathList ::=
  --     SimplePath ($$,$$ SimplePath)* $$,$$?
  | .SimplePathList =>
    seq [name .SimplePath, any (seq [text ",", name .SimplePath]), optional (text ",")]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- QualifiedType ::=
  --     $$<$$ TypeSpecification QualifyingTrait? $$>$$
  | .QualifiedType =>
    seq [text "<", name .TypeSpecification, optional (name .QualifyingTrait), text ">"]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- QualifyingTrait ::=
  --     $$as$$ TypePath
  | .QualifyingTrait =>
    seq [text "as", name .TypePath]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- UnqualifiedPathExpression ::=
  --     $$::$$? PathExpressionSegment ($$::$$ PathExpressionSegment)*
  | .UnqualifiedPathExpression =>
    seq [optional (text "::"), name .PathExpressionSegment, any (seq [text "::", name .PathExpressionSegment])]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- PathExpressionSegment ::=
  --     PathSegment ($$::$$ GenericArgumentList)?
  | .PathExpressionSegment =>
    seq [name .PathSegment, optional (seq [text "::", name .GenericArgumentList])]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- PathSegment ::=
  --     SimplePathSegment
  --   | $$Self$$
  | .PathSegment =>
    choice [name .SimplePathSegment, text "Self"]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- QualifiedPathExpression ::=
  --     QualifiedType ($$::$$ PathExpressionSegment)+
  | .QualifiedPathExpression =>
    seq [name .QualifiedType, some (seq [text "::", name .PathExpressionSegment])]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- TypePath ::=
  --     $$::$$? TypePathSegment ($$::$$ TypePathSegment)*
  | .TypePath =>
    seq [optional (text "::"), name .TypePathSegment, any (seq [text "::", name .TypePathSegment])]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- TypePathSegment ::=
  --     PathSegment $$::$$? (GenericArgumentList | QualifiedFnTrait)?
  | .TypePathSegment =>
    seq [name .PathSegment, optional (text "::"), optional (choice [name .GenericArgumentList, name .QualifiedFnTrait])]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- QualifiedFnTrait ::=
  --     $$($$ TypeSpecificationList? $$)$$ ReturnType?
  | .QualifiedFnTrait =>
    seq [text "(", optional (name .TypeSpecificationList), text ")", optional (name .ReturnType)]
  -- entities-and-resolution.fls_9i5msiuuyihf.syntax:
  -- QualifiedTypePath ::=
  --     QualifiedType ($$::$$ TypePathSegment)+
  | .QualifiedTypePath =>
    seq [name .QualifiedType, some (seq [text "::", name .TypePathSegment])]
  -- entities-and-resolution.fls_9gprp17h6t1q.syntax:
  -- UseImport ::=
  --     $$use$$ UseImportContent $$;$$
  | .UseImport =>
    seq [text "use", name .UseImportContent, text ";"]
  -- entities-and-resolution.fls_9gprp17h6t1q.syntax:
  -- UseImportContent ::=
  --     GlobImport
  --   | NestingImport
  --   | SimpleImport
  | .UseImportContent =>
    choice [name .GlobImport, name .NestingImport, name .SimpleImport]
  -- entities-and-resolution.fls_9gprp17h6t1q.syntax:
  -- GlobImport ::=
  --     CommonPathPrefix? $$*$$
  | .GlobImport =>
    seq [optional (name .CommonPathPrefix), text "*"]
  -- entities-and-resolution.fls_9gprp17h6t1q.syntax:
  -- NestingImport ::=
  --     CommonPathPrefix? $${$$ UseImportContentList? $$}$$
  | .NestingImport =>
    seq [optional (name .CommonPathPrefix), text "{", optional (name .UseImportContentList), text "}"]
  -- entities-and-resolution.fls_9gprp17h6t1q.syntax:
  -- SimpleImport ::=
  --     SimplePath Renaming?
  | .SimpleImport =>
    seq [name .SimplePath, optional (name .Renaming)]
  -- entities-and-resolution.fls_9gprp17h6t1q.syntax:
  -- CommonPathPrefix ::=
  --     SimplePath? $$::$$
  | .CommonPathPrefix =>
    seq [optional (name .SimplePath), text "::"]
  -- entities-and-resolution.fls_9gprp17h6t1q.syntax:
  -- UseImportContentList ::=
  --     UseImportContent ($$,$$ UseImportContent)* $$,$$?
  | .UseImportContentList =>
    seq [name .UseImportContent, any (seq [text ",", name .UseImportContent]), optional (text ",")]
  -- expressions.syntax:
  -- Expression ::=
  --     ExpressionWithBlock
  --   | ExpressionWithoutBlock
  | .Expression =>
    choice [name .ExpressionWithBlock, name .ExpressionWithoutBlock]
  -- expressions.syntax:
  -- ExpressionWithBlock ::=
  --     OuterAttributeOrDoc* (
  --         AsyncBlockExpression
  --       | BlockExpression
  --       | ConstBlockExpression
  --       | IfExpression
  --       | IfLetExpression
  --       | LoopExpression
  --       | MatchExpression
  --       | UnsafeBlockExpression
  --       | NamedBlockExpression
  --     )
  | .ExpressionWithBlock =>
    seq [any (name .OuterAttributeOrDoc), choice [name .AsyncBlockExpression, name .BlockExpression, name .ConstBlockExpression, name .IfExpression, name .IfLetExpression, name .LoopExpression, name .MatchExpression, name .UnsafeBlockExpression, name .NamedBlockExpression]]
  -- expressions.syntax:
  -- ExpressionWithoutBlock ::=
  --     OuterAttributeOrDoc* (
  --         ArrayExpression
  --       | AwaitExpression
  --       | BreakExpression
  --       | CallExpression
  --       | ClosureExpression
  --       | ContinueExpression
  --       | FieldAccessExpression
  --       | IndexExpression
  --       | LiteralExpression
  --       | MethodCallExpression
  --       | MacroInvocation
  --       | OperatorExpression
  --       | ParenthesizedExpression
  --       | PathExpression
  --       | RangeExpression
  --       | ReturnExpression
  --       | StructExpression
  --       | TupleExpression
  --       | UnderscoreExpression
  --     )
  | .ExpressionWithoutBlock =>
    seq [any (name .OuterAttributeOrDoc), choice [name .ArrayExpression, name .AwaitExpression, name .BreakExpression, name .CallExpression, name .ClosureExpression, name .ContinueExpression, name .FieldAccessExpression, name .IndexExpression, name .LiteralExpression, name .MethodCallExpression, name .MacroInvocation, name .OperatorExpression, name .ParenthesizedExpression, name .PathExpression, name .RangeExpression, name .ReturnExpression, name .StructExpression, name .TupleExpression, name .UnderscoreExpression]]
  -- expressions.syntax:
  -- ExpressionList ::=
  --     Expression ($$,$$ Expression)* $$,$$?
  | .ExpressionList =>
    seq [name .Expression, any (seq [text ",", name .Expression]), optional (text ",")]
  -- expressions.syntax:
  -- Operand ::=
  --     Expression
  | .Operand =>
    name .Expression
  -- expressions.syntax:
  -- LeftOperand ::=
  --     Operand
  | .LeftOperand =>
    name .Operand
  -- expressions.syntax:
  -- RightOperand ::=
  --     Operand
  | .RightOperand =>
    name .Operand
  -- expressions.fls_h0dvogc64tfh.syntax:
  -- LiteralExpression ::=
  --     Literal
  | .LiteralExpression =>
    name .Literal
  -- expressions.fls_6l60b5hwnjbm.syntax:
  -- PathExpression ::=
  --     UnqualifiedPathExpression
  --   | QualifiedPathExpression
  | .PathExpression =>
    choice [name .UnqualifiedPathExpression, name .QualifiedPathExpression]
  -- expressions.fls_hndm19t57wby.syntax:
  -- BlockExpression ::=
  --     $${$$
  --       InnerAttributeOrDoc*
  --       StatementList
  --     $$}$$
  | .BlockExpression =>
    seq [text "{", any (name .InnerAttributeOrDoc), name .StatementList, text "}"]
  -- expressions.fls_hndm19t57wby.syntax:
  -- StatementList ::=
  --     Statement* Expression?
  | .StatementList =>
    seq [any (name .Statement), optional (name .Expression)]
  -- expressions.fls_aadan19t5006.syntax:
  -- AsyncBlockExpression ::=
  --     $$async$$ $$move$$? BlockExpression
  | .AsyncBlockExpression =>
    seq [text "async", optional (text "move"), name .BlockExpression]
  -- expressions.fls_G59PiNQkVUnQ.syntax:
  -- ConstBlockExpression ::=
  --     $$const$$ BlockExpression
  | .ConstBlockExpression =>
    seq [text "const", name .BlockExpression]
  -- expressions.fls_0ybsR1hEo7wV.syntax:
  -- NamedBlockExpression ::=
  --     Label BlockExpression
  | .NamedBlockExpression =>
    seq [name .Label, name .BlockExpression]
  -- expressions.fls_8wnyln2nmg4y.syntax:
  -- UnsafeBlockExpression ::=
  --     $$unsafe$$ BlockExpression
  | .UnsafeBlockExpression =>
    seq [text "unsafe", name .BlockExpression]
  -- expressions.fls_izdv9i4spokw.syntax:
  -- OperatorExpression ::=
  --     ArithmeticExpression
  --   | AssignmentExpression
  --   | BitExpression
  --   | BorrowExpression
  --   | ComparisonExpression
  --   | CompoundAssignmentExpression
  --   | DereferenceExpression
  --   | ErrorPropagationExpression
  --   | LazyBooleanExpression
  --   | NegationExpression
  --   | RawBorrowExpression
  --   | TypeCastExpression
  | .OperatorExpression =>
    choice [name .ArithmeticExpression, name .AssignmentExpression, name .BitExpression, name .BorrowExpression, name .ComparisonExpression, name .CompoundAssignmentExpression, name .DereferenceExpression, name .ErrorPropagationExpression, name .LazyBooleanExpression, name .NegationExpression, name .RawBorrowExpression, name .TypeCastExpression]
  -- expressions.fls_qztk0bkju9u.syntax:
  -- BorrowExpression ::=
  --     $$&$$ $$mut$$? Operand
  | .BorrowExpression =>
    seq [text "&", optional (text "mut"), name .Operand]
  -- expressions.fls_vXGuvRWOLbEE.syntax:
  -- RawBorrowExpression ::=
  --     $$&$$ $$raw$$ ($$const$$ | $$mut$$) Operand
  | .RawBorrowExpression =>
    seq [text "&", text "raw", choice [text "const", text "mut"], name .Operand]
  -- expressions.fls_5cm4gkt55hjh.syntax:
  -- DereferenceExpression ::=
  --     $$*$$ Operand
  | .DereferenceExpression =>
    seq [text "*", name .Operand]
  -- expressions.fls_pocsh1neugpc.syntax:
  -- ErrorPropagationExpression ::=
  --     Operand $$?$$
  | .ErrorPropagationExpression =>
    seq [name .Operand, text "?"]
  -- expressions.fls_wrecura8u5ar.syntax:
  -- NegationExpression ::=
  --     NegationOperator Operand
  | .NegationExpression =>
    seq [name .NegationOperator, name .Operand]
  -- expressions.fls_wrecura8u5ar.syntax:
  -- NegationOperator ::=
  --     BitwiseNegationOperator
  --   | SignNegationOperator
  | .NegationOperator =>
    choice [name .BitwiseNegationOperator, name .SignNegationOperator]
  -- expressions.fls_wrecura8u5ar.syntax:
  -- BitwiseNegationOperator ::=
  --     $$!$$
  | .BitwiseNegationOperator =>
    text "!"
  -- expressions.fls_wrecura8u5ar.syntax:
  -- SignNegationOperator ::=
  --     $$-$$
  | .SignNegationOperator =>
    text "-"
  -- expressions.fls_1k9mkv7rbezi.syntax:
  -- ArithmeticExpression ::=
  --     AdditionExpression
  --   | DivisionExpression
  --   | MultiplicationExpression
  --   | RemainderExpression
  --   | SubtractionExpression
  | .ArithmeticExpression =>
    choice [name .AdditionExpression, name .DivisionExpression, name .MultiplicationExpression, name .RemainderExpression, name .SubtractionExpression]
  -- expressions.fls_1k9mkv7rbezi.syntax:
  -- AdditionExpression ::=
  --     LeftOperand $$+$$ RightOperand
  | .AdditionExpression =>
    seq [name .LeftOperand, text "+", name .RightOperand]
  -- expressions.fls_1k9mkv7rbezi.syntax:
  -- DivisionExpression ::=
  --     LeftOperand $$/$$ RightOperand
  | .DivisionExpression =>
    seq [name .LeftOperand, text "/", name .RightOperand]
  -- expressions.fls_1k9mkv7rbezi.syntax:
  -- MultiplicationExpression ::=
  --     LeftOperand $$*$$ RightOperand
  | .MultiplicationExpression =>
    seq [name .LeftOperand, text "*", name .RightOperand]
  -- expressions.fls_1k9mkv7rbezi.syntax:
  -- RemainderExpression ::=
  --     LeftOperand $$%$$ RightOperand
  | .RemainderExpression =>
    seq [name .LeftOperand, text "%", name .RightOperand]
  -- expressions.fls_1k9mkv7rbezi.syntax:
  -- SubtractionExpression ::=
  --     LeftOperand $$-$$ RightOperand
  | .SubtractionExpression =>
    seq [name .LeftOperand, text "-", name .RightOperand]
  -- expressions.fls_abp6tjbz8tpn.syntax:
  -- BitExpression ::=
  --     BitAndExpression
  --   | BitOrExpression
  --   | BitXOrExpression
  --   | ShiftLeftExpression
  --   | ShiftRightExpression
  | .BitExpression =>
    choice [name .BitAndExpression, name .BitOrExpression, name .BitXorExpression, name .ShiftLeftExpression, name .ShiftRightExpression]
  -- expressions.fls_abp6tjbz8tpn.syntax:
  -- BitAndExpression ::=
  --     LeftOperand $$&$$ RightOperand
  | .BitAndExpression =>
    seq [name .LeftOperand, text "&", name .RightOperand]
  -- expressions.fls_abp6tjbz8tpn.syntax:
  -- BitOrExpression ::=
  --     LeftOperand $$|$$ RightOperand
  | .BitOrExpression =>
    seq [name .LeftOperand, text "|", name .RightOperand]
  -- expressions.fls_abp6tjbz8tpn.syntax:
  -- BitXorExpression ::=
  --     LeftOperand $$^$$ RightOperand
  | .BitXorExpression =>
    seq [name .LeftOperand, text "^", name .RightOperand]
  -- expressions.fls_abp6tjbz8tpn.syntax:
  -- ShiftLeftExpression ::=
  --     LeftOperand $$<<$$ RightOperand
  | .ShiftLeftExpression =>
    seq [name .LeftOperand, text "<<", name .RightOperand]
  -- expressions.fls_abp6tjbz8tpn.syntax:
  -- ShiftRightExpression ::=
  --     LeftOperand $$>>$$ RightOperand
  | .ShiftRightExpression =>
    seq [name .LeftOperand, text ">>", name .RightOperand]
  -- expressions.fls_nsvzzbldhq53.syntax:
  -- ComparisonExpression ::=
  --     EqualsExpression
  --   | GreaterThanExpression
  --   | GreaterThanOrEqualsExpression
  --   | LessThanExpression
  --   | LessThanOrEqualsExpression
  --   | NotEqualsExpression
  | .ComparisonExpression =>
    choice [name .EqualsExpression, name .GreaterThanExpression, name .GreaterThanOrEqualsExpression, name .LessThanExpression, name .LessThanOrEqualsExpression, name .NotEqualsExpression]
  -- expressions.fls_nsvzzbldhq53.syntax:
  -- EqualsExpression ::=
  --     LeftOperand $$==$$ RightOperand
  | .EqualsExpression =>
    seq [name .LeftOperand, text "==", name .RightOperand]
  -- expressions.fls_nsvzzbldhq53.syntax:
  -- GreaterThanExpression ::=
  --     LeftOperand $$>$$ RightOperand
  | .GreaterThanExpression =>
    seq [name .LeftOperand, text ">", name .RightOperand]
  -- expressions.fls_nsvzzbldhq53.syntax:
  -- GreaterThanOrEqualsExpression ::=
  --     LeftOperand $$>=$$ RightOperand
  | .GreaterThanOrEqualsExpression =>
    seq [name .LeftOperand, text ">=", name .RightOperand]
  -- expressions.fls_nsvzzbldhq53.syntax:
  -- LessThanExpression ::=
  --     LeftOperand $$<$$ RightOperand
  | .LessThanExpression =>
    seq [name .LeftOperand, text "<", name .RightOperand]
  -- expressions.fls_nsvzzbldhq53.syntax:
  -- LessThanOrEqualsExpression ::=
  --     LeftOperand $$<=$$ RightOperand
  | .LessThanOrEqualsExpression =>
    seq [name .LeftOperand, text "<=", name .RightOperand]
  -- expressions.fls_nsvzzbldhq53.syntax:
  -- NotEqualsExpression ::=
  --     LeftOperand $$!=$$ RightOperand
  | .NotEqualsExpression =>
    seq [name .LeftOperand, text "!=", name .RightOperand]
  -- expressions.fls_lstusiu2c8lu.syntax:
  -- LazyBooleanExpression ::=
  --     LazyAndExpression
  --   | LazyOrExpression
  | .LazyBooleanExpression =>
    choice [name .LazyAndExpression, name .LazyOrExpression]
  -- expressions.fls_lstusiu2c8lu.syntax:
  -- LazyAndExpression ::=
  --     LeftOperand $$&&$$ RightOperand
  | .LazyAndExpression =>
    seq [name .LeftOperand, text "&&", name .RightOperand]
  -- expressions.fls_lstusiu2c8lu.syntax:
  -- LazyOrExpression ::=
  --     LeftOperand $$||$$ RightOperand
  | .LazyOrExpression =>
    seq [name .LeftOperand, text "||", name .RightOperand]
  -- expressions.fls_1qhsun1vyarz.syntax:
  -- TypeCastExpression ::=
  --     Operand $$as$$ TypeSpecificationWithoutBounds
  | .TypeCastExpression =>
    seq [name .Operand, text "as", name .TypeSpecificationWithoutBounds]
  -- expressions.fls_y4by2i8dl05o.syntax:
  -- AssignmentExpression ::=
  --     AssigneeOperand $$=$$ ValueOperand
  | .AssignmentExpression =>
    seq [name .AssigneeOperand, text "=", name .ValueOperand]
  -- expressions.fls_y4by2i8dl05o.syntax:
  -- AssigneeOperand ::=
  --     Operand
  | .AssigneeOperand =>
    name .Operand
  -- expressions.fls_y4by2i8dl05o.syntax:
  -- ValueOperand ::=
  --     Operand
  | .ValueOperand =>
    name .Operand
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- CompoundAssignmentExpression ::=
  --     AdditionAssignmentExpression
  --   | BitAndAssignmentExpression
  --   | BitOrAssignmentExpression
  --   | BitXorAssignmentExpression
  --   | DivisionAssignmentExpression
  --   | MultiplicationAssignmentExpression
  --   | RemainderAssignmentExpression
  --   | ShiftLeftAssignmentExpression
  --   | ShiftRightAssignmentExpression
  --   | SubtractionAssignmentExpression
  | .CompoundAssignmentExpression =>
    choice [name .AdditionAssignmentExpression, name .BitAndAssignmentExpression, name .BitOrAssignmentExpression, name .BitXorAssignmentExpression, name .DivisionAssignmentExpression, name .MultiplicationAssignmentExpression, name .RemainderAssignmentExpression, name .ShiftLeftAssignmentExpression, name .ShiftRightAssignmentExpression, name .SubtractionAssignmentExpression]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- AdditionAssignmentExpression ::=
  --     AssignedOperand $$+=$$ ModifyingOperand
  | .AdditionAssignmentExpression =>
    seq [name .AssignedOperand, text "+=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- BitAndAssignmentExpression ::=
  --     AssignedOperand $$&=$$ ModifyingOperand
  | .BitAndAssignmentExpression =>
    seq [name .AssignedOperand, text "&=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- BitOrAssignmentExpression ::=
  --     AssignedOperand $$|=$$ ModifyingOperand
  | .BitOrAssignmentExpression =>
    seq [name .AssignedOperand, text "|=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- BitXorAssignmentExpression ::=
  --     AssignedOperand $$^=$$ ModifyingOperand
  | .BitXorAssignmentExpression =>
    seq [name .AssignedOperand, text "^=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- DivisionAssignmentExpression ::=
  --     AssignedOperand $$/=$$ ModifyingOperand
  | .DivisionAssignmentExpression =>
    seq [name .AssignedOperand, text "/=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- MultiplicationAssignmentExpression ::=
  --     AssignedOperand $$*=$$ ModifyingOperand
  | .MultiplicationAssignmentExpression =>
    seq [name .AssignedOperand, text "*=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- RemainderAssignmentExpression ::=
  --     AssignedOperand $$%=$$ ModifyingOperand
  | .RemainderAssignmentExpression =>
    seq [name .AssignedOperand, text "%=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- ShiftLeftAssignmentExpression ::=
  --     AssignedOperand $$<<=$$ ModifyingOperand
  | .ShiftLeftAssignmentExpression =>
    seq [name .AssignedOperand, text "<<=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- ShiftRightAssignmentExpression ::=
  --     AssignedOperand $$>>=$$ ModifyingOperand
  | .ShiftRightAssignmentExpression =>
    seq [name .AssignedOperand, text ">>=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- SubtractionAssignmentExpression ::=
  --     AssignedOperand $$-=$$ ModifyingOperand
  | .SubtractionAssignmentExpression =>
    seq [name .AssignedOperand, text "-=", name .ModifyingOperand]
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- AssignedOperand ::=
  --     Operand
  | .AssignedOperand =>
    name .Operand
  -- expressions.fls_290jmzfh7x4e.syntax:
  -- ModifyingOperand ::=
  --     Operand
  | .ModifyingOperand =>
    name .Operand
  -- expressions.fls_tpwp86mronn2.syntax:
  -- UnderscoreExpression ::=
  --     $$_$$
  | .UnderscoreExpression =>
    text "_"
  -- expressions.fls_g0uyl7qw4c7w.syntax:
  -- ParenthesizedExpression ::=
  --     $$($$ Operand $$)$$
  | .ParenthesizedExpression =>
    seq [text "(", name .Operand, text ")"]
  -- expressions.fls_xinykul167l.syntax:
  -- ArrayExpression ::=
  --     $$[$$ ArrayElementExpression? $$]$$
  | .ArrayExpression =>
    seq [text "[", optional (name .ArrayElementExpression), text "]"]
  -- expressions.fls_xinykul167l.syntax:
  -- ArrayElementExpression ::=
  --     ArrayElementConstructor
  --   | ArrayRepetitionConstructor
  | .ArrayElementExpression =>
    choice [name .ArrayElementConstructor, name .ArrayRepetitionConstructor]
  -- expressions.fls_xinykul167l.syntax:
  -- ArrayElementConstructor ::=
  --     ExpressionList
  | .ArrayElementConstructor =>
    name .ExpressionList
  -- expressions.fls_xinykul167l.syntax:
  -- ArrayRepetitionConstructor ::=
  --     RepeatOperand $$;$$ SizeOperand
  | .ArrayRepetitionConstructor =>
    seq [name .RepeatOperand, text ";", name .SizeOperand]
  -- expressions.fls_xinykul167l.syntax:
  -- RepeatOperand ::=
  --     Operand
  | .RepeatOperand =>
    name .Operand
  -- expressions.fls_xinykul167l.syntax:
  -- SizeOperand ::=
  --     Operand
  | .SizeOperand =>
    name .Operand
  -- expressions.fls_sxcr4aa098i6.syntax:
  -- IndexExpression ::=
  --     IndexedOperand $$[$$ IndexingOperand $$]$$
  | .IndexExpression =>
    seq [name .IndexedOperand, text "[", name .IndexingOperand, text "]"]
  -- expressions.fls_sxcr4aa098i6.syntax:
  -- IndexedOperand ::=
  --     Operand
  | .IndexedOperand =>
    name .Operand
  -- expressions.fls_sxcr4aa098i6.syntax:
  -- IndexingOperand ::=
  --     Operand
  | .IndexingOperand =>
    name .Operand
  -- expressions.fls_k64tfywtn0g8.syntax:
  -- TupleExpression ::=
  --     $$($$ TupleInitializerList? $$)$$
  | .TupleExpression =>
    seq [text "(", optional (name .TupleInitializerList), text ")"]
  -- expressions.fls_k64tfywtn0g8.syntax:
  -- TupleInitializerList ::=
  --     ExpressionList
  | .TupleInitializerList =>
    name .ExpressionList
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- StructExpression ::=
  --     Constructee $${$$ StructExpressionContent? $$}$$
  | .StructExpression =>
    seq [name .Constructee, text "{", optional (name .StructExpressionContent), text "}"]
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- Constructee ::=
  --     PathExpression
  | .Constructee =>
    name .PathExpression
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- StructExpressionContent ::=
  --     BaseInitializer
  --   | FieldInitializerList ($$,$$ BaseInitializer | $$,$$?)
  | .StructExpressionContent =>
    choice [name .BaseInitializer, seq [name .FieldInitializerList, choice [seq [text ",", name .BaseInitializer], optional (text ",")]]]
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- BaseInitializer ::=
  --     $$..$$ Operand
  | .BaseInitializer =>
    seq [text "..", name .Operand]
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- FieldInitializerList ::=
  --     FieldInitializer ($$,$$ FieldInitializer)*
  | .FieldInitializerList =>
    seq [name .FieldInitializer, any (seq [text ",", name .FieldInitializer])]
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- FieldInitializer ::=
  --     IndexedInitializer
  --   | NamedInitializer
  --   | ShorthandInitializer
  | .FieldInitializer =>
    choice [name .IndexedInitializer, name .NamedInitializer, name .ShorthandInitializer]
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- IndexedInitializer ::=
  --     FieldIndex $$:$$ Expression
  | .IndexedInitializer =>
    seq [name .FieldIndex, text ":", name .Expression]
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- NamedInitializer ::=
  --     Identifier $$:$$ Expression
  | .NamedInitializer =>
    seq [name .Identifier, text ":", name .Expression]
  -- expressions.fls_8tsynkj2cufj.syntax:
  -- ShorthandInitializer ::=
  --     Identifier
  | .ShorthandInitializer =>
    name .Identifier
  -- expressions.fls_xa4nbfas01cj.syntax:
  -- CallExpression ::=
  --     CallOperand $$($$ ArgumentOperandList? $$)$$
  | .CallExpression =>
    seq [name .CallOperand, text "(", optional (name .ArgumentOperandList), text ")"]
  -- expressions.fls_xa4nbfas01cj.syntax:
  -- CallOperand ::=
  --     Operand
  | .CallOperand =>
    name .Operand
  -- expressions.fls_xa4nbfas01cj.syntax:
  -- ArgumentOperandList ::=
  --     ExpressionList
  | .ArgumentOperandList =>
    name .ExpressionList
  -- expressions.fls_z7q8kbjwdc7g.syntax:
  -- MethodCallExpression ::=
  --     ReceiverOperand $$.$$ MethodOperand $$($$ ArgumentOperandList? $$)$$
  | .MethodCallExpression =>
    seq [name .ReceiverOperand, text ".", name .MethodOperand, text "(", optional (name .ArgumentOperandList), text ")"]
  -- expressions.fls_z7q8kbjwdc7g.syntax:
  -- ReceiverOperand ::=
  --     Operand
  | .ReceiverOperand =>
    name .Operand
  -- expressions.fls_z7q8kbjwdc7g.syntax:
  -- MethodOperand ::=
  --     PathExpressionSegment
  | .MethodOperand =>
    name .PathExpressionSegment
  -- expressions.fls_18k3uajrgq5f.syntax:
  -- FieldAccessExpression ::=
  --     ContainerOperand $$.$$ FieldSelector
  | .FieldAccessExpression =>
    seq [name .ContainerOperand, text ".", name .FieldSelector]
  -- expressions.fls_18k3uajrgq5f.syntax:
  -- ContainerOperand ::=
  --     Operand
  | .ContainerOperand =>
    name .Operand
  -- expressions.fls_18k3uajrgq5f.syntax:
  -- FieldSelector ::=
  --     IndexedFieldSelector
  --   | NamedFieldSelector
  | .FieldSelector =>
    choice [name .IndexedFieldSelector, name .NamedFieldSelector]
  -- expressions.fls_18k3uajrgq5f.syntax:
  -- IndexedFieldSelector ::=
  --     DecimalLiteral
  | .IndexedFieldSelector =>
    name .DecimalLiteral
  -- expressions.fls_18k3uajrgq5f.syntax:
  -- NamedFieldSelector ::=
  --     Identifier
  | .NamedFieldSelector =>
    name .Identifier
  -- expressions.fls_tjyexqrx0fx5.syntax:
  -- ClosureExpression ::=
  --     $$async$$? $$move$$? $$|$$ ClosureParameterList? $$|$$
  --       (ClosureBody | ClosureBodyWithReturnType)
  | .ClosureExpression =>
    seq [optional (text "async"), optional (text "move"), text "|", optional (name .ClosureParameterList), text "|", choice [name .ClosureBody, name .ClosureBodyWithReturnType]]
  -- expressions.fls_tjyexqrx0fx5.syntax:
  -- ClosureBody ::=
  --     Expression
  | .ClosureBody =>
    name .Expression
  -- expressions.fls_tjyexqrx0fx5.syntax:
  -- ClosureBodyWithReturnType ::=
  --     ReturnTypeWithoutBounds BlockExpression
  | .ClosureBodyWithReturnType =>
    seq [name .ReturnTypeWithoutBounds, name .BlockExpression]
  -- expressions.fls_tjyexqrx0fx5.syntax:
  -- ReturnTypeWithoutBounds ::=
  --     $$->$$ TypeSpecificationWithoutBounds
  | .ReturnTypeWithoutBounds =>
    seq [text "->", name .TypeSpecificationWithoutBounds]
  -- expressions.fls_tjyexqrx0fx5.syntax:
  -- ClosureParameterList ::=
  --     ClosureParameter ($$,$$ ClosureParameter)* $$,$$?
  | .ClosureParameterList =>
    seq [name .ClosureParameter, any (seq [text ",", name .ClosureParameter]), optional (text ",")]
  -- expressions.fls_tjyexqrx0fx5.syntax:
  -- ClosureParameter ::=
  --     OuterAttributeOrDoc* PatternWithoutAlternation TypeAscription?
  | .ClosureParameter =>
    seq [any (name .OuterAttributeOrDoc), name .PatternWithoutAlternation, optional (name .TypeAscription)]
  -- expressions.fls_rr908hgunja7.syntax:
  -- LoopExpression ::=
  --     Label? LoopContent
  | .LoopExpression =>
    seq [optional (name .Label), name .LoopContent]
  -- expressions.fls_rr908hgunja7.syntax:
  -- Label ::=
  --     $$'$$ NonKeywordIdentifier $$:$$
  | .Label =>
    seq [text "'", name .NonKeywordIdentifier, text ":"]
  -- expressions.fls_rr908hgunja7.syntax:
  -- LoopContent ::=
  --     ForLoopExpression
  --   | InfiniteLoopExpression
  --   | WhileLetLoopExpression
  --   | WhileLoopExpression
  | .LoopContent =>
    choice [name .ForLoopExpression, name .InfiniteLoopExpression, name .WhileLetLoopExpression, name .WhileLoopExpression]
  -- expressions.fls_rr908hgunja7.syntax:
  -- LoopBody ::=
  --     BlockExpression
  | .LoopBody =>
    name .BlockExpression
  -- expressions.fls_onfyolkcbeh3.syntax:
  -- ForLoopExpression ::=
  --     $$for$$ Pattern $$in$$ SubjectExpression LoopBody
  | .ForLoopExpression =>
    seq [text "for", name .Pattern, text "in", name .SubjectExpression, name .LoopBody]
  -- expressions.fls_sf4qnd43z2wc.syntax:
  -- InfiniteLoopExpression ::=
  --     $$loop$$ LoopBody
  | .InfiniteLoopExpression =>
    seq [text "loop", name .LoopBody]
  -- expressions.fls_5jjm1kt43axd.syntax:
  -- WhileLoopExpression ::=
  --     $$while$$ IterationExpression LoopBody
  | .WhileLoopExpression =>
    seq [text "while", name .IterationExpression, name .LoopBody]
  -- expressions.fls_5jjm1kt43axd.syntax:
  -- IterationExpression ::=
  --     SubjectExpression
  | .IterationExpression =>
    name .SubjectExpression
  -- expressions.fls_m6kd5i9dy8dx.syntax:
  -- WhileLetLoopExpression ::=
  --     $$while$$ $$let$$ Pattern $$=$$ SubjectLetExpression LoopBody
  | .WhileLetLoopExpression =>
    seq [text "while", text "let", name .Pattern, text "=", name .SubjectLetExpression, name .LoopBody]
  -- expressions.fls_uusi0zej55is.syntax:
  -- LabelIndication ::=
  --     $$'$$ NonKeywordIdentifier
  | .LabelIndication =>
    seq [text "'", name .NonKeywordIdentifier]
  -- expressions.fls_jr4tpuyksr75.syntax:
  -- BreakExpression ::=
  --     $$break$$ LabelIndication? Operand?
  | .BreakExpression =>
    seq [text "break", optional (name .LabelIndication), optional (name .Operand)]
  -- expressions.fls_sjwrlwvpulp.syntax:
  -- ContinueExpression ::=
  --     $$continue$$ LabelIndication?
  | .ContinueExpression =>
    seq [text "continue", optional (name .LabelIndication)]
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeExpression ::=
  --     RangeFromExpression
  --   | RangeFromToExpression
  --   | RangeFullExpression
  --   | RangeInclusiveExpression
  --   | RangeToExpression
  --   | RangeToInclusiveExpression
  | .RangeExpression =>
    choice [name .RangeFromExpression, name .RangeFromToExpression, name .RangeFullExpression, name .RangeInclusiveExpression, name .RangeToExpression, name .RangeToInclusiveExpression]
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeFromExpression ::=
  --     RangeExpressionLowBound $$..$$
  | .RangeFromExpression =>
    seq [name .RangeExpressionLowBound, text ".."]
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeFromToExpression ::=
  --     RangeExpressionLowBound $$..$$ RangeExpressionHighBound
  | .RangeFromToExpression =>
    seq [name .RangeExpressionLowBound, text "..", name .RangeExpressionHighBound]
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeFullExpression ::=
  --     $$..$$
  | .RangeFullExpression =>
    text ".."
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeInclusiveExpression ::=
  --     RangeExpressionLowBound $$..=$$ RangeExpressionHighBound
  | .RangeInclusiveExpression =>
    seq [name .RangeExpressionLowBound, text "..=", name .RangeExpressionHighBound]
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeToExpression ::=
  --     $$..$$ RangeExpressionHighBound
  | .RangeToExpression =>
    seq [text "..", name .RangeExpressionHighBound]
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeToInclusiveExpression ::=
  --     $$..=$$ RangeExpressionHighBound
  | .RangeToInclusiveExpression =>
    seq [text "..=", name .RangeExpressionHighBound]
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeExpressionLowBound ::=
  --     Operand
  | .RangeExpressionLowBound =>
    name .Operand
  -- expressions.fls_18swodqqzadj.syntax:
  -- RangeExpressionHighBound ::=
  --     Operand
  | .RangeExpressionHighBound =>
    name .Operand
  -- expressions.fls_mkut7gut49gi.syntax:
  -- IfExpression ::=
  --     $$if$$ SubjectExpression BlockExpression ElseExpression?
  | .IfExpression =>
    seq [text "if", name .SubjectExpression, name .BlockExpression, optional (name .ElseExpression)]
  -- expressions.fls_mkut7gut49gi.syntax:
  -- ElseExpression ::=
  --     $$else$$ (BlockExpression | IfExpression | IfLetExpression)
  | .ElseExpression =>
    seq [text "else", choice [name .BlockExpression, name .IfExpression, name .IfLetExpression]]
  -- expressions.fls_p0t1ch115tra.syntax:
  -- IfLetExpression ::=
  --     $$if$$ $$let$$ Pattern $$=$$ SubjectLetExpression BlockExpression
  --       ElseExpression?
  | .IfLetExpression =>
    seq [text "if", text "let", name .Pattern, text "=", name .SubjectLetExpression, name .BlockExpression, optional (name .ElseExpression)]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchExpression ::=
  --     $$match$$ SubjectExpression $${$$
  --       InnerAttributeOrDoc*
  --       MatchArmList?
  --     $$}$$
  | .MatchExpression =>
    seq [text "match", name .SubjectExpression, text "{", any (name .InnerAttributeOrDoc), optional (name .MatchArmList), text "}"]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmList ::=
  --     IntermediateMatchArm* FinalMatchArm
  | .MatchArmList =>
    seq [any (name .IntermediateMatchArm), name .FinalMatchArm]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- IntermediateMatchArm ::=
  --     MatchArmMatcher $$=>$$
  --       $$($$ ExpressionWithBlock $$,$$? | ExpressionWithoutBlock $$,$$ $$)$$
  | .IntermediateMatchArm =>
    choice [seq [name .MatchArmMatcher, text "=>", text "(", name .ExpressionWithBlock, optional (text ",")], seq [name .ExpressionWithoutBlock, text ",", text ")"]]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- FinalMatchArm ::=
  --     MatchArmMatcher $$=>$$ Operand $$,$$?
  | .FinalMatchArm =>
    seq [name .MatchArmMatcher, text "=>", name .Operand, optional (text ",")]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmMatcher ::=
  --     OuterAttributeOrDoc* Pattern MatchArmGuard?
  | .MatchArmMatcher =>
    seq [any (name .OuterAttributeOrDoc), name .Pattern, optional (name .MatchArmGuard)]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmGuard ::=
  --     $$if$$ MatchArmGuardConditions
  | .MatchArmGuard =>
    seq [text "if", name .MatchArmGuardConditions]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmGuardConditions ::=
  --     MatchArmGuardChain
  --   | MatchArmGuardOperand
  | .MatchArmGuardConditions =>
    choice [name .MatchArmGuardChain, name .MatchArmGuardOperand]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmGuardChain ::=
  --     MatchArmGuardCondition ($$&&$$ MatchArmGuardCondition)*
  | .MatchArmGuardChain =>
    seq [name .MatchArmGuardCondition, any (seq [text "&&", name .MatchArmGuardCondition])]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmGuardCondition ::=
  --     MatchArmGuardConditionOperand
  --   | MatchArmGuardLetPattern
  | .MatchArmGuardCondition =>
    choice [name .MatchArmGuardConditionOperand, name .MatchArmGuardLetPattern]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmGuardLetPattern ::=
  --     $$let$$ Pattern $$=$$ MatchArmGuardScrutinee
  | .MatchArmGuardLetPattern =>
    seq [text "let", name .Pattern, text "=", name .MatchArmGuardScrutinee]
  -- expressions.fls_e5td0fa92fay.syntax:
  -- MatchArmGuardOperand ::=
  --     Operand
  | .MatchArmGuardOperand =>
    name .Operand
  -- expressions.fls_8l74abhlxzdl.syntax:
  -- ReturnExpression ::=
  --     $$return$$ Expression?
  | .ReturnExpression =>
    seq [text "return", optional (name .Expression)]
  -- expressions.fls_hyrbmfmf6r8g.syntax:
  -- AwaitExpression ::=
  --     FutureOperand $$.$$ $$await$$
  | .AwaitExpression =>
    seq [name .FutureOperand, text ".", text "await"]
  -- expressions.fls_hyrbmfmf6r8g.syntax:
  -- FutureOperand ::=
  --     Operand
  | .FutureOperand =>
    name .Operand
  -- ffi.fls_usgd0xlijoxv.syntax:
  -- AbiSpecification ::=
  --     $$extern$$ AbiKind?
  | .AbiSpecification =>
    seq [text "extern", optional (name .AbiKind)]
  -- ffi.fls_usgd0xlijoxv.syntax:
  -- AbiKind ::=
  --     RawStringLiteral
  --   | StringLiteral
  | .AbiKind =>
    choice [name .RawStringLiteral, name .StringLiteral]
  -- ffi.fls_tmoh3y9oyqsy.syntax:
  -- ExternalBlock ::=
  --     $$unsafe$$? $$extern$$ AbiKind? $${$$
  --       InnerAttributeOrDoc*
  --       ExternItem*
  --     $$}$$
  | .ExternalBlock =>
    seq [optional (text "unsafe"), text "extern", optional (name .AbiKind), text "{", any (name .InnerAttributeOrDoc), any (name .ExternItem), text "}"]
  -- ffi.fls_tmoh3y9oyqsy.syntax:
  -- ExternItem ::=
  --     OuterAttributeOrDoc* (ExternalItemWithVisibility | TerminatedMacroInvocation)
  | .ExternItem =>
    seq [any (name .OuterAttributeOrDoc), choice [name .ExternalItemWithVisibility, name .TerminatedMacroInvocation]]
  -- ffi.fls_tmoh3y9oyqsy.syntax:
  -- ExternalItemWithVisibility ::=
  --     VisibilityModifier? (
  --         FunctionDeclaration
  --       | StaticDeclaration
  --     )
  | .ExternalItemWithVisibility =>
    seq [optional (name .VisibilityModifier), choice [name .FunctionDeclaration, name .StaticDeclaration]]
  -- functions.syntax:
  -- FunctionDeclaration ::=
  --     FunctionQualifierList $$fn$$ Name GenericParameterList? $$($$ FunctionParameterList? $$)$$ ReturnType? WhereClause? (FunctionBody | $$;$$)
  | .FunctionDeclaration =>
    seq [name .FunctionQualifierList, text "fn", name .Name, optional (name .GenericParameterList), text "(", optional (name .FunctionParameterList), text ")", optional (name .ReturnType), optional (name .WhereClause), choice [name .FunctionBody, text ";"]]
  -- functions.syntax:
  -- FunctionQualifierList ::=
  --     $$const$$? $$async$$? ItemSafety? AbiSpecification?
  | .FunctionQualifierList =>
    seq [optional (text "const"), optional (text "async"), optional (name .ItemSafety), optional (name .AbiSpecification)]
  -- functions.syntax:
  -- FunctionParameterList ::=
  --     (FunctionParameter ($$,$$ FunctionParameter)* $$,$$?)
  --   | (SelfParameter ($$,$$ FunctionParameter)* $$,$$?)
  | .FunctionParameterList =>
    choice [seq [name .FunctionParameter, any (seq [text ",", name .FunctionParameter]), optional (text ",")], seq [name .SelfParameter, any (seq [text ",", name .FunctionParameter]), optional (text ",")]]
  -- functions.syntax:
  -- FunctionParameter ::=
  --     OuterAttributeOrDoc* (FunctionParameterCore | VariadicPart | TypeSpecification)
  | .FunctionParameter =>
    seq [any (name .OuterAttributeOrDoc), choice [name .FunctionParameterCore, name .VariadicPart, name .TypeSpecification]]
  -- functions.syntax:
  -- FunctionParameterCore ::=
  --     PatternWithoutAlternation (TypeAscription | ($$:$$ VariadicPart))
  | .FunctionParameterCore =>
    seq [name .PatternWithoutAlternation, choice [name .TypeAscription, seq [text ":", name .VariadicPart]]]
  -- functions.syntax:
  -- ReturnType ::=
  --     $$->$$ TypeSpecification
  | .ReturnType =>
    seq [text "->", name .TypeSpecification]
  -- functions.syntax:
  -- FunctionBody ::=
  --     BlockExpression
  | .FunctionBody =>
    name .BlockExpression
  -- functions.syntax:
  -- SelfParameter ::=
  --     OuterAttributeOrDoc* (ShorthandSelf | TypedSelf)
  | .SelfParameter =>
    seq [any (name .OuterAttributeOrDoc), choice [name .ShorthandSelf, name .TypedSelf]]
  -- functions.syntax:
  -- ShorthandSelf ::=
  --     ($$&$$ LifetimeIndication?)? $$mut$$? $$self$$
  | .ShorthandSelf =>
    seq [optional (seq [text "&", optional (name .LifetimeIndication)]), optional (text "mut"), text "self"]
  -- functions.syntax:
  -- TypedSelf ::=
  --     $$mut$$? $$self$$ TypeAscription
  | .TypedSelf =>
    seq [optional (text "mut"), text "self", name .TypeAscription]
  -- functions.fls_mtPH3Q90xNwE.syntax:
  -- VariadicPart ::=
  --     $$...$$
  | .VariadicPart =>
    text "..."
  -- generics.fls_vhpwge5123cm.syntax:
  -- GenericParameterList ::=
  --     $$<$$ (GenericParameter ($$,$$ GenericParameter)* $$,$$?)? $$>$$
  | .GenericParameterList =>
    seq [text "<", optional (seq [name .GenericParameter, any (seq [text ",", name .GenericParameter]), optional (text ",")]), text ">"]
  -- generics.fls_vhpwge5123cm.syntax:
  -- GenericParameter ::=
  --     OuterAttributeOrDoc* (
  --         ConstantParameter
  --       | LifetimeParameter
  --       | TypeParameter
  --     )
  | .GenericParameter =>
    seq [any (name .OuterAttributeOrDoc), choice [name .ConstantParameter, name .LifetimeParameter, name .TypeParameter]]
  -- generics.fls_vhpwge5123cm.syntax:
  -- ConstantParameter ::=
  --    $$const$$ Name TypeAscription ($$=$$ ConstantParameterInitializer)?
  | .ConstantParameter =>
    seq [text "const", name .Name, name .TypeAscription, optional (seq [text "=", name .ConstantParameterInitializer])]
  -- generics.fls_vhpwge5123cm.syntax:
  -- ConstantParameterInitializer ::=
  --     BlockExpression
  --   | Identifier
  --   | $$-$$? LiteralExpression
  | .ConstantParameterInitializer =>
    choice [name .BlockExpression, name .Identifier, seq [optional (text "-"), name .LiteralExpression]]
  -- generics.fls_vhpwge5123cm.syntax:
  -- LifetimeParameter ::=
  --     Lifetime ($$:$$ LifetimeIndicationList)?
  | .LifetimeParameter =>
    seq [name .Lifetime, optional (seq [text ":", name .LifetimeIndicationList])]
  -- generics.fls_vhpwge5123cm.syntax:
  -- TypeParameter ::=
  --     Name ($$:$$ TypeBoundList?)? ($$=$$ TypeParameterInitializer)?
  | .TypeParameter =>
    seq [name .Name, optional (seq [text ":", optional (name .TypeBoundList)]), optional (seq [text "=", name .TypeParameterInitializer])]
  -- generics.fls_vhpwge5123cm.syntax:
  -- TypeParameterInitializer ::=
  --     TypeSpecification
  | .TypeParameterInitializer =>
    name .TypeSpecification
  -- generics.fls_7nv8ualeaqe3.syntax:
  -- WhereClause ::=
  --     $$where$$ WhereClausePredicateList
  | .WhereClause =>
    seq [text "where", name .WhereClausePredicateList]
  -- generics.fls_7nv8ualeaqe3.syntax:
  -- WhereClausePredicateList ::=
  --     WhereClausePredicate ($$,$$ WhereClausePredicate)* $$,$$?
  | .WhereClausePredicateList =>
    seq [name .WhereClausePredicate, any (seq [text ",", name .WhereClausePredicate]), optional (text ",")]
  -- generics.fls_7nv8ualeaqe3.syntax:
  -- WhereClausePredicate ::=
  --     LifetimeBoundPredicate
  --   | TypeBoundPredicate
  | .WhereClausePredicate =>
    choice [name .LifetimeBoundPredicate, name .TypeBoundPredicate]
  -- generics.fls_7nv8ualeaqe3.syntax:
  -- LifetimeBoundPredicate ::=
  --    LifetimeIndication $$:$$ LifetimeIndicationList?
  | .LifetimeBoundPredicate =>
    seq [name .LifetimeIndication, text ":", optional (name .LifetimeIndicationList)]
  -- generics.fls_7nv8ualeaqe3.syntax:
  -- TypeBoundPredicate ::=
  --    ForGenericParameterList? TypeSpecification $$:$$ TypeBoundList?
  | .TypeBoundPredicate =>
    seq [optional (name .ForGenericParameterList), name .TypeSpecification, text ":", optional (name .TypeBoundList)]
  -- generics.fls_utuu8mdbuyxm.syntax:
  -- GenericArgumentList ::=
  --     $$<$$ ( GenericArgument ($$,$$ GenericArgument)* $$,$$? )? $$>$$
  | .GenericArgumentList =>
    seq [text "<", optional (seq [name .GenericArgument, any (seq [text ",", name .GenericArgument]), optional (text ",")]), text ">"]
  -- generics.fls_utuu8mdbuyxm.syntax:
  -- GenericArgument ::=
  --     BindingArgument
  --   | BindingBoundArgument
  --   | ConstantArgument
  --   | LifetimeArgument
  --   | TypeArgument
  | .GenericArgument =>
    choice [name .BindingArgument, name .BindingBoundArgument, name .ConstantArgument, name .LifetimeArgument, name .TypeArgument]
  -- generics.fls_utuu8mdbuyxm.syntax:
  -- BindingArgument ::=
  --     Identifier $$=$$ TypeSpecification
  | .BindingArgument =>
    seq [name .Identifier, text "=", name .TypeSpecification]
  -- generics.fls_utuu8mdbuyxm.syntax:
  -- BindingBoundArgument ::=
  --     Identifier $$:$$ TypeBoundList
  | .BindingBoundArgument =>
    seq [name .Identifier, text ":", name .TypeBoundList]
  -- generics.fls_utuu8mdbuyxm.syntax:
  -- ConstantArgument ::=
  --     BlockExpression
  --   | $$-$$? LiteralExpression
  --   | Identifier
  | .ConstantArgument =>
    choice [name .BlockExpression, seq [optional (text "-"), name .LiteralExpression], name .Identifier]
  -- generics.fls_utuu8mdbuyxm.syntax:
  -- LifetimeArgument ::=
  --     LifetimeIndication
  | .LifetimeArgument =>
    name .LifetimeIndication
  -- generics.fls_utuu8mdbuyxm.syntax:
  -- TypeArgument ::=
  --     TypeSpecification
  | .TypeArgument =>
    name .TypeSpecification
  -- implementations.syntax:
  -- Implementation ::=
  --     InherentImplementation
  --   | TraitImplementation
  | .Implementation =>
    choice [name .InherentImplementation, name .TraitImplementation]
  -- implementations.syntax:
  -- InherentImplementation ::=
  --     $$impl$$ GenericParameterList? ImplementingType WhereClause? ImplementationBody
  | .InherentImplementation =>
    seq [text "impl", optional (name .GenericParameterList), name .ImplementingType, optional (name .WhereClause), name .ImplementationBody]
  -- implementations.syntax:
  -- TraitImplementation ::=
  --     $$unsafe$$? $$impl$$ GenericParameterList? $$!$$? ImplementedTrait $$for$$ ImplementingType WhereClause? ImplementationBody
  | .TraitImplementation =>
    seq [optional (text "unsafe"), text "impl", optional (name .GenericParameterList), optional (text "!"), name .ImplementedTrait, text "for", name .ImplementingType, optional (name .WhereClause), name .ImplementationBody]
  -- implementations.syntax:
  -- ImplementingType ::=
  --     TypeSpecification
  | .ImplementingType =>
    name .TypeSpecification
  -- implementations.syntax:
  -- ImplementedTrait ::=
  --     TypePath
  | .ImplementedTrait =>
    name .TypePath
  -- implementations.syntax:
  -- ImplementationBody ::=
  --     $${$$
  --       InnerAttributeOrDoc*
  --       AssociatedItem*
  --     $$}$$
  | .ImplementationBody =>
    seq [text "{", any (name .InnerAttributeOrDoc), any (name .AssociatedItem), text "}"]
  -- inline-assembly.fls_j9l8wn6wgm06.syntax:
  -- RegisterName ::=
  --     $$"$$ ExplicitRegisterName $$"$$
  --   | RegisterClassName
  | .RegisterName =>
    choice [seq [text "\"", name .ExplicitRegisterName, text "\""], name .RegisterClassName]
  -- inline-assembly.fls_j9l8wn6wgm06.syntax:
  -- ExplicitRegisterName ::=
  --     $$a$$[$$0$$-$$31$$]
  --   | $$ah$$    | $$al$$    | $$ax$$
  --   | $$b$$[$$0$$-$$31$$]
  --   | $$bh$$    | $$bl$$    | $$bp$$    | $$bpl$$   | $$bx$$
  --   | $$ch$$    | $$cl$$    | $$cx$$
  --   | $$d$$[$$0$$-$$31$$]
  --   | $$dh$$    | $$di$$    | $$dil$$   | $$dl$$    | $$dx$$
  --   | $$eax$$   | $$ebp$$   | $$ebx$$   | $$ecx$$   | $$edi$$   | $$edx$$   | $$eip$$   | $$esi$$
  --   | $$esp$$
  --   | $$f$$[$$0$$-$$31$$]
  --   | $$fa$$[$$0$$-$$7$$]
  --   | $$ffr$$   | $$fp$$
  --   | $$fs$$[$$0$$-$$11$$]
  --   | $$ft$$[$$0$$-$$11$$]
  --   | $$gp$$
  --   | $$h$$[$$0$$-$$31$$]
  --   | $$ip$$
  --   | $$k$$[$$0$$-$$7$$]
  --   | $$lr$$
  --   | $$m$$[$$0$$-$$7$$]
  --   | $$p$$[$$0$$-$$15$$]
  --   | $$pc$$
  --   | $$q$$[$$0$$-$$31$$]
  --   | $$r$$[$$0$$-$$15$$]
  --   | $$r$$[$$8$$-$$15$$]$$d$$
  --   | $$r$$[$$8$$-$$15$$]$$w$$
  --   | $$ra$$    | $$rax$$
  --   | $$rb$$[$$8$$-$$15$$]
  --   | $$rbp$$   | $$rbx$$   | $$rcx$$
  --   | $$rdi$$   | $$rdx$$   | $$rfp$$   | $$rip$$   | $$rsi$$   | $$rsp$$
  --   | $$s$$[$$0$$-$$31$$]
  --   | $$si$$    | $$sil$$   | $$sl$$    | $$sp$$    | $$spl$$
  --   | $$st($$[$$0$$-$$7$$]$$)$$
  --   | $$t$$[$$0$$-$$6$$]
  --   | $$tmm$$[$$0$$-$$7$$]
  --   | $$tp$$
  --   | $$v$$[$$0$$-$$31$$]
  --   | $$w$$[$$0$$-$$31$$]
  --   | $$wsp$$   | $$wzr$$
  --   | $$x$$[$$0$$-$$31$$]
  --   | $$xmm$$[$$0$$-$$31$$]
  --   | $$xzr$$
  --   | $$ymm$$[$$0$$-$$31$$]
  --   | $$zero$$
  --   | $$zmm$$[$$0$$-$$31$$]
  | .ExplicitRegisterName =>
    choice [seq [text "a", number 0 31], text "ah", text "al", text "ax", seq [text "b", number 0 31], text "bh", text "bl", text "bp", text "bpl", text "bx", text "ch", text "cl", text "cx", seq [text "d", number 0 31], text "dh", text "di", text "dil", text "dl", text "dx", text "eax", text "ebp", text "ebx", text "ecx", text "edi", text "edx", text "eip", text "esi", text "esp", seq [text "f", number 0 31], seq [text "fa", range '0' '7'], text "ffr", text "fp", seq [text "fs", number 0 11], seq [text "ft", number 0 11], text "gp", seq [text "h", number 0 31], text "ip", seq [text "k", range '0' '7'], text "lr", seq [text "m", range '0' '7'], seq [text "p", number 0 15], text "pc", seq [text "q", number 0 31], seq [text "r", number 0 15], seq [text "r", number 8 15, text "d"], seq [text "r", number 8 15, text "w"], text "ra", text "rax", seq [text "rb", number 8 15], text "rbp", text "rbx", text "rcx", text "rdi", text "rdx", text "rfp", text "rip", text "rsi", text "rsp", seq [text "s", number 0 31], text "si", text "sil", text "sl", text "sp", text "spl", seq [text "st(", range '0' '7', text ")"], seq [text "t", range '0' '6'], seq [text "tmm", range '0' '7'], text "tp", seq [text "v", number 0 31], seq [text "w", number 0 31], text "wsp", text "wzr", seq [text "x", number 0 31], seq [text "xmm", number 0 31], text "xzr", seq [text "ymm", number 0 31], text "zero", seq [text "zmm", number 0 31]]
  -- inline-assembly.fls_pz2ioqchjtym.syntax:
  -- RegisterClassName ::=
  --     $$dreg$$
  --   | $$dreg_low16$$
  --   | $$dreg_low8$$
  --   | $$freg$$
  --   | $$kreg$$
  --   | $$kreg0$$
  --   | $$mmx_reg$$
  --   | $$preg$$
  --   | $$qreg$$
  --   | $$qreg_low4$$
  --   | $$qreg_low8$$
  --   | $$reg$$
  --   | $$reg_abcd$$
  --   | $$reg_byte$$
  --   | $$sreg$$
  --   | $$sreg_low16$$
  --   | $$tmm_reg$$
  --   | $$vreg$$
  --   | $$vreg_low16$$
  --   | $$x86_reg$$
  --   | $$xmm_reg$$
  --   | $$ymm_reg$$
  --   | $$zmm_reg$$
  | .RegisterClassName =>
    choice [text "dreg", text "dreg_low16", text "dreg_low8", text "freg", text "kreg", text "kreg0", text "mmx_reg", text "preg", text "qreg", text "qreg_low4", text "qreg_low8", text "reg", text "reg_abcd", text "reg_byte", text "sreg", text "sreg_low16", text "tmm_reg", text "vreg", text "vreg_low16", text "x86_reg", text "xmm_reg", text "ymm_reg", text "zmm_reg"]
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- RegisterArgument ::=
  --     (Identifier $$=$$)? ( DirectionModifier $$($$ RegisterName $$)$$ )? RegisterExpression
  | .RegisterArgument =>
    seq [optional (seq [name .Identifier, text "="]), optional (seq [name .DirectionModifier, text "(", name .RegisterName, text ")"]), name .RegisterExpression]
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- DirectionModifier ::=
  --     $$in$$
  --   | $$inlateout$$
  --   | $$inout$$
  --   | $$lateout$$
  --   | $$out$$
  | .DirectionModifier =>
    choice [text "in", text "inlateout", text "inout", text "lateout", text "out"]
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- RegisterExpression ::=
  --     InputOutputRegisterExpression
  --   | SimpleRegisterExpression
  --   | ConstRegisterExpression
  --   | SymPathExpression
  | .RegisterExpression =>
    choice [name .InputOutputRegisterExpression, name .SimpleRegisterExpression, name .ConstRegisterExpression, name .SymPathExpression]
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- InputOutputRegisterExpression ::=
  --     InputRegisterExpression $$=>$$ OutputRegisterExpression
  --   | InputRegisterExpression $$=>$$ UnderscoreExpression
  | .InputOutputRegisterExpression =>
    choice [seq [name .InputRegisterExpression, text "=>", name .OutputRegisterExpression], seq [name .InputRegisterExpression, text "=>", name .UnderscoreExpression]]
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- InputRegisterExpression ::=
  --     Expression
  | .InputRegisterExpression =>
    name .Expression
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- OutputRegisterExpression ::=
  --     Expression
  | .OutputRegisterExpression =>
    name .Expression
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- SimpleRegisterExpression ::=
  --     Expression
  --   | UnderscoreExpression
  | .SimpleRegisterExpression =>
    choice [name .Expression, name .UnderscoreExpression]
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- ConstRegisterExpression ::=
  --     $$const$$ Expression
  | .ConstRegisterExpression =>
    seq [text "const", name .Expression]
  -- inline-assembly.fls_hejgghwzblf.syntax:
  -- SymPathExpression ::=
  --     $$sym$$ PathExpression
  | .SymPathExpression =>
    seq [text "sym", name .PathExpression]
  -- inline-assembly.fls_e0896uk0mdyl.syntax:
  -- AssemblyCodeBlock ::=
  --     AssemblyTemplate ($$,$$ AssemblyTemplate)*
  | .AssemblyCodeBlock =>
    seq [name .AssemblyTemplate, any (seq [text ",", name .AssemblyTemplate])]
  -- inline-assembly.fls_e0896uk0mdyl.syntax:
  -- AssemblyTemplate ::=
  --     OuterAttribute* AssemblyInstruction
  | .AssemblyTemplate =>
    seq [any (name .OuterAttribute), name .AssemblyInstruction]
  -- inline-assembly.fls_e0896uk0mdyl.syntax:
  -- AssemblyInstruction ::=
  --     StringLiteral
  | .AssemblyInstruction =>
    name .StringLiteral
  -- inline-assembly.fls_a3joqzqp1v9d.syntax:
  -- AbiClobber ::=
  --     $$clobber_abi$$ $$($$ AbiKindList $$)$$
  | .AbiClobber =>
    seq [text "clobber_abi", text "(", name .AbiKindList, text ")"]
  -- inline-assembly.fls_a3joqzqp1v9d.syntax:
  -- AbiKindList ::=
  --     AbiKind ($$,$$ AbiKind)* $$,$$?
  | .AbiKindList =>
    seq [name .AbiKind, any (seq [text ",", name .AbiKind]), optional (text ",")]
  -- inline-assembly.fls_ylli0ortyegk.syntax:
  -- AssemblyOption ::=
  --     $$options$$ $$($$ OptionList $$)$$
  | .AssemblyOption =>
    seq [text "options", text "(", name .OptionList, text ")"]
  -- inline-assembly.fls_ylli0ortyegk.syntax:
  -- OptionList ::=
  --     Option ($$,$$ Option)* $$,$$?
  | .OptionList =>
    seq [name .Option, any (seq [text ",", name .Option]), optional (text ",")]
  -- inline-assembly.fls_ylli0ortyegk.syntax:
  -- Option ::=
  --     $$att_syntax$$
  --   | $$nomem$$
  --   | $$noreturn$$
  --   | $$nostack$$
  --   | $$preserves_flags$$
  --   | $$pure$$
  --   | $$raw$$
  --   | $$readonly$$
  | .Option =>
    choice [text "att_syntax", text "nomem", text "noreturn", text "nostack", text "preserves_flags", text "pure", text "raw", text "readonly"]
  -- inline-assembly.fls_qezwyridmjob.syntax:
  -- AsmArguments ::=
  --     $$($$ AssemblyCodeBlock ($$,$$ LabelBlock)? ($$,$$ AssemblyAttributeRegisterArgument)* ($$,$$ AssemblyAttributeAbiClobber)* ($$,$$ AssemblyAttributeAssemblyOption)* $$,$$? $$)$$
  | .AsmArguments =>
    seq [text "(", name .AssemblyCodeBlock, optional (seq [text ",", name .LabelBlock]), any (seq [text ",", name .AssemblyAttributeRegisterArgument]), any (seq [text ",", name .AssemblyAttributeAbiClobber]), any (seq [text ",", name .AssemblyAttributeAssemblyOption]), optional (text ","), text ")"]
  -- inline-assembly.fls_qezwyridmjob.syntax:
  -- GlobalAsmArguments ::=
  --     $$($$ AssemblyCodeBlock ($$,$$ AssemblyAttributeRegisterArgument)* ($$,$$ AssemblyAttributeAssemblyOption)* $$,$$? $$)$$
  | .GlobalAsmArguments =>
    seq [text "(", name .AssemblyCodeBlock, any (seq [text ",", name .AssemblyAttributeRegisterArgument]), any (seq [text ",", name .AssemblyAttributeAssemblyOption]), optional (text ","), text ")"]
  -- inline-assembly.fls_qezwyridmjob.syntax:
  -- AssemblyAttributeRegisterArgument ::=
  --     OuterAttribute* RegisterArgument
  | .AssemblyAttributeRegisterArgument =>
    seq [any (name .OuterAttribute), name .RegisterArgument]
  -- inline-assembly.fls_qezwyridmjob.syntax:
  -- AssemblyAttributeAbiClobber ::=
  --     OuterAttribute* AbiClobber
  | .AssemblyAttributeAbiClobber =>
    seq [any (name .OuterAttribute), name .AbiClobber]
  -- inline-assembly.fls_qezwyridmjob.syntax:
  -- AssemblyAttributeAssemblyOption ::=
  --     OuterAttribute* AssemblyOption
  | .AssemblyAttributeAssemblyOption =>
    seq [any (name .OuterAttribute), name .AssemblyOption]
  -- inline-assembly.fls_qezwyridmjob.syntax:
  -- LabelBlock ::=
  --     $$block$$ $${$$ StatementList $$}$$
  | .LabelBlock =>
    seq [text "block", text "{", name .StatementList, text "}"]
  -- items.syntax:
  -- Item ::=
  --     OuterAttributeOrDoc* (ItemWithVisibility | MacroItem)
  | .Item =>
    seq [any (name .OuterAttributeOrDoc), choice [name .ItemWithVisibility, name .MacroItem]]
  -- items.syntax:
  -- ItemWithVisibility ::=
  --     VisibilityModifier? (
  --         ConstantDeclaration
  --       | EnumDeclaration
  --       | ExternalBlock
  --       | ExternalCrateImport
  --       | FunctionDeclaration
  --       | Implementation
  --       | ModuleDeclaration
  --       | StaticDeclaration
  --       | StructDeclaration
  --       | TraitDeclaration
  --       | TypeAliasDeclaration
  --       | UnionDeclaration
  --       | UseImport
  --     )
  | .ItemWithVisibility =>
    seq [optional (name .VisibilityModifier), choice [name .ConstantDeclaration, name .EnumDeclaration, name .ExternalBlock, name .ExternalCrateImport, name .FunctionDeclaration, name .Implementation, name .ModuleDeclaration, name .StaticDeclaration, name .StructDeclaration, name .TraitDeclaration, name .TypeAliasDeclaration, name .UnionDeclaration, name .UseImport]]
  -- items.syntax:
  -- MacroItem ::=
  --     MacroRulesDeclaration
  --   | TerminatedMacroInvocation
  | .MacroItem =>
    choice [name .MacroRulesDeclaration, name .TerminatedMacroInvocation]
  -- items.syntax:
  -- ItemSafety ::=
  --     $$unsafe$$
  --   | $$safe$$
  | .ItemSafety =>
    choice [text "unsafe", text "safe"]
  -- lexical-elements.fls_fgnllgz5k3e6.syntax:
  -- LexicalElement ::=
  --     Comment
  --   | Identifier
  --   | Keyword
  --   | Literal
  --   | Punctuation
  | .LexicalElement =>
    choice [name .Comment, name .Identifier, name .Keyword, name .Literal, name .Punctuation]
  -- lexical-elements.fls_fgnllgz5k3e6.syntax:
  -- Punctuation ::=
  --     Delimiter
  --   | $$+$$
  --   | $$-$$
  --   | $$*$$
  --   | $$/$$
  --   | $$%$$
  --   | $$^$$
  --   | $$!$$
  --   | $$&$$
  --   | $$|$$
  --   | $$&&$$
  --   | $$||$$
  --   | $$<<$$
  --   | $$>>$$
  --   | $$+=$$
  --   | $$-=$$
  --   | $$*=$$
  --   | $$/=$$
  --   | $$%=$$
  --   | $$^=$$
  --   | $$&=$$
  --   | $$|=$$
  --   | $$<<=$$
  --   | $$>>=$$
  --   | $$=$$
  --   | $$==$$
  --   | $$!=$$
  --   | $$>$$
  --   | $$<$$
  --   | $$>=$$
  --   | $$<=$$
  --   | $$@$$
  --   | $$_$$
  --   | $$.$$
  --   | $$..$$
  --   | $$...$$
  --   | $$..=$$
  --   | $$,$$
  --   | $$;$$
  --   | $$:$$
  --   | $$::$$
  --   | $$->$$
  --   | $$=>$$
  --   | $$#$$
  --   | $$$$$
  --   | $$?$$
  --   | $$~$$
  | .Punctuation =>
    choice [name .Delimiter, text "+", text "-", text "*", text "/", text "%", text "^", text "!", text "&", text "|", text "&&", text "||", text "<<", text ">>", text "+=", text "-=", text "*=", text "/=", text "%=", text "^=", text "&=", text "|=", text "<<=", text ">>=", text "=", text "==", text "!=", text ">", text "<", text ">=", text "<=", text "@", text "_", text ".", text "..", text "...", text "..=", text ",", text ";", text ":", text "::", text "->", text "=>", text "#", text "$", text "?", text "~"]
  -- lexical-elements.fls_fgnllgz5k3e6.syntax:
  -- Delimiter ::=
  --     $${$$
  --   | $$}$$
  --   | $$[$$
  --   | $$]$$
  --   | $$($$
  --   | $$)$$
  | .Delimiter =>
    choice [text "{", text "}", text "[", text "]", text "(", text ")"]
  -- lexical-elements.fls_21vnag69kbwe.syntax:
  -- Identifier ::=
  --     NonKeywordIdentifier
  --   | RawIdentifier
  | .Identifier =>
    choice [name .NonKeywordIdentifier, name .RawIdentifier]
  -- lexical-elements.fls_21vnag69kbwe.syntax:
  -- IdentifierList ::=
  --     Identifier ($$,$$ Identifier)* $$,$$?
  | .IdentifierList =>
    seq [name .Identifier, any (seq [text ",", name .Identifier]), optional (text ",")]
  -- lexical-elements.fls_21vnag69kbwe.syntax:
  -- NonKeywordIdentifier ::=
  --     PureIdentifier
  --   | WeakKeyword
  | .NonKeywordIdentifier =>
    choice [name .PureIdentifier, name .WeakKeyword]
  -- lexical-elements.fls_21vnag69kbwe.syntax:
  -- RawIdentifier ::=
  --     $$r#$$ (PureIdentifier | RawIdentifierKeyword)
  | .RawIdentifier =>
    seq [text "r#", choice [name .PureIdentifier, name .RawIdentifierKeyword]]
  -- lexical-elements.fls_21vnag69kbwe.syntax:
  -- PureIdentifier ::=
  --     XID_Start XID_Continue*
  --   | $$_$$ XID_Continue+
  | .PureIdentifier =>
    choice [seq [name .XID_Start, any (name .XID_Continue)], seq [text "_", some (name .XID_Continue)]]
  -- lexical-elements.fls_21vnag69kbwe.syntax:
  -- IdentifierOrUnderscore ::=
  --     Identifier
  --   | $$_$$
  | .IdentifierOrUnderscore =>
    choice [name .Identifier, text "_"]
  -- lexical-elements.fls_21vnag69kbwe.syntax:
  -- Renaming ::=
  --     $$as$$ IdentifierOrUnderscore
  | .Renaming =>
    seq [text "as", name .IdentifierOrUnderscore]
  -- lexical-elements.fls_nrkd5wpi64oo.syntax:
  -- Literal ::=
  --     BooleanLiteral
  --   | ByteLiteral
  --   | ByteStringLiteral
  --   | CStringLiteral
  --   | CharacterLiteral
  --   | NumericLiteral
  --   | StringLiteral
  | .Literal =>
    choice [name .BooleanLiteral, name .ByteLiteral, name .ByteStringLiteral, name .CStringLiteral, name .CharacterLiteral, name .NumericLiteral, name .StringLiteral]
  -- lexical-elements.fls_2ifjqwnw03ms.syntax:
  -- ByteLiteral ::=
  --     $$b'$$ ByteContent $$'$$
  | .ByteLiteral =>
    seq [text "b'", name .ByteContent, text "'"]
  -- lexical-elements.fls_2ifjqwnw03ms.syntax:
  -- ByteContent ::=
  --     ByteCharacter
  --   | ByteEscape
  | .ByteContent =>
    choice [name .ByteCharacter, name .ByteEscape]
  -- lexical-elements.fls_2ifjqwnw03ms.syntax:
  -- ByteEscape ::=
  --     $$\0$$
  --   | $$\"$$
  --   | $$\'$$
  --   | $$\t$$
  --   | $$\n$$
  --   | $$\r$$
  --   | $$\\$$
  --   | $$\x$$ OctalDigit HexadecimalDigit
  | .ByteEscape =>
    choice [text "\\0", text "\\\"", text "\\'", text "\\t", text "\\n", text "\\r", text "\\\\", seq [text "\\x", name .OctalDigit, name .HexadecimalDigit]]
  -- lexical-elements.fls_fqaffyrjob7v.syntax:
  -- ByteStringLiteral ::=
  --     RawByteStringLiteral
  --   | SimpleByteStringLiteral
  | .ByteStringLiteral =>
    choice [name .RawByteStringLiteral, name .SimpleByteStringLiteral]
  -- lexical-elements.fls_msbaxfC09VkK.syntax:
  -- SimpleByteStringLiteral ::=
  --     $$b"$$ SimpleByteStringContent* $$"$$
  | .SimpleByteStringLiteral =>
    seq [text "b\"", any (name .SimpleByteStringContent), text "\""]
  -- lexical-elements.fls_msbaxfC09VkK.syntax:
  -- SimpleByteStringContent ::=
  --     ByteEscape
  --   | SimpleByteStringCharacter
  --   | StringContinuation
  | .SimpleByteStringContent =>
    choice [name .ByteEscape, name .SimpleByteStringCharacter, name .StringContinuation]
  -- lexical-elements.fls_jps9102q0qfi.syntax:
  -- RawByteStringLiteral ::=
  --     $$br$$ RawByteStringContent
  | .RawByteStringLiteral =>
    seq [text "br", name .RawByteStringContent]
  -- lexical-elements.fls_jps9102q0qfi.syntax:
  -- RawByteStringContent ::=
  --     NestedRawByteStringContent
  --   | $$"$$ AsciiCharacter* $$"$$
  | .RawByteStringContent =>
    choice [name .NestedRawByteStringContent, seq [text "\"", any (name .AsciiCharacter), text "\""]]
  -- lexical-elements.fls_jps9102q0qfi.syntax:
  -- NestedRawByteStringContent ::=
  --     $$#$$ RawByteStringContent $$#$$
  | .NestedRawByteStringContent =>
    seq [text "#", name .RawByteStringContent, text "#"]
  -- lexical-elements.fls_U1gHCy16emVe.syntax:
  -- CStringLiteral ::=
  --     RawCStringLiteral
  --   | SimpleCStringLiteral
  | .CStringLiteral =>
    choice [name .RawCStringLiteral, name .SimpleCStringLiteral]
  -- lexical-elements.fls_p090c5oTnElW.syntax:
  -- SimpleCStringLiteral ::=
  --     $$c"$$ SimpleCStringContent* $$"$$
  | .SimpleCStringLiteral =>
    seq [text "c\"", any (name .SimpleCStringContent), text "\""]
  -- lexical-elements.fls_p090c5oTnElW.syntax:
  -- SimpleCStringContent ::=
  --     AsciiEscape
  --   | SimpleStringCharacter
  --   | StringContinuation
  --   | UnicodeEscape
  | .SimpleCStringContent =>
    choice [name .AsciiEscape, name .SimpleStringCharacter, name .StringContinuation, name .UnicodeEscape]
  -- lexical-elements.fls_G4LdypF3rL6i.syntax:
  -- RawCStringLiteral ::=
  --     $$cr$$ RawCStringContent
  | .RawCStringLiteral =>
    seq [text "cr", name .RawCStringContent]
  -- lexical-elements.fls_G4LdypF3rL6i.syntax:
  -- RawCStringContent ::=
  --     NestedRawCStringContent
  --   | $$"$$ ~[$$\r$$]* $$"$$
  | .RawCStringContent =>
    choice [name .NestedRawCStringContent, seq [text "\"", any (except (range '\r' '\r')), text "\""]]
  -- lexical-elements.fls_G4LdypF3rL6i.syntax:
  -- NestedRawCStringContent ::=
  --     $$#$$ RawCStringContent $$#$$
  | .NestedRawCStringContent =>
    seq [text "#", name .RawCStringContent, text "#"]
  -- lexical-elements.fls_hv9jtycp0o1y.syntax:
  -- NumericLiteral ::=
  --     FloatLiteral
  --   | IntegerLiteral
  | .NumericLiteral =>
    choice [name .FloatLiteral, name .IntegerLiteral]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- IntegerLiteral ::=
  --     IntegerContent IntegerSuffix?
  | .IntegerLiteral =>
    seq [name .IntegerContent, optional (name .IntegerSuffix)]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- IntegerContent ::=
  --     BinaryLiteral
  --   | DecimalLiteral
  --   | HexadecimalLiteral
  --   | OctalLiteral
  | .IntegerContent =>
    choice [name .BinaryLiteral, name .DecimalLiteral, name .HexadecimalLiteral, name .OctalLiteral]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- BinaryLiteral ::=
  --     $$0b$$ BinaryDigitOrUnderscore* BinaryDigit BinaryDigitOrUnderscore*
  | .BinaryLiteral =>
    seq [text "0b", any (name .BinaryDigitOrUnderscore), name .BinaryDigit, any (name .BinaryDigitOrUnderscore)]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- BinaryDigitOrUnderscore ::=
  --     BinaryDigit
  --   | $$_$$
  | .BinaryDigitOrUnderscore =>
    choice [name .BinaryDigit, text "_"]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- BinaryDigit ::=
  --     [$$0$$-$$1$$]
  | .BinaryDigit =>
    range '0' '1'
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- DecimalLiteral ::=
  --     DecimalDigit DecimalDigitOrUnderscore*
  | .DecimalLiteral =>
    seq [name .DecimalDigit, any (name .DecimalDigitOrUnderscore)]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- DecimalDigitOrUnderscore ::=
  --     DecimalDigit
  --   | $$_$$
  | .DecimalDigitOrUnderscore =>
    choice [name .DecimalDigit, text "_"]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- DecimalDigit ::=
  --     [$$0$$-$$9$$]
  | .DecimalDigit =>
    range '0' '9'
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- HexadecimalLiteral ::=
  --     $$0x$$ HexadecimalDigitOrUnderscore* HexadecimalDigit HexadecimalDigitOrUnderscore*
  | .HexadecimalLiteral =>
    seq [text "0x", any (name .HexadecimalDigitOrUnderscore), name .HexadecimalDigit, any (name .HexadecimalDigitOrUnderscore)]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- HexadecimalDigitOrUnderscore ::=
  --     HexadecimalDigit
  --   | $$_$$
  | .HexadecimalDigitOrUnderscore =>
    choice [name .HexadecimalDigit, text "_"]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- HexadecimalDigit ::=
  --     [$$0$$-$$9$$ $$a$$-$$f$$ $$A$$-$$F$$]
  | .HexadecimalDigit =>
    choice [range '0' '9', range 'a' 'f', range 'A' 'F']
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- OctalLiteral ::=
  --     $$0o$$ OctalDigitOrUnderscore* OctalDigit OctalDigitOrUnderscore*
  | .OctalLiteral =>
    seq [text "0o", any (name .OctalDigitOrUnderscore), name .OctalDigit, any (name .OctalDigitOrUnderscore)]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- OctalDigitOrUnderscore ::=
  --     OctalDigit
  --   | $$_$$
  | .OctalDigitOrUnderscore =>
    choice [name .OctalDigit, text "_"]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- OctalDigit ::=
  --     [$$0$$-$$7$$]
  | .OctalDigit =>
    range '0' '7'
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- IntegerSuffix ::=
  --     SignedIntegerSuffix
  --   | UnsignedIntegerSuffix
  | .IntegerSuffix =>
    choice [name .SignedIntegerSuffix, name .UnsignedIntegerSuffix]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- SignedIntegerSuffix ::=
  --     $$i8$$
  --   | $$i16$$
  --   | $$i32$$
  --   | $$i64$$
  --   | $$i128$$
  --   | $$isize$$
  | .SignedIntegerSuffix =>
    choice [text "i8", text "i16", text "i32", text "i64", text "i128", text "isize"]
  -- lexical-elements.fls_2ed4axpsy9u0.syntax:
  -- UnsignedIntegerSuffix ::=
  --     $$u8$$
  --   | $$u16$$
  --   | $$u32$$
  --   | $$u64$$
  --   | $$u128$$
  --   | $$usize$$
  | .UnsignedIntegerSuffix =>
    choice [text "u8", text "u16", text "u32", text "u64", text "u128", text "usize"]
  -- lexical-elements.fls_29tlg1vyqay2.syntax:
  -- FloatLiteral ::=
  --     DecimalLiteral $$.$$
  --   | DecimalLiteral FloatExponent
  --   | DecimalLiteral $$.$$ DecimalLiteral FloatExponent?
  --   | DecimalLiteral ($$.$$ DecimalLiteral)? FloatExponent? FloatSuffix
  | .FloatLiteral =>
    choice [seq [name .DecimalLiteral, text "."], seq [name .DecimalLiteral, name .FloatExponent], seq [name .DecimalLiteral, text ".", name .DecimalLiteral, optional (name .FloatExponent)], seq [name .DecimalLiteral, optional (seq [text ".", name .DecimalLiteral]), optional (name .FloatExponent), name .FloatSuffix]]
  -- lexical-elements.fls_29tlg1vyqay2.syntax:
  -- FloatExponent ::=
  --     ExponentLetter ExponentSign? ExponentMagnitude
  | .FloatExponent =>
    seq [name .ExponentLetter, optional (name .ExponentSign), name .ExponentMagnitude]
  -- lexical-elements.fls_29tlg1vyqay2.syntax:
  -- ExponentLetter ::=
  --     $$e$$
  --   | $$E$$
  | .ExponentLetter =>
    choice [text "e", text "E"]
  -- lexical-elements.fls_29tlg1vyqay2.syntax:
  -- ExponentSign ::=
  --     $$+$$
  --   | $$-$$
  | .ExponentSign =>
    choice [text "+", text "-"]
  -- lexical-elements.fls_29tlg1vyqay2.syntax:
  -- ExponentMagnitude ::=
  --     DecimalDigitOrUnderscore* DecimalDigit DecimalDigitOrUnderscore*
  | .ExponentMagnitude =>
    seq [any (name .DecimalDigitOrUnderscore), name .DecimalDigit, any (name .DecimalDigitOrUnderscore)]
  -- lexical-elements.fls_29tlg1vyqay2.syntax:
  -- FloatSuffix ::=
  --     $$f32$$
  --   | $$f64$$
  | .FloatSuffix =>
    choice [text "f32", text "f64"]
  -- lexical-elements.fls_ypa86oqxhn9u.syntax:
  -- CharacterLiteral ::=
  --     $$'$$ CharacterContent $$'$$
  | .CharacterLiteral =>
    seq [text "'", name .CharacterContent, text "'"]
  -- lexical-elements.fls_ypa86oqxhn9u.syntax:
  -- CharacterContent ::=
  --     AsciiEscape
  --   | CharacterLiteralCharacter
  --   | UnicodeEscape
  | .CharacterContent =>
    choice [name .AsciiEscape, name .CharacterLiteralCharacter, name .UnicodeEscape]
  -- lexical-elements.fls_ypa86oqxhn9u.syntax:
  -- AsciiEscape ::=
  --     $$\0$$
  --   | $$\"$$
  --   | $$\'$$
  --   | $$\t$$
  --   | $$\n$$
  --   | $$\r$$
  --   | $$\\$$
  --   | $$\x$$ OctalDigit HexadecimalDigit
  | .AsciiEscape =>
    choice [text "\\0", text "\\\"", text "\\'", text "\\t", text "\\n", text "\\r", text "\\\\", seq [text "\\x", name .OctalDigit, name .HexadecimalDigit]]
  -- lexical-elements.fls_boyhlu5srp6u.syntax:
  -- StringLiteral ::=
  --     RawStringLiteral
  --   | SimpleStringLiteral
  | .StringLiteral =>
    choice [name .RawStringLiteral, name .SimpleStringLiteral]
  -- lexical-elements.fls_hucd52suu6it.syntax:
  -- SimpleStringLiteral ::=
  --     $$"$$ SimpleStringContent* $$"$$
  | .SimpleStringLiteral =>
    seq [text "\"", any (name .SimpleStringContent), text "\""]
  -- lexical-elements.fls_hucd52suu6it.syntax:
  -- SimpleStringContent ::=
  --     AsciiEscape
  --   | SimpleStringCharacter
  --   | StringContinuation
  --   | UnicodeEscape
  | .SimpleStringContent =>
    choice [name .AsciiEscape, name .SimpleStringCharacter, name .StringContinuation, name .UnicodeEscape]
  -- lexical-elements.fls_usr6iuwpwqqh.syntax:
  -- RawStringLiteral ::=
  --     $$r$$ RawStringContent
  | .RawStringLiteral =>
    seq [text "r", name .RawStringContent]
  -- lexical-elements.fls_usr6iuwpwqqh.syntax:
  -- RawStringContent ::=
  --     NestedRawStringContent
  --   | $$"$$ ~[$$\r$$]* $$"$$
  | .RawStringContent =>
    choice [name .NestedRawStringContent, seq [text "\"", any (except (range '\r' '\r')), text "\""]]
  -- lexical-elements.fls_usr6iuwpwqqh.syntax:
  -- NestedRawStringContent ::=
  --     $$#$$ RawStringContent $$#$$
  | .NestedRawStringContent =>
    seq [text "#", name .RawStringContent, text "#"]
  -- lexical-elements.fls_jkab8eevzbte.syntax:
  -- BooleanLiteral ::=
  --     $$false$$
  --   | $$true$$
  | .BooleanLiteral =>
    choice [text "false", text "true"]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- Comment ::=
  --     BlockCommentOrDoc
  --   | LineCommentOrDoc
  | .Comment =>
    choice [name .BlockCommentOrDoc, name .LineCommentOrDoc]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- BlockCommentOrDoc ::=
  --     BlockComment
  --   | InnerBlockDoc
  --   | OuterBlockDoc
  | .BlockCommentOrDoc =>
    choice [name .BlockComment, name .InnerBlockDoc, name .OuterBlockDoc]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- LineCommentOrDoc ::=
  --     LineComment
  --   | InnerLineDoc
  --   | OuterLineDoc
  | .LineCommentOrDoc =>
    choice [name .LineComment, name .InnerLineDoc, name .OuterLineDoc]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- LineComment ::=
  --     $$//$$
  --   | $$//$$ (~[$$!$$ $$/$$] | $$//$$) ~[$$\n$$]*
  | .LineComment =>
    choice [text "//", seq [text "//", choice [except (choice [range '!' '!', range '/' '/']), text "//"], any (except (range '\n' '\n'))]]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- BlockComment ::=
  --     $$/*$$ (~[$$!$$ $$*$$] | $$**$$ | BlockCommentOrDoc) (BlockCommentOrDoc | ~[$$*/$$])* $$*/$$
  --   | $$/**/$$
  --   | $$/***/$$
  | .BlockComment =>
    choice [seq [text "/*", choice [except (choice [range '!' '!', range '*' '*']), text "**", name .BlockCommentOrDoc], any (choice [name .BlockCommentOrDoc, except (text "*/")]), text "*/"], text "/**/", text "/***/"]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- InnerBlockDoc ::=
  --     $$/*!$$ (BlockCommentOrDoc | ~[$$*/$$ $$\r$$])* $$*/$$
  | .InnerBlockDoc =>
    seq [text "/*!", any (choice [name .BlockCommentOrDoc, except (choice [text "*/", range '\r' '\r'])]), text "*/"]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- InnerLineDoc ::=
  --     $$//!$$ ~[$$\n$$ $$\r$$]*
  | .InnerLineDoc =>
    seq [text "//!", any (except (choice [range '\n' '\n', range '\r' '\r']))]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- OuterBlockDoc ::=
  --     $$/**$$ (~[$$*$$] | BlockCommentOrDoc) (BlockCommentOrDoc | ~[$$*/$$ $$\r$$])* $$*/$$
  | .OuterBlockDoc =>
    seq [text "/**", choice [except (range '*' '*'), name .BlockCommentOrDoc], any (choice [name .BlockCommentOrDoc, except (choice [text "*/", range '\r' '\r'])]), text "*/"]
  -- lexical-elements.fls_q8l2jza7d9xa.syntax:
  -- OuterLineDoc ::=
  --     $$///$$ (~[$$/$$] ~[$$\n$$ $$\r$$]*)?
  | .OuterLineDoc =>
    seq [text "///", optional (seq [except (range '/' '/'), any (except (choice [range '\n' '\n', range '\r' '\r']))])]
  -- lexical-elements.fls_lish33a1naw5.syntax:
  -- Keyword ::=
  --     ReservedKeyword
  --   | StrictKeyword
  --   | WeakKeyword
  | .Keyword =>
    choice [name .ReservedKeyword, name .StrictKeyword, name .WeakKeyword]
  -- lexical-elements.fls_mec5cg5aptf8.syntax:
  -- StrictKeyword ::=
  --     $$as$$
  --   | $$async$$
  --   | $$await$$
  --   | $$break$$
  --   | $$const$$
  --   | $$continue$$
  --   | $$crate$$
  --   | $$dyn$$
  --   | $$else$$
  --   | $$enum$$
  --   | $$extern$$
  --   | $$false$$
  --   | $$fn$$
  --   | $$for$$
  --   | $$if$$
  --   | $$impl$$
  --   | $$in$$
  --   | $$let$$
  --   | $$loop$$
  --   | $$match$$
  --   | $$mod$$
  --   | $$move$$
  --   | $$mut$$
  --   | $$pub$$
  --   | $$ref$$
  --   | $$return$$
  --   | $$self$$
  --   | $$Self$$
  --   | $$static$$
  --   | $$struct$$
  --   | $$super$$
  --   | $$trait$$
  --   | $$true$$
  --   | $$type$$
  --   | $$unsafe$$
  --   | $$use$$
  --   | $$where$$
  --   | $$while$$
  | .StrictKeyword =>
    choice [text "as", text "async", text "await", text "break", text "const", text "continue", text "crate", text "dyn", text "else", text "enum", text "extern", text "false", text "fn", text "for", text "if", text "impl", text "in", text "let", text "loop", text "match", text "mod", text "move", text "mut", text "pub", text "ref", text "return", text "self", text "Self", text "static", text "struct", text "super", text "trait", text "true", text "type", text "unsafe", text "use", text "where", text "while"]
  -- lexical-elements.fls_cbsgp6k0qa82.syntax:
  -- ReservedKeyword ::=
  --     $$abstract$$
  --   | $$become$$
  --   | $$box$$
  --   | $$do$$
  --   | $$final$$
  --   | $$macro$$
  --   | $$override$$
  --   | $$priv$$
  --   | $$try$$
  --   | $$typeof$$
  --   | $$unsized$$
  --   | $$virtual$$
  --   | $$yield$$
  | .ReservedKeyword =>
    choice [text "abstract", text "become", text "box", text "do", text "final", text "macro", text "override", text "priv", text "try", text "typeof", text "unsized", text "virtual", text "yield"]
  -- lexical-elements.fls_9kjpxri0axvg.syntax:
  -- WeakKeyword ::=
  --     $$macro_rules$$
  --   | $$raw$$
  --   | $$'static$$
  --   | $$union$$
  --   | $$safe$$
  | .WeakKeyword =>
    choice [text "macro_rules", text "raw", text "'static", text "union", text "safe"]
  -- macros.fls_xa7lp0zg1ol2.syntax:
  -- MacroRulesDeclaration ::=
  --     $$macro_rules$$ $$!$$ Name MacroRulesDefinition
  | .MacroRulesDeclaration =>
    seq [text "macro_rules", text "!", name .Name, name .MacroRulesDefinition]
  -- macros.fls_xa7lp0zg1ol2.syntax:
  -- MacroRulesDefinition ::=
  --     $$($$ MacroRuleList $$)$$ $$;$$
  --   | $$[$$ MacroRuleList $$]$$ $$;$$
  --   | $${$$ MacroRuleList $$}$$
  | .MacroRulesDefinition =>
    choice [seq [text "(", name .MacroRuleList, text ")", text ";"], seq [text "[", name .MacroRuleList, text "]", text ";"], seq [text "{", name .MacroRuleList, text "}"]]
  -- macros.fls_xa7lp0zg1ol2.syntax:
  -- MacroRuleList ::=
  --     MacroRule ($$;$$ MacroRule)* $$;$$?
  | .MacroRuleList =>
    seq [name .MacroRule, any (seq [text ";", name .MacroRule]), optional (text ";")]
  -- macros.fls_xa7lp0zg1ol2.syntax:
  -- MacroRule ::=
  --     MacroMatcher $$=>$$ MacroTranscriber
  | .MacroRule =>
    seq [name .MacroMatcher, text "=>", name .MacroTranscriber]
  -- macros.fls_xa7lp0zg1ol2.syntax:
  -- MacroMatcher ::=
  --     $$($$ MacroMatch* $$)$$
  --   | $$[$$ MacroMatch* $$]$$
  --   | $${$$ MacroMatch* $$}$$
  | .MacroMatcher =>
    choice [seq [text "(", any (name .MacroMatch), text ")"], seq [text "[", any (name .MacroMatch), text "]"], seq [text "{", any (name .MacroMatch), text "}"]]
  -- macros.fls_xa7lp0zg1ol2.syntax:
  -- MacroTranscriber ::=
  --     DelimitedTokenTree
  | .MacroTranscriber =>
    name .DelimitedTokenTree
  -- macros.fls_xa7lp0zg1ol2.syntax:
  -- MacroMatch ::=
  --     MacroMatcher
  --   | MacroMatchToken
  --   | MacroMetavariableMatch
  --   | MacroRepetitionMatch
  | .MacroMatch =>
    choice [name .MacroMatcher, name .MacroMatchToken, name .MacroMetavariableMatch, name .MacroRepetitionMatch]
  -- macros.fls_8nzypdu9j3ge.syntax:
  -- MacroMetavariableMatch ::=
  --     $$$$$ MacroMetavariable $$:$$ MacroFragmentSpecifier
  | .MacroMetavariableMatch =>
    seq [text "$", name .MacroMetavariable, text ":", name .MacroFragmentSpecifier]
  -- macros.fls_8nzypdu9j3ge.syntax:
  -- MacroMetavariable ::=
  --     Keyword
  --   | NonKeywordIdentifier
  | .MacroMetavariable =>
    choice [name .Keyword, name .NonKeywordIdentifier]
  -- macros.fls_8nzypdu9j3ge.syntax:
  -- MacroFragmentSpecifier ::=
  --     $$block$$
  --   | $$expr$$
  --   | $$expr_2021$$
  --   | $$ident$$
  --   | $$item$$
  --   | $$lifetime$$
  --   | $$literal$$
  --   | $$meta$$
  --   | $$pat$$
  --   | $$pat_param$$
  --   | $$path$$
  --   | $$stmt$$
  --   | $$tt$$
  --   | $$ty$$
  --   | $$vis$$
  | .MacroFragmentSpecifier =>
    choice [text "block", text "expr", text "expr_2021", text "ident", text "item", text "lifetime", text "literal", text "meta", text "pat", text "pat_param", text "path", text "stmt", text "tt", text "ty", text "vis"]
  -- macros.fls_8nzypdu9j3ge.syntax:
  -- MacroMetavariableIndication ::=
  --     $$$$$ MacroMetavariable
  | .MacroMetavariableIndication =>
    seq [text "$", name .MacroMetavariable]
  -- macros.fls_k01lsksqtq1r.syntax:
  -- MacroRepetitionMatch ::=
  --     $$$$$ $$($$ MacroRepetitionMatchContent $$)$$ MacroRepetitionSeparator? MacroRepetitionOperator
  | .MacroRepetitionMatch =>
    seq [text "$", text "(", name .MacroRepetitionMatchContent, text ")", optional (name .MacroRepetitionSeparator), name .MacroRepetitionOperator]
  -- macros.fls_k01lsksqtq1r.syntax:
  -- MacroRepetitionMatchContent ::=
  --     MacroMatch*
  | .MacroRepetitionMatchContent =>
    any (name .MacroMatch)
  -- macros.fls_k01lsksqtq1r.syntax:
  -- MacroRepetitionTranscriber ::=
  --     $$$$$ $$($$ TokenTree* $$)$$ MacroRepetitionSeparator? MacroRepetitionOperator
  | .MacroRepetitionTranscriber =>
    seq [text "$", text "(", any (name .TokenTree), text ")", optional (name .MacroRepetitionSeparator), name .MacroRepetitionOperator]
  -- macros.fls_k01lsksqtq1r.syntax:
  -- MacroRepetitionOperator ::=
  --     $$+$$
  --   | $$*$$
  --   | $$?$$
  | .MacroRepetitionOperator =>
    choice [text "+", text "*", text "?"]
  -- macros.fls_vnvt40pa48n8.syntax:
  -- MacroInvocation ::=
  --     SimplePath $$!$$ DelimitedTokenTree
  | .MacroInvocation =>
    seq [name .SimplePath, text "!", name .DelimitedTokenTree]
  -- macros.fls_vnvt40pa48n8.syntax:
  -- DelimitedTokenTree ::=
  --     $$($$ TokenTree* $$)$$
  --   | $$[$$ TokenTree* $$]$$
  --   | $${$$ TokenTree* $$}$$
  | .DelimitedTokenTree =>
    choice [seq [text "(", any (name .TokenTree), text ")"], seq [text "[", any (name .TokenTree), text "]"], seq [text "{", any (name .TokenTree), text "}"]]
  -- macros.fls_vnvt40pa48n8.syntax:
  -- TokenTree ::=
  --     DelimitedTokenTree
  --   | NonDelimitedToken
  | .TokenTree =>
    choice [name .DelimitedTokenTree, name .NonDelimitedToken]
  -- macros.fls_vnvt40pa48n8.syntax:
  -- TerminatedMacroInvocation ::=
  --     SimplePath $$!$$ $$($$ TokenTree* $$)$$ $$;$$
  --   | SimplePath $$!$$ $$[$$ TokenTree* $$]$$ $$;$$
  --   | SimplePath $$!$$ $${$$ TokenTree* $$}$$
  | .TerminatedMacroInvocation =>
    choice [seq [name .SimplePath, text "!", text "(", any (name .TokenTree), text ")", text ";"], seq [name .SimplePath, text "!", text "[", any (name .TokenTree), text "]", text ";"], seq [name .SimplePath, text "!", text "{", any (name .TokenTree), text "}"]]
  -- patterns.syntax:
  -- Pattern ::=
  --     $$|$$? PatternWithoutAlternation ($$|$$ PatternWithoutAlternation)*
  | .Pattern =>
    seq [optional (text "|"), name .PatternWithoutAlternation, any (seq [text "|", name .PatternWithoutAlternation])]
  -- patterns.syntax:
  -- PatternList ::=
  --     Pattern ($$,$$ Pattern)* $$,$$?
  | .PatternList =>
    seq [name .Pattern, any (seq [text ",", name .Pattern]), optional (text ",")]
  -- patterns.syntax:
  -- PatternWithoutAlternation ::=
  --     PatternWithoutRange
  --   | RangePattern
  | .PatternWithoutAlternation =>
    choice [name .PatternWithoutRange, name .RangePattern]
  -- patterns.syntax:
  -- PatternWithoutRange ::=
  --     IdentifierPattern
  --   | LiteralPattern
  --   | MacroInvocation
  --   | ParenthesizedPattern
  --   | PathPattern
  --   | ReferencePattern
  --   | RestPattern
  --   | SlicePattern
  --   | StructPattern
  --   | TuplePattern
  --   | UnderscorePattern
  | .PatternWithoutRange =>
    choice [name .IdentifierPattern, name .LiteralPattern, name .MacroInvocation, name .ParenthesizedPattern, name .PathPattern, name .ReferencePattern, name .RestPattern, name .SlicePattern, name .StructPattern, name .TuplePattern, name .UnderscorePattern]
  -- patterns.fls_7bxv8lybxm18.syntax:
  -- IdentifierPattern ::=
  --     $$ref$$? $$mut$$? Binding BoundPattern?
  | .IdentifierPattern =>
    seq [optional (text "ref"), optional (text "mut"), name .Binding, optional (name .BoundPattern)]
  -- patterns.fls_7bxv8lybxm18.syntax:
  -- BoundPattern ::=
  --     $$@$$ Pattern
  | .BoundPattern =>
    seq [text "@", name .Pattern]
  -- patterns.fls_2krxnq8q9ef1.syntax:
  -- LiteralPattern ::=
  --     BooleanLiteral
  --   | ByteLiteral
  --   | ByteStringLiteral
  --   | CharacterLiteral
  --   | $$-$$? NumericLiteral
  --   | RawByteStringLiteral
  --   | RawStringLiteral
  --   | SimpleStringLiteral
  | .LiteralPattern =>
    choice [name .BooleanLiteral, name .ByteLiteral, name .ByteStringLiteral, name .CharacterLiteral, seq [optional (text "-"), name .NumericLiteral], name .RawByteStringLiteral, name .RawStringLiteral, name .SimpleStringLiteral]
  -- patterns.fls_1xit18et4ohh.syntax:
  -- ParenthesizedPattern ::=
  --     $$($$ Pattern $$)$$
  | .ParenthesizedPattern =>
    seq [text "(", name .Pattern, text ")"]
  -- patterns.fls_uloyjbaso8pz.syntax:
  -- PathPattern ::=
  --     PathExpression
  --   | QualifiedPathExpression
  | .PathPattern =>
    choice [name .PathExpression, name .QualifiedPathExpression]
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- RangePattern ::=
  --     HalfOpenRangePattern
  --   | InclusiveRangePattern
  --   | ExclusiveRangePattern
  --   | ObsoleteRangePattern
  | .RangePattern =>
    choice [name .HalfOpenRangePattern, name .InclusiveRangePattern, name .ExclusiveRangePattern, name .ObsoleteRangePattern]
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- HalfOpenRangePattern ::=
  --     RangePatternLowBound $$..$$
  | .HalfOpenRangePattern =>
    seq [name .RangePatternLowBound, text ".."]
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- InclusiveRangePattern ::=
  --     RangePatternLowBound $$..=$$ RangePatternHighBound
  | .InclusiveRangePattern =>
    seq [name .RangePatternLowBound, text "..=", name .RangePatternHighBound]
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- ExclusiveRangePattern ::=
  --     RangePatternLowBound $$..$$ RangePatternHighBound
  | .ExclusiveRangePattern =>
    seq [name .RangePatternLowBound, text "..", name .RangePatternHighBound]
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- ObsoleteRangePattern ::=
  --     RangePatternLowBound $$...$$ RangePatternHighBound
  | .ObsoleteRangePattern =>
    seq [name .RangePatternLowBound, text "...", name .RangePatternHighBound]
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- RangePatternLowBound ::=
  --     RangePatternBound
  | .RangePatternLowBound =>
    name .RangePatternBound
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- RangePatternHighBound ::=
  --     RangePatternBound
  | .RangePatternHighBound =>
    name .RangePatternBound
  -- patterns.fls_6tl1fx99yn6c.syntax:
  -- RangePatternBound ::=
  --     ByteLiteral
  --   | CharacterLiteral
  --   | $$-$$? NumericLiteral
  --   | PathExpression
  --   | QualifiedPathExpression
  | .RangePatternBound =>
    choice [name .ByteLiteral, name .CharacterLiteral, seq [optional (text "-"), name .NumericLiteral], name .PathExpression, name .QualifiedPathExpression]
  -- patterns.fls_d2sc9hl3v0mk.syntax:
  -- ReferencePattern ::=
  --     $$&$$ $$mut$$? PatternWithoutRange
  | .ReferencePattern =>
    seq [text "&", optional (text "mut"), name .PatternWithoutRange]
  -- patterns.fls_7wpgnp4kjq82.syntax:
  -- RestPattern ::=
  --     $$..$$
  | .RestPattern =>
    text ".."
  -- patterns.fls_qte70mgzpras.syntax:
  -- SlicePattern ::=
  --     $$[$$ PatternList? $$]$$
  | .SlicePattern =>
    seq [text "[", optional (name .PatternList), text "]"]
  -- patterns.fls_7dbd5t2750ce.syntax:
  -- StructPattern ::=
  --     RecordStructPattern
  --   | TupleStructPattern
  | .StructPattern =>
    choice [name .RecordStructPattern, name .TupleStructPattern]
  -- patterns.fls_7dbd5t2750ce.syntax:
  -- Deconstructee ::=
  --     PathExpression
  | .Deconstructee =>
    name .PathExpression
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- RecordStructPattern ::=
  --     Deconstructee $${$$ RecordStructPatternContent? $$}$$
  | .RecordStructPattern =>
    seq [name .Deconstructee, text "{", optional (name .RecordStructPatternContent), text "}"]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- RecordStructPatternContent ::=
  --     RecordStructRestPattern
  --   | FieldDeconstructorList ($$,$$ RecordStructRestPattern | $$,$$?)
  | .RecordStructPatternContent =>
    choice [name .RecordStructRestPattern, seq [name .FieldDeconstructorList, choice [seq [text ",", name .RecordStructRestPattern], optional (text ",")]]]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- RecordStructRestPattern ::=
  --     OuterAttributeOrDoc* RestPattern
  | .RecordStructRestPattern =>
    seq [any (name .OuterAttributeOrDoc), name .RestPattern]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- FieldDeconstructorList ::=
  --     FieldDeconstructor ($$,$$ FieldDeconstructor)*
  | .FieldDeconstructorList =>
    seq [name .FieldDeconstructor, any (seq [text ",", name .FieldDeconstructor])]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- FieldDeconstructor ::=
  --     OuterAttributeOrDoc* (
  --         IndexedDeconstructor
  --       | NamedDeconstructor
  --       | ShorthandDeconstructor
  --     )
  | .FieldDeconstructor =>
    seq [any (name .OuterAttributeOrDoc), choice [name .IndexedDeconstructor, name .NamedDeconstructor, name .ShorthandDeconstructor]]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- IndexedDeconstructor ::=
  --     FieldIndex $$:$$ Pattern
  | .IndexedDeconstructor =>
    seq [name .FieldIndex, text ":", name .Pattern]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- NamedDeconstructor ::=
  --     Identifier $$:$$ Pattern
  | .NamedDeconstructor =>
    seq [name .Identifier, text ":", name .Pattern]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- ShorthandDeconstructor ::=
  --     $$ref$$? $$mut$$? Binding
  | .ShorthandDeconstructor =>
    seq [optional (text "ref"), optional (text "mut"), name .Binding]
  -- patterns.fls_nruvg0es3kx7.syntax:
  -- FieldIndex ::=
  --     DecimalLiteral
  | .FieldIndex =>
    name .DecimalLiteral
  -- patterns.fls_vlrto778v49m.syntax:
  -- TupleStructPattern ::=
  --     Deconstructee $$($$ PatternList? $$)$$
  | .TupleStructPattern =>
    seq [name .Deconstructee, text "(", optional (name .PatternList), text ")"]
  -- patterns.fls_urbr5rg9206v.syntax:
  -- TuplePattern ::=
  --     $$($$ PatternList? $$)$$
  | .TuplePattern =>
    seq [text "(", optional (name .PatternList), text ")"]
  -- patterns.fls_qfsfnql1t7m.syntax:
  -- UnderscorePattern ::=
  --     $$_$$
  | .UnderscorePattern =>
    text "_"
  -- patterns.fls_qssijtofa9i8.syntax:
  -- Binding ::=
  --     Name
  | .Binding =>
    name .Name
  -- program-structure-and-compilation.fls_s35hob3i7lr.syntax:
  -- SourceFile ::=
  --     ZeroWidthNoBreakSpace?
  --     Shebang?
  --     InnerAttributeOrDoc*
  --     Item*
  | .SourceFile =>
    seq [optional (name .ZeroWidthNoBreakSpace), optional (name .Shebang), any (name .InnerAttributeOrDoc), any (name .Item)]
  -- program-structure-and-compilation.fls_s35hob3i7lr.syntax:
  -- ZeroWidthNoBreakSpace ::=
  --     $$\u{FEFF}$$
  | .ZeroWidthNoBreakSpace =>
    text "\\u{FEFF}"
  -- program-structure-and-compilation.fls_s35hob3i7lr.syntax:
  -- Shebang ::=
  --     $$#!$$ ~[NewLine]*
  | .Shebang =>
    seq [text "#!", any (except (name .NewLine))]
  -- program-structure-and-compilation.fls_s35hob3i7lr.syntax:
  -- NewLine ::=
  --     $$\n$$
  | .NewLine =>
    text "\\n"
  -- program-structure-and-compilation.fls_e9hwvqsib5d5.syntax:
  -- ModuleDeclaration ::=
  --     $$unsafe$$? $$mod$$ Name ModuleSpecification
  | .ModuleDeclaration =>
    seq [optional (text "unsafe"), text "mod", name .Name, name .ModuleSpecification]
  -- program-structure-and-compilation.fls_e9hwvqsib5d5.syntax:
  -- ModuleSpecification ::=
  --     InlineModuleSpecification
  --   | OutlineModuleSpecification
  | .ModuleSpecification =>
    choice [name .InlineModuleSpecification, name .OutlineModuleSpecification]
  -- program-structure-and-compilation.fls_e9hwvqsib5d5.syntax:
  -- InlineModuleSpecification ::=
  --     $${$$
  --       InnerAttributeOrDoc*
  --       Item*
  --     $$}$$
  | .InlineModuleSpecification =>
    seq [text "{", any (name .InnerAttributeOrDoc), any (name .Item), text "}"]
  -- program-structure-and-compilation.fls_e9hwvqsib5d5.syntax:
  -- OutlineModuleSpecification ::=
  --     $$;$$
  | .OutlineModuleSpecification =>
    text ";"
  -- program-structure-and-compilation.fls_gklst7joeo33.syntax:
  -- ExternalCrateImport ::=
  --     $$extern$$ $$crate$$ CrateIndication Renaming? $$;$$
  | .ExternalCrateImport =>
    seq [text "extern", text "crate", name .CrateIndication, optional (name .Renaming), text ";"]
  -- program-structure-and-compilation.fls_gklst7joeo33.syntax:
  -- CrateIndication ::=
  --     Identifier
  --   | $$self$$
  | .CrateIndication =>
    choice [name .Identifier, text "self"]
  -- statements.syntax:
  -- Statement ::=
  --     ExpressionStatement
  --   | Item
  --   | LetStatement
  --   | TerminatedMacroInvocation
  --   | $$;$$
  | .Statement =>
    choice [name .ExpressionStatement, name .Item, name .LetStatement, name .TerminatedMacroInvocation, text ";"]
  -- statements.fls_yivm43r5wnp1.syntax:
  -- LetStatement ::=
  --     OuterAttributeOrDoc* $$let$$ PatternWithoutAlternation TypeAscription? LetInitializer? $$;$$
  | .LetStatement =>
    seq [any (name .OuterAttributeOrDoc), text "let", name .PatternWithoutAlternation, optional (name .TypeAscription), optional (name .LetInitializer), text ";"]
  -- statements.fls_yivm43r5wnp1.syntax:
  -- LetInitializer ::=
  --     $$=$$ Expression ($$else$$ BlockExpression)?
  | .LetInitializer =>
    seq [text "=", name .Expression, optional (seq [text "else", name .BlockExpression])]
  -- statements.fls_1pg5ig740tg1.syntax:
  -- ExpressionStatement ::=
  --     ExpressionWithBlock $$;$$?
  --   | ExpressionWithoutBlock $$;$$
  | .ExpressionStatement =>
    choice [seq [name .ExpressionWithBlock, optional (text ";")], seq [name .ExpressionWithoutBlock, text ";"]]
  -- types-and-traits.fls_kwsBxMQNTRnL.syntax:
  -- TypeSpecification ::=
  --     ImplTraitTypeSpecification
  --   | TraitObjectTypeSpecification
  --   | TypeSpecificationWithoutBounds
  | .TypeSpecification =>
    choice [name .ImplTraitTypeSpecification, name .TraitObjectTypeSpecification, name .TypeSpecificationWithoutBounds]
  -- types-and-traits.fls_kwsBxMQNTRnL.syntax:
  -- TypeSpecificationList ::=
  --     TypeSpecification ($$,$$ TypeSpecification)* $$,$$?
  | .TypeSpecificationList =>
    seq [name .TypeSpecification, any (seq [text ",", name .TypeSpecification]), optional (text ",")]
  -- types-and-traits.fls_kwsBxMQNTRnL.syntax:
  -- TypeSpecificationWithoutBounds ::=
  --     ArrayTypeSpecification
  --   | FunctionPointerTypeSpecification
  --   | ImplTraitTypeSpecificationOneBound
  --   | InferredType
  --   | MacroInvocation
  --   | NeverType
  --   | ParenthesizedTypeSpecification
  --   | QualifiedTypePath
  --   | RawPointerTypeSpecification
  --   | ReferenceTypeSpecification
  --   | SliceTypeSpecification
  --   | TraitObjectTypeSpecificationOneBound
  --   | TupleTypeSpecification
  --   | TypePath
  | .TypeSpecificationWithoutBounds =>
    choice [name .ArrayTypeSpecification, name .FunctionPointerTypeSpecification, name .ImplTraitTypeSpecificationOneBound, name .InferredType, name .MacroInvocation, name .NeverType, name .ParenthesizedTypeSpecification, name .QualifiedTypePath, name .RawPointerTypeSpecification, name .ReferenceTypeSpecification, name .SliceTypeSpecification, name .TraitObjectTypeSpecificationOneBound, name .TupleTypeSpecification, name .TypePath]
  -- types-and-traits.fls_kwsBxMQNTRnL.syntax:
  -- TypeAscription ::=
  --     $$:$$ TypeSpecification
  | .TypeAscription =>
    seq [text ":", name .TypeSpecification]
  -- types-and-traits.fls_uj0kpjwyld60.syntax:
  -- ArrayTypeSpecification ::=
  --     $$[$$ ElementType $$;$$ SizeOperand $$]$$
  | .ArrayTypeSpecification =>
    seq [text "[", name .ElementType, text ";", name .SizeOperand, text "]"]
  -- types-and-traits.fls_uj0kpjwyld60.syntax:
  -- ElementType ::=
  --     TypeSpecification
  | .ElementType =>
    name .TypeSpecification
  -- types-and-traits.fls_vpbikb73dw4k.syntax:
  -- SliceTypeSpecification ::=
  --     $$[$$ ElementType $$]$$
  | .SliceTypeSpecification =>
    seq [text "[", name .ElementType, text "]"]
  -- types-and-traits.fls_4ckl3n2ko3i4.syntax:
  -- TupleTypeSpecification ::=
  --     $$($$ TupleFieldList? $$)$$
  | .TupleTypeSpecification =>
    seq [text "(", optional (name .TupleFieldList), text ")"]
  -- types-and-traits.fls_4ckl3n2ko3i4.syntax:
  -- TupleFieldList ::=
  --     TupleField ($$,$$ TupleField)* $$,$$?
  | .TupleFieldList =>
    seq [name .TupleField, any (seq [text ",", name .TupleField]), optional (text ",")]
  -- types-and-traits.fls_4ckl3n2ko3i4.syntax:
  -- TupleField ::=
  --     TypeSpecification
  | .TupleField =>
    name .TypeSpecification
  -- types-and-traits.fls_szibmtfv117b.syntax:
  -- EnumDeclaration ::=
  --     $$enum$$ Name GenericParameterList? WhereClause? $${$$ EnumVariantList? $$}$$
  | .EnumDeclaration =>
    seq [text "enum", name .Name, optional (name .GenericParameterList), optional (name .WhereClause), text "{", optional (name .EnumVariantList), text "}"]
  -- types-and-traits.fls_szibmtfv117b.syntax:
  -- EnumVariantList ::=
  --     EnumVariant ($$,$$ EnumVariant)* $$,$$?
  | .EnumVariantList =>
    seq [name .EnumVariant, any (seq [text ",", name .EnumVariant]), optional (text ",")]
  -- types-and-traits.fls_szibmtfv117b.syntax:
  -- EnumVariant ::=
  --     OuterAttributeOrDoc* VisibilityModifier? Name EnumVariantKind?
  | .EnumVariant =>
    seq [any (name .OuterAttributeOrDoc), optional (name .VisibilityModifier), name .Name, optional (name .EnumVariantKind)]
  -- types-and-traits.fls_szibmtfv117b.syntax:
  -- EnumVariantKind ::=
  --     DiscriminantInitializer
  --   | RecordStructFieldList
  --   | TupleStructFieldList
  | .EnumVariantKind =>
    choice [name .DiscriminantInitializer, name .RecordStructFieldList, name .TupleStructFieldList]
  -- types-and-traits.fls_szibmtfv117b.syntax:
  -- DiscriminantInitializer ::=
  --     $$=$$ Expression
  | .DiscriminantInitializer =>
    seq [text "=", name .Expression]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- StructDeclaration ::=
  --     RecordStructDeclaration
  --   | TupleStructDeclaration
  --   | UnitStructDeclaration
  | .StructDeclaration =>
    choice [name .RecordStructDeclaration, name .TupleStructDeclaration, name .UnitStructDeclaration]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- RecordStructDeclaration ::=
  --     $$struct$$ Name GenericParameterList? WhereClause? RecordStructFieldList
  | .RecordStructDeclaration =>
    seq [text "struct", name .Name, optional (name .GenericParameterList), optional (name .WhereClause), name .RecordStructFieldList]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- RecordStructFieldList ::=
  --     $${$$ (RecordStructField ($$,$$ RecordStructField)* $$,$$?)? $$}$$
  | .RecordStructFieldList =>
    seq [text "{", optional (seq [name .RecordStructField, any (seq [text ",", name .RecordStructField]), optional (text ",")]), text "}"]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- RecordStructField ::=
  --     OuterAttributeOrDoc* VisibilityModifier? Name TypeAscription
  | .RecordStructField =>
    seq [any (name .OuterAttributeOrDoc), optional (name .VisibilityModifier), name .Name, name .TypeAscription]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- TupleStructDeclaration ::=
  --     $$struct$$ Name GenericParameterList? TupleStructFieldList WhereClause? $$;$$
  | .TupleStructDeclaration =>
    seq [text "struct", name .Name, optional (name .GenericParameterList), name .TupleStructFieldList, optional (name .WhereClause), text ";"]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- TupleStructFieldList ::=
  --     $$($$ (TupleStructField ($$,$$ TupleStructField)* $$,$$?)? $$)$$
  | .TupleStructFieldList =>
    seq [text "(", optional (seq [name .TupleStructField, any (seq [text ",", name .TupleStructField]), optional (text ",")]), text ")"]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- TupleStructField ::=
  --     OuterAttributeOrDoc* VisibilityModifier? TypeSpecification
  | .TupleStructField =>
    seq [any (name .OuterAttributeOrDoc), optional (name .VisibilityModifier), name .TypeSpecification]
  -- types-and-traits.fls_9ucqbbd0s2yo.syntax:
  -- UnitStructDeclaration ::=
  --     $$struct$$ Name GenericParameterList? WhereClause? $$;$$
  | .UnitStructDeclaration =>
    seq [text "struct", name .Name, optional (name .GenericParameterList), optional (name .WhereClause), text ";"]
  -- types-and-traits.fls_fmdn7n7s413d.syntax:
  -- UnionDeclaration ::=
  --     $$union$$ Name GenericParameterList? WhereClause? RecordStructFieldList
  | .UnionDeclaration =>
    seq [text "union", name .Name, optional (name .GenericParameterList), optional (name .WhereClause), name .RecordStructFieldList]
  -- types-and-traits.fls_ppd1xwve3tr7.syntax:
  -- RawPointerTypeSpecification ::=
  --     $$*$$ ($$const$$ | $$mut$$) TypeSpecificationWithoutBounds
  | .RawPointerTypeSpecification =>
    seq [text "*", choice [text "const", text "mut"], name .TypeSpecificationWithoutBounds]
  -- types-and-traits.fls_142vncdktbin.syntax:
  -- ReferenceTypeSpecification ::=
  --     $$&$$ LifetimeIndication? $$mut$$? TypeSpecificationWithoutBounds
  | .ReferenceTypeSpecification =>
    seq [text "&", optional (name .LifetimeIndication), optional (text "mut"), name .TypeSpecificationWithoutBounds]
  -- types-and-traits.fls_xztr1kebz8bo.syntax:
  -- FunctionPointerTypeSpecification ::=
  --     ForGenericParameterList? FunctionPointerTypeQualifierList $$fn$$
  --       $$($$ FunctionPointerTypeParameterList? $$)$$ ReturnTypeWithoutBounds?
  | .FunctionPointerTypeSpecification =>
    seq [optional (name .ForGenericParameterList), name .FunctionPointerTypeQualifierList, text "fn", text "(", optional (name .FunctionPointerTypeParameterList), text ")", optional (name .ReturnTypeWithoutBounds)]
  -- types-and-traits.fls_xztr1kebz8bo.syntax:
  -- FunctionPointerTypeQualifierList ::=
  --     $$unsafe$$? AbiSpecification?
  | .FunctionPointerTypeQualifierList =>
    seq [optional (text "unsafe"), optional (name .AbiSpecification)]
  -- types-and-traits.fls_xztr1kebz8bo.syntax:
  -- FunctionPointerTypeParameterList ::=
  --     FunctionPointerTypeParameter ($$,$$ FunctionPointerTypeParameter)* $$,$$?
  | .FunctionPointerTypeParameterList =>
    seq [name .FunctionPointerTypeParameter, any (seq [text ",", name .FunctionPointerTypeParameter]), optional (text ",")]
  -- types-and-traits.fls_xztr1kebz8bo.syntax:
  -- FunctionPointerTypeParameter ::=
  --     OuterAttributeOrDoc* (FunctionPointerTypeParameterCore | VariadicPart | TypeSpecification)
  | .FunctionPointerTypeParameter =>
    seq [any (name .OuterAttributeOrDoc), choice [name .FunctionPointerTypeParameterCore, name .VariadicPart, name .TypeSpecification]]
  -- types-and-traits.fls_xztr1kebz8bo.syntax:
  -- FunctionPointerTypeParameterCore ::=
  --     IdentifierOrUnderscore (TypeAscription | ($$:$$ VariadicPart))
  | .FunctionPointerTypeParameterCore =>
    seq [name .IdentifierOrUnderscore, choice [name .TypeAscription, seq [text ":", name .VariadicPart]]]
  -- types-and-traits.fls_3xqobbu7wfsf.syntax:
  -- ImplTraitTypeSpecification ::=
  --     $$impl$$ UseCaptures? TypeBoundList
  | .ImplTraitTypeSpecification =>
    seq [text "impl", optional (name .UseCaptures), name .TypeBoundList]
  -- types-and-traits.fls_3xqobbu7wfsf.syntax:
  -- ImplTraitTypeSpecificationOneBound ::=
  --     $$impl$$ UseCaptures? TraitBound
  | .ImplTraitTypeSpecificationOneBound =>
    seq [text "impl", optional (name .UseCaptures), name .TraitBound]
  -- types-and-traits.fls_3xqobbu7wfsf.syntax:
  -- UseCaptures ::=
  --     $$use$$ $$<$$ UseCapturesGenericArgs? $$>$$
  | .UseCaptures =>
    seq [text "use", text "<", optional (name .UseCapturesGenericArgs), text ">"]
  -- types-and-traits.fls_3xqobbu7wfsf.syntax:
  -- UseCapturesGenericArgs ::=
  --     UseCapturesGenericArg ($$,$$ UseCapturesGenericArg)* $$,$$?
  | .UseCapturesGenericArgs =>
    seq [name .UseCapturesGenericArg, any (seq [text ",", name .UseCapturesGenericArg]), optional (text ",")]
  -- types-and-traits.fls_3xqobbu7wfsf.syntax:
  -- UseCapturesGenericArg ::=
  --     Identifier
  --   | Lifetime
  | .UseCapturesGenericArg =>
    choice [name .Identifier, name .Lifetime]
  -- types-and-traits.fls_qa98qdi42orq.syntax:
  -- TraitObjectTypeSpecification ::=
  --     $$dyn$$ TypeBoundList
  | .TraitObjectTypeSpecification =>
    seq [text "dyn", name .TypeBoundList]
  -- types-and-traits.fls_qa98qdi42orq.syntax:
  -- TraitObjectTypeSpecificationOneBound ::=
  --     $$dyn$$ TraitBound
  | .TraitObjectTypeSpecificationOneBound =>
    seq [text "dyn", name .TraitBound]
  -- types-and-traits.fls_s45k21yn4qur.syntax:
  -- InferredType ::=
  --     $$_$$
  | .InferredType =>
    text "_"
  -- types-and-traits.fls_98lnexk53ru4.syntax:
  -- NeverType ::=
  --     $$!$$
  | .NeverType =>
    text "!"
  -- types-and-traits.fls_olbj67eyxz2k.syntax:
  -- ParenthesizedTypeSpecification ::=
  --     $$($$ TypeSpecification $$)$$
  | .ParenthesizedTypeSpecification =>
    seq [text "(", name .TypeSpecification, text ")"]
  -- types-and-traits.fls_kgvleup5mdhq.syntax:
  -- TypeAliasDeclaration ::=
  --     $$type$$ Name GenericParameterList? ($$:$$ TypeBoundList)? WhereClause?
  --       ($$=$$ InitializationType WhereClause?)? $$;$$
  | .TypeAliasDeclaration =>
    seq [text "type", name .Name, optional (name .GenericParameterList), optional (seq [text ":", name .TypeBoundList]), optional (name .WhereClause), optional (seq [text "=", name .InitializationType, optional (name .WhereClause)]), text ";"]
  -- types-and-traits.fls_kgvleup5mdhq.syntax:
  -- InitializationType ::=
  --     TypeSpecification
  | .InitializationType =>
    name .TypeSpecification
  -- types-and-traits.fls_85vx1qfa061i.syntax:
  -- TraitDeclaration ::=
  --     $$unsafe$$? $$trait$$ Name GenericParameterList? ($$:$$ SupertraitList?)? WhereClause? TraitBody
  | .TraitDeclaration =>
    seq [optional (text "unsafe"), text "trait", name .Name, optional (name .GenericParameterList), optional (seq [text ":", optional (name .SupertraitList)]), optional (name .WhereClause), name .TraitBody]
  -- types-and-traits.fls_85vx1qfa061i.syntax:
  -- SupertraitList ::=
  --     TypeBoundList
  | .SupertraitList =>
    name .TypeBoundList
  -- types-and-traits.fls_85vx1qfa061i.syntax:
  -- TraitBody ::=
  --     $${$$
  --       InnerAttributeOrDoc*
  --       AssociatedItem*
  --     $$}$$
  | .TraitBody =>
    seq [text "{", any (name .InnerAttributeOrDoc), any (name .AssociatedItem), text "}"]
  -- types-and-traits.fls_jeoas4n6su4.syntax:
  -- TypeBoundList ::=
  --     TypeBound ($$+$$ TypeBound)* $$+$$?
  | .TypeBoundList =>
    seq [name .TypeBound, any (seq [text "+", name .TypeBound]), optional (text "+")]
  -- types-and-traits.fls_jeoas4n6su4.syntax:
  -- TypeBound ::=
  --     LifetimeIndication
  --   | ParenthesizedTraitBound
  --   | TraitBound
  --   | UseCaptures
  | .TypeBound =>
    choice [name .LifetimeIndication, name .ParenthesizedTraitBound, name .TraitBound, name .UseCaptures]
  -- types-and-traits.fls_jeoas4n6su4.syntax:
  -- LifetimeIndication ::=
  --     Lifetime
  --   | $$'_$$
  --   | $$'static$$
  | .LifetimeIndication =>
    choice [name .Lifetime, text "'_", text "'static"]
  -- types-and-traits.fls_jeoas4n6su4.syntax:
  -- LifetimeIndicationList ::=
  --     LifetimeIndication ($$+$$ LifetimeIndication)* $$+$$?
  | .LifetimeIndicationList =>
    seq [name .LifetimeIndication, any (seq [text "+", name .LifetimeIndication]), optional (text "+")]
  -- types-and-traits.fls_jeoas4n6su4.syntax:
  -- ParenthesizedTraitBound ::=
  --     $$($$ TraitBound $$)$$
  | .ParenthesizedTraitBound =>
    seq [text "(", name .TraitBound, text ")"]
  -- types-and-traits.fls_jeoas4n6su4.syntax:
  -- TraitBound ::=
  --     ($$?$$ | ForGenericParameterList)? TypePath
  | .TraitBound =>
    seq [optional (choice [text "?", name .ForGenericParameterList]), name .TypePath]
  -- types-and-traits.fls_jeoas4n6su4.syntax:
  -- ForGenericParameterList ::=
  --     $$for$$ GenericParameterList
  | .ForGenericParameterList =>
    seq [text "for", name .GenericParameterList]
  -- types-and-traits.fls_yqcygq3y6m5j.syntax:
  -- Lifetime ::=
  --     $$'$$ (NonKeywordIdentifier | RawIdentifierKeyword)
  | .Lifetime =>
    seq [text "'", choice [name .NonKeywordIdentifier, name .RawIdentifierKeyword]]
  -- types-and-traits.fls_yqcygq3y6m5j.syntax:
  -- AttributedLifetime ::=
  --     OuterAttributeOrDoc* Lifetime
  | .AttributedLifetime =>
    seq [any (name .OuterAttributeOrDoc), name .Lifetime]
  -- types-and-traits.fls_yqcygq3y6m5j.syntax:
  -- AttributedLifetimeList ::=
  --     AttributedLifetime ($$,$$ AttributedLifetime)* $$,$$?
  | .AttributedLifetimeList =>
    seq [name .AttributedLifetime, any (seq [text ",", name .AttributedLifetime]), optional (text ",")]
  -- values.fls_ixjc5jaamx84.syntax:
  -- ConstantDeclaration ::=
  --     $$const$$ (Name | $$_$$) TypeAscription ConstantInitializer? $$;$$
  | .ConstantDeclaration =>
    seq [text "const", choice [name .Name, text "_"], name .TypeAscription, optional (name .ConstantInitializer), text ";"]
  -- values.fls_ixjc5jaamx84.syntax:
  -- ConstantInitializer ::=
  --     $$=$$ Expression
  | .ConstantInitializer =>
    seq [text "=", name .Expression]
  -- values.fls_xdvdl2ssnhlo.syntax:
  -- StaticDeclaration ::=
  --     ItemSafety? $$static$$ $$mut$$? Name TypeAscription StaticInitializer? $$;$$
  | .StaticDeclaration =>
    seq [optional (name .ItemSafety), text "static", optional (text "mut"), name .Name, name .TypeAscription, optional (name .StaticInitializer), text ";"]
  -- values.fls_xdvdl2ssnhlo.syntax:
  -- StaticInitializer ::=
  --     $$=$$ Expression
  | .StaticInitializer =>
    seq [text "=", name .Expression]
  -- attributes.fls_Vj39b83o4Q5L:
  -- A `Feature` is any of the strings listed in Feature column in any of the tables in the sub-sections below.
  | .Feature =>
    choice [text "a", text "adx", text "aes", text "avx", text "avx2", text "avx512bf16", text "avx512bw", text "avx512cd", text "avx512dq", text "avx512f", text "avx512fp16", text "avx512ifma", text "avx512vbmi", text "avx512vbmi2", text "avx512vl", text "avx512vnni", text "avx512vp2intersect", text "avx512vpopcntdq", text "avxifma", text "avxneconvert", text "avxvnni", text "avxvnniint16", text "avxvnniint8", text "b", text "bf16", text "bmi1", text "bmi2", text "bti", text "c", text "crc", text "d", text "dit", text "dotprod", text "dpb", text "dpb2", text "f", text "f32mm", text "f64mm", text "fcma", text "fhm", text "flagm", text "fma", text "fp16", text "frintts", text "fxsr", text "gfni", text "i8mm", text "jsconv", text "kl", text "lor", text "lse", text "lzcnt", text "m", text "mte", text "neon", text "paca", text "pacg", text "pan", text "pclmulqdq", text "pmuv3", text "popcnt", text "rand", text "ras", text "rcpc", text "rcpc2", text "rdm", text "rdrand", text "rdseed", text "sb", text "sha", text "sha2", text "sha3", text "sha512", text "sm3", text "sm4", text "spe", text "ssbs", text "sse", text "sse2", text "sse3", text "sse4.1", text "sse4.2", text "sse4a", text "ssse3", text "sve", text "sve2", text "sve2-aes", text "sve2-bitperm", text "sve2-sha3", text "sve2-sm4", text "tbm", text "tme", text "vaes", text "vh", text "vpclmulqdq", text "vx512bitalg", text "widekl", text "xsave", text "xsavec", text "xsaveopt", text "xsaves", text "za128rs", text "za64rs", text "zaamo", text "zabha", text "zacas", text "zalrsc", text "zama16b", text "zawrs", text "zba", text "zbb", text "zbc", text "zbkb", text "zbkc", text "zbkx", text "zbs", text "zca", text "zcb", text "zcmop", text "zic64b", text "zicbom", text "zicbop", text "zicboz", text "ziccamoa", text "ziccif", text "zicclsm", text "ziccrse", text "zicntr", text "zicond", text "zicsr", text "zifencei", text "zihintntl", text "zihintpause", text "zihpm", text "zimop", text "zk", text "zkn", text "zknd", text "zkne", text "zknh", text "zkr", text "zks", text "zksed", text "zksh", text "zkt", text "ztso"]
  -- expressions.fls_pwut2jbmk66k:
  -- A `SubjectExpression` is any expression in category `Expression`, except `StructExpression`.
  | .SubjectExpression =>
    such (name .Expression) .except [name .StructExpression]
  -- expressions.fls_361q9ljc6ybz:
  -- A `SubjectLetExpression` is any expression in category `SubjectExpression`, except `LazyBooleanExpression`.
  | .SubjectLetExpression =>
    such (name .SubjectExpression) .except [name .LazyBooleanExpression]
  -- expressions.fls_3TGpt9OGydQi:
  -- A `MatchArmGuardConditionOperand` is any expression in category `Expression`, except expressions in categories `AssignmentExpression`, `CompoundAssignmentExpression`, `LazyBooleanExpression`, `RangeFromExpression`, `RangeFromToExpression`, and `RangeInclusiveExpression`.
  | .MatchArmGuardConditionOperand =>
    such (name .Expression) .except [name .AssignmentExpression, name .CompoundAssignmentExpression, name .LazyBooleanExpression, name .RangeFromExpression, name .RangeFromToExpression, name .RangeInclusiveExpression]
  -- expressions.fls_7OkU5RVrAyev:
  -- A `MatchArmGuardScrutinee` is any expression in category `Expression`, except expressions in categories `AssignmentExpression`, `CompoundAssignmentExpression`, `LazyBooleanExpression`, `RangeFromExpression`, `RangeFromToExpression`, and `RangeInclusiveExpression`.
  | .MatchArmGuardScrutinee =>
    such (name .Expression) .except [name .AssignmentExpression, name .CompoundAssignmentExpression, name .LazyBooleanExpression, name .RangeFromExpression, name .RangeFromToExpression, name .RangeInclusiveExpression]
  -- lexical-elements.fls_PIDKEm8GiLNL:
  -- An `AsciiCharacter` is any Unicode character in the range 0x00 - 0x7F, both inclusive.
  | .AsciiCharacter =>
    range '\x00' '\x7f'
  -- lexical-elements.fls_ls7ymvgd5kfa:
  -- A `RawIdentifierKeyword` is any keyword in category `Keyword`, except `crate`, `self`, `Self`, and `super`.
  | .RawIdentifierKeyword =>
    such (name .Keyword) .except [text "crate", text "self", text "Self", text "super"]
  -- lexical-elements.fls_aqj9aguczgqs:
  -- `XID_Start` and `XID_Continue` are defined in Unicode Standard Annex #31.
  | .XID_Start =>
    property .xidStart
  -- lexical-elements.fls_aqj9aguczgqs:
  -- `XID_Start` and `XID_Continue` are defined in Unicode Standard Annex #31.
  | .XID_Continue =>
    property .xidContinue
  -- lexical-elements.fls_3hpzf12h60u4:
  -- A `ByteCharacter` is any character in category `AsciiCharacter` except characters 0x09 (horizontal tabulation), 0x0A (new line), 0x0D (carriage return), 0x27 (apostrophe), and 0x5C (reverse solidus).
  | .ByteCharacter =>
    such (name .AsciiCharacter) .except [range '\t' '\t', range '\n' '\n', range '\r' '\r', range '\'' '\'', range '\\' '\\']
  -- lexical-elements.fls_3dcqhuosqb84:
  -- A `SimpleByteStringCharacter` is any character in category `AsciiCharacter` except characters 0x0D (carriage return), 0x22 (quotation mark), and 0x5C (reverse solidus).
  | .SimpleByteStringCharacter =>
    such (name .AsciiCharacter) .except [range '\r' '\r', range '"' '"', range '\\' '\\']
  -- lexical-elements.fls_j9q9ton57rvl:
  -- A `CharacterLiteralCharacter` is any Unicode character except characters 0x09 (horizontal tabulation), 0x0A (new line), 0x0D (carriage return), 0x27 (apostrophe), and 0x5c (reverse solidus).
  | .CharacterLiteralCharacter =>
    except (choice [range '\t' '\t', range '\n' '\n', range '\r' '\r', range '\'' '\'', range '\\' '\\'])
  -- lexical-elements.fls_5v9gx22g5wPm:
  -- A `UnicodeEscape` starts with a `\u{` literal, followed by 1 to 6 instances of a `HexadecimalDigit`, inclusive, each of which may be followed by any number of characters 0x5F (low line), followed by a `}` character. It can represent any Unicode codepoint between U+00000 and U+10FFFF, inclusive, except Unicode surrogate codepoints, which exist between the range of U+D800 and U+DFFF, inclusive.
  | .UnicodeEscape =>
    seq [text "\\u{", such (times (seq [name .HexadecimalDigit, any (text "_")]) 1 (some 6)) .scalarValue [], text "}"]
  -- lexical-elements.fls_1pdzwkt5txfj:
  -- A `SimpleStringCharacter` is any Unicode character except characters 0x0D (carriage return), 0x22 (quotation mark), and 0x5C (reverse solidus).
  | .SimpleStringCharacter =>
    except (choice [range '\r' '\r', range '"' '"', range '\\' '\\'])
  -- lexical-elements.fls_wawtu6j3fiqn:
  -- `StringContinuation` is the character sequence 0x5C 0x0A (reverse solidus, new line), followed by the maximal sequence consisting of any of the following characters: 0x09 (horizontal tabulation), 0x0A (new line), 0x0D (carriage return), or 0x20 (space).
  | .StringContinuation =>
    seq [text "\\\n", any (choice [range '\t' '\t', range '\n' '\n', range '\r' '\r', range ' ' ' '])]
  -- macros.fls_ikzjsq8heyk6:
  -- A `MacroMatchToken` is any lexical element in category `LexicalElement`, except punctuation `$` and category `Delimiter`.
  | .MacroMatchToken =>
    such (name .LexicalElement) .except [text "$", name .Delimiter]
  -- macros.fls_4ps4x4513xau:
  -- A `MacroRepetitionSeparator` is any lexical element in category `LexicalElement`, except punctuation `+`, `*`, `?`, and category `Delimiter`.
  | .MacroRepetitionSeparator =>
    such (name .LexicalElement) .except [text "+", text "*", text "?", name .Delimiter]
  -- macros.fls_wushtmw9qt3y:
  -- A `NonDelimitedToken` is any lexical element in category `LexicalElement`, except category `Delimiter`.
  | .NonDelimitedToken =>
    such (name .LexicalElement) .except [name .Delimiter]

/-- All productions, in the order of the text. -/
def names : Array Name := #[
  .AssociatedItem, .AssociatedItemWithVisibility, .InnerAttributeOrDoc, .InnerAttribute, .OuterAttributeOrDoc, .OuterAttribute, .AttributeContent, .AttributeInput, .AttributeContentList, .InnerBuiltinAttribute,
  .OuterBuiltinAttribute, .BuiltinAttributeContent, .ColdContent, .InlineContent, .InlineHint, .NoBuiltinsContent, .TargetFeatureContent, .FeatureList, .TrackCallerContent, .NakedContent,
  .CfgContent, .ConfigurationPredicate, .ConfigurationOption, .ConfigurationOptionName, .ConfigurationOptionValue, .ConfigurationPredicateAll, .ConfigurationPredicateAny, .ConfigurationPredicateNot, .ConfigurationPredicateList, .CfgAttrContent,
  .AutomaticallyDerivedContent, .DeriveContent, .DocContent, .DocInput, .CrateNameContent, .CrateTypeContent, .CrateType, .ExportNameContent, .LinkContent, .LinkOption,
  .NativeLibraryName, .NativeLibraryNameWithKind, .WebAssemblyModuleName, .NativeLibraryKind, .NativeLibraryKindType, .LinkNameContent, .LinkOrdinalContent, .LinkSectionContent, .NoLinkContent, .NoMainContent,
  .NoMangleContent, .ReprContent, .RepresentationList, .Representation, .RepresentationKind, .Alignment, .PrimitiveRepresentation, .AlignmentDecrease, .AlignmentIncrease, .AlignmentValue,
  .UnsafeContent, .UsedContent, .RecursionLimitContent, .TypeLengthLimitContent, .CollapseDebuginfoContent, .CollapseDebuginfoKind, .MacroExportContent, .MacroUseContent, .ImportedMacroList, .ProcMacroContent,
  .ProcMacroAttributeContent, .ProcMacroDeriveContent, .DeriveName, .HelperAttributeList, .PathContent, .NoImplicitPreludeContent, .NoStdContent, .GlobalAllocatorContent, .PanicHandlerContent, .WindowsSubsystemContent,
  .SubsystemKind, .IgnoreContent, .IgnoreReason, .ShouldPanicContent, .ExpectedPanicMessage, .TestContent, .NonExhaustiveContent, .Name, .VisibilityModifier, .CratePublicModifier,
  .SelfPublicModifier, .SimplePathPublicModifier, .SimplePublicModifier, .SuperPublicModifier, .SimplePath, .SimplePathSegment, .SimplePathList, .QualifiedType, .QualifyingTrait, .UnqualifiedPathExpression,
  .PathExpressionSegment, .PathSegment, .QualifiedPathExpression, .TypePath, .TypePathSegment, .QualifiedFnTrait, .QualifiedTypePath, .UseImport, .UseImportContent, .GlobImport,
  .NestingImport, .SimpleImport, .CommonPathPrefix, .UseImportContentList, .Expression, .ExpressionWithBlock, .ExpressionWithoutBlock, .ExpressionList, .Operand, .LeftOperand,
  .RightOperand, .LiteralExpression, .PathExpression, .BlockExpression, .StatementList, .AsyncBlockExpression, .ConstBlockExpression, .NamedBlockExpression, .UnsafeBlockExpression, .OperatorExpression,
  .BorrowExpression, .RawBorrowExpression, .DereferenceExpression, .ErrorPropagationExpression, .NegationExpression, .NegationOperator, .BitwiseNegationOperator, .SignNegationOperator, .ArithmeticExpression, .AdditionExpression,
  .DivisionExpression, .MultiplicationExpression, .RemainderExpression, .SubtractionExpression, .BitExpression, .BitAndExpression, .BitOrExpression, .BitXorExpression, .ShiftLeftExpression, .ShiftRightExpression,
  .ComparisonExpression, .EqualsExpression, .GreaterThanExpression, .GreaterThanOrEqualsExpression, .LessThanExpression, .LessThanOrEqualsExpression, .NotEqualsExpression, .LazyBooleanExpression, .LazyAndExpression, .LazyOrExpression,
  .TypeCastExpression, .AssignmentExpression, .AssigneeOperand, .ValueOperand, .CompoundAssignmentExpression, .AdditionAssignmentExpression, .BitAndAssignmentExpression, .BitOrAssignmentExpression, .BitXorAssignmentExpression, .DivisionAssignmentExpression,
  .MultiplicationAssignmentExpression, .RemainderAssignmentExpression, .ShiftLeftAssignmentExpression, .ShiftRightAssignmentExpression, .SubtractionAssignmentExpression, .AssignedOperand, .ModifyingOperand, .UnderscoreExpression, .ParenthesizedExpression, .ArrayExpression,
  .ArrayElementExpression, .ArrayElementConstructor, .ArrayRepetitionConstructor, .RepeatOperand, .SizeOperand, .IndexExpression, .IndexedOperand, .IndexingOperand, .TupleExpression, .TupleInitializerList,
  .StructExpression, .Constructee, .StructExpressionContent, .BaseInitializer, .FieldInitializerList, .FieldInitializer, .IndexedInitializer, .NamedInitializer, .ShorthandInitializer, .CallExpression,
  .CallOperand, .ArgumentOperandList, .MethodCallExpression, .ReceiverOperand, .MethodOperand, .FieldAccessExpression, .ContainerOperand, .FieldSelector, .IndexedFieldSelector, .NamedFieldSelector,
  .ClosureExpression, .ClosureBody, .ClosureBodyWithReturnType, .ReturnTypeWithoutBounds, .ClosureParameterList, .ClosureParameter, .LoopExpression, .Label, .LoopContent, .LoopBody,
  .ForLoopExpression, .InfiniteLoopExpression, .WhileLoopExpression, .IterationExpression, .WhileLetLoopExpression, .LabelIndication, .BreakExpression, .ContinueExpression, .RangeExpression, .RangeFromExpression,
  .RangeFromToExpression, .RangeFullExpression, .RangeInclusiveExpression, .RangeToExpression, .RangeToInclusiveExpression, .RangeExpressionLowBound, .RangeExpressionHighBound, .IfExpression, .ElseExpression, .IfLetExpression,
  .MatchExpression, .MatchArmList, .IntermediateMatchArm, .FinalMatchArm, .MatchArmMatcher, .MatchArmGuard, .MatchArmGuardConditions, .MatchArmGuardChain, .MatchArmGuardCondition, .MatchArmGuardLetPattern,
  .MatchArmGuardOperand, .ReturnExpression, .AwaitExpression, .FutureOperand, .AbiSpecification, .AbiKind, .ExternalBlock, .ExternItem, .ExternalItemWithVisibility, .FunctionDeclaration,
  .FunctionQualifierList, .FunctionParameterList, .FunctionParameter, .FunctionParameterCore, .ReturnType, .FunctionBody, .SelfParameter, .ShorthandSelf, .TypedSelf, .VariadicPart,
  .GenericParameterList, .GenericParameter, .ConstantParameter, .ConstantParameterInitializer, .LifetimeParameter, .TypeParameter, .TypeParameterInitializer, .WhereClause, .WhereClausePredicateList, .WhereClausePredicate,
  .LifetimeBoundPredicate, .TypeBoundPredicate, .GenericArgumentList, .GenericArgument, .BindingArgument, .BindingBoundArgument, .ConstantArgument, .LifetimeArgument, .TypeArgument, .Implementation,
  .InherentImplementation, .TraitImplementation, .ImplementingType, .ImplementedTrait, .ImplementationBody, .RegisterName, .ExplicitRegisterName, .RegisterClassName, .RegisterArgument, .DirectionModifier,
  .RegisterExpression, .InputOutputRegisterExpression, .InputRegisterExpression, .OutputRegisterExpression, .SimpleRegisterExpression, .ConstRegisterExpression, .SymPathExpression, .AssemblyCodeBlock, .AssemblyTemplate, .AssemblyInstruction,
  .AbiClobber, .AbiKindList, .AssemblyOption, .OptionList, .Option, .AsmArguments, .GlobalAsmArguments, .AssemblyAttributeRegisterArgument, .AssemblyAttributeAbiClobber, .AssemblyAttributeAssemblyOption,
  .LabelBlock, .Item, .ItemWithVisibility, .MacroItem, .ItemSafety, .LexicalElement, .Punctuation, .Delimiter, .Identifier, .IdentifierList,
  .NonKeywordIdentifier, .RawIdentifier, .PureIdentifier, .IdentifierOrUnderscore, .Renaming, .Literal, .ByteLiteral, .ByteContent, .ByteEscape, .ByteStringLiteral,
  .SimpleByteStringLiteral, .SimpleByteStringContent, .RawByteStringLiteral, .RawByteStringContent, .NestedRawByteStringContent, .CStringLiteral, .SimpleCStringLiteral, .SimpleCStringContent, .RawCStringLiteral, .RawCStringContent,
  .NestedRawCStringContent, .NumericLiteral, .IntegerLiteral, .IntegerContent, .BinaryLiteral, .BinaryDigitOrUnderscore, .BinaryDigit, .DecimalLiteral, .DecimalDigitOrUnderscore, .DecimalDigit,
  .HexadecimalLiteral, .HexadecimalDigitOrUnderscore, .HexadecimalDigit, .OctalLiteral, .OctalDigitOrUnderscore, .OctalDigit, .IntegerSuffix, .SignedIntegerSuffix, .UnsignedIntegerSuffix, .FloatLiteral,
  .FloatExponent, .ExponentLetter, .ExponentSign, .ExponentMagnitude, .FloatSuffix, .CharacterLiteral, .CharacterContent, .AsciiEscape, .StringLiteral, .SimpleStringLiteral,
  .SimpleStringContent, .RawStringLiteral, .RawStringContent, .NestedRawStringContent, .BooleanLiteral, .Comment, .BlockCommentOrDoc, .LineCommentOrDoc, .LineComment, .BlockComment,
  .InnerBlockDoc, .InnerLineDoc, .OuterBlockDoc, .OuterLineDoc, .Keyword, .StrictKeyword, .ReservedKeyword, .WeakKeyword, .MacroRulesDeclaration, .MacroRulesDefinition,
  .MacroRuleList, .MacroRule, .MacroMatcher, .MacroTranscriber, .MacroMatch, .MacroMetavariableMatch, .MacroMetavariable, .MacroFragmentSpecifier, .MacroMetavariableIndication, .MacroRepetitionMatch,
  .MacroRepetitionMatchContent, .MacroRepetitionTranscriber, .MacroRepetitionOperator, .MacroInvocation, .DelimitedTokenTree, .TokenTree, .TerminatedMacroInvocation, .Pattern, .PatternList, .PatternWithoutAlternation,
  .PatternWithoutRange, .IdentifierPattern, .BoundPattern, .LiteralPattern, .ParenthesizedPattern, .PathPattern, .RangePattern, .HalfOpenRangePattern, .InclusiveRangePattern, .ExclusiveRangePattern,
  .ObsoleteRangePattern, .RangePatternLowBound, .RangePatternHighBound, .RangePatternBound, .ReferencePattern, .RestPattern, .SlicePattern, .StructPattern, .Deconstructee, .RecordStructPattern,
  .RecordStructPatternContent, .RecordStructRestPattern, .FieldDeconstructorList, .FieldDeconstructor, .IndexedDeconstructor, .NamedDeconstructor, .ShorthandDeconstructor, .FieldIndex, .TupleStructPattern, .TuplePattern,
  .UnderscorePattern, .Binding, .SourceFile, .ZeroWidthNoBreakSpace, .Shebang, .NewLine, .ModuleDeclaration, .ModuleSpecification, .InlineModuleSpecification, .OutlineModuleSpecification,
  .ExternalCrateImport, .CrateIndication, .Statement, .LetStatement, .LetInitializer, .ExpressionStatement, .TypeSpecification, .TypeSpecificationList, .TypeSpecificationWithoutBounds, .TypeAscription,
  .ArrayTypeSpecification, .ElementType, .SliceTypeSpecification, .TupleTypeSpecification, .TupleFieldList, .TupleField, .EnumDeclaration, .EnumVariantList, .EnumVariant, .EnumVariantKind,
  .DiscriminantInitializer, .StructDeclaration, .RecordStructDeclaration, .RecordStructFieldList, .RecordStructField, .TupleStructDeclaration, .TupleStructFieldList, .TupleStructField, .UnitStructDeclaration, .UnionDeclaration,
  .RawPointerTypeSpecification, .ReferenceTypeSpecification, .FunctionPointerTypeSpecification, .FunctionPointerTypeQualifierList, .FunctionPointerTypeParameterList, .FunctionPointerTypeParameter, .FunctionPointerTypeParameterCore, .ImplTraitTypeSpecification, .ImplTraitTypeSpecificationOneBound, .UseCaptures,
  .UseCapturesGenericArgs, .UseCapturesGenericArg, .TraitObjectTypeSpecification, .TraitObjectTypeSpecificationOneBound, .InferredType, .NeverType, .ParenthesizedTypeSpecification, .TypeAliasDeclaration, .InitializationType, .TraitDeclaration,
  .SupertraitList, .TraitBody, .TypeBoundList, .TypeBound, .LifetimeIndication, .LifetimeIndicationList, .ParenthesizedTraitBound, .TraitBound, .ForGenericParameterList, .Lifetime,
  .AttributedLifetime, .AttributedLifetimeList, .ConstantDeclaration, .ConstantInitializer, .StaticDeclaration, .StaticInitializer, .Feature, .SubjectExpression, .SubjectLetExpression, .MatchArmGuardConditionOperand,
  .MatchArmGuardScrutinee, .AsciiCharacter, .RawIdentifierKeyword, .XID_Start, .XID_Continue, .ByteCharacter, .SimpleByteStringCharacter, .CharacterLiteralCharacter, .UnicodeEscape, .SimpleStringCharacter,
  .StringContinuation, .MacroMatchToken, .MacroRepetitionSeparator, .NonDelimitedToken]

/-- The part of the language that a production is of. -/
def part : Name → String
  | .AssociatedItem | .AssociatedItemWithVisibility => "associated-items"
  | .InnerAttributeOrDoc | .InnerAttribute | .OuterAttributeOrDoc | .OuterAttribute | .AttributeContent | .AttributeInput | .AttributeContentList | .InnerBuiltinAttribute | .OuterBuiltinAttribute | .BuiltinAttributeContent | .ColdContent | .InlineContent | .InlineHint | .NoBuiltinsContent | .TargetFeatureContent | .FeatureList | .TrackCallerContent | .NakedContent | .CfgContent | .ConfigurationPredicate | .ConfigurationOption | .ConfigurationOptionName | .ConfigurationOptionValue | .ConfigurationPredicateAll | .ConfigurationPredicateAny | .ConfigurationPredicateNot | .ConfigurationPredicateList | .CfgAttrContent | .AutomaticallyDerivedContent | .DeriveContent | .DocContent | .DocInput | .CrateNameContent | .CrateTypeContent | .CrateType | .ExportNameContent | .LinkContent | .LinkOption | .NativeLibraryName | .NativeLibraryNameWithKind | .WebAssemblyModuleName | .NativeLibraryKind | .NativeLibraryKindType | .LinkNameContent | .LinkOrdinalContent | .LinkSectionContent | .NoLinkContent | .NoMainContent | .NoMangleContent | .ReprContent | .RepresentationList | .Representation | .RepresentationKind | .Alignment | .PrimitiveRepresentation | .AlignmentDecrease | .AlignmentIncrease | .AlignmentValue | .UnsafeContent | .UsedContent | .RecursionLimitContent | .TypeLengthLimitContent | .CollapseDebuginfoContent | .CollapseDebuginfoKind | .MacroExportContent | .MacroUseContent | .ImportedMacroList | .ProcMacroContent | .ProcMacroAttributeContent | .ProcMacroDeriveContent | .DeriveName | .HelperAttributeList | .PathContent | .NoImplicitPreludeContent | .NoStdContent | .GlobalAllocatorContent | .PanicHandlerContent | .WindowsSubsystemContent | .SubsystemKind | .IgnoreContent | .IgnoreReason | .ShouldPanicContent | .ExpectedPanicMessage | .TestContent | .NonExhaustiveContent => "attributes"
  | .Name | .VisibilityModifier | .CratePublicModifier | .SelfPublicModifier | .SimplePathPublicModifier | .SimplePublicModifier | .SuperPublicModifier | .SimplePath | .SimplePathSegment | .SimplePathList | .QualifiedType | .QualifyingTrait | .UnqualifiedPathExpression | .PathExpressionSegment | .PathSegment | .QualifiedPathExpression | .TypePath | .TypePathSegment | .QualifiedFnTrait | .QualifiedTypePath | .UseImport | .UseImportContent | .GlobImport | .NestingImport | .SimpleImport | .CommonPathPrefix | .UseImportContentList => "entities-and-resolution"
  | .Expression | .ExpressionWithBlock | .ExpressionWithoutBlock | .ExpressionList | .Operand | .LeftOperand | .RightOperand | .LiteralExpression | .PathExpression | .BlockExpression | .StatementList | .AsyncBlockExpression | .ConstBlockExpression | .NamedBlockExpression | .UnsafeBlockExpression | .OperatorExpression | .BorrowExpression | .RawBorrowExpression | .DereferenceExpression | .ErrorPropagationExpression | .NegationExpression | .NegationOperator | .BitwiseNegationOperator | .SignNegationOperator | .ArithmeticExpression | .AdditionExpression | .DivisionExpression | .MultiplicationExpression | .RemainderExpression | .SubtractionExpression | .BitExpression | .BitAndExpression | .BitOrExpression | .BitXorExpression | .ShiftLeftExpression | .ShiftRightExpression | .ComparisonExpression | .EqualsExpression | .GreaterThanExpression | .GreaterThanOrEqualsExpression | .LessThanExpression | .LessThanOrEqualsExpression | .NotEqualsExpression | .LazyBooleanExpression | .LazyAndExpression | .LazyOrExpression | .TypeCastExpression | .AssignmentExpression | .AssigneeOperand | .ValueOperand | .CompoundAssignmentExpression | .AdditionAssignmentExpression | .BitAndAssignmentExpression | .BitOrAssignmentExpression | .BitXorAssignmentExpression | .DivisionAssignmentExpression | .MultiplicationAssignmentExpression | .RemainderAssignmentExpression | .ShiftLeftAssignmentExpression | .ShiftRightAssignmentExpression | .SubtractionAssignmentExpression | .AssignedOperand | .ModifyingOperand | .UnderscoreExpression | .ParenthesizedExpression | .ArrayExpression | .ArrayElementExpression | .ArrayElementConstructor | .ArrayRepetitionConstructor | .RepeatOperand | .SizeOperand | .IndexExpression | .IndexedOperand | .IndexingOperand | .TupleExpression | .TupleInitializerList | .StructExpression | .Constructee | .StructExpressionContent | .BaseInitializer | .FieldInitializerList | .FieldInitializer | .IndexedInitializer | .NamedInitializer | .ShorthandInitializer | .CallExpression | .CallOperand | .ArgumentOperandList | .MethodCallExpression | .ReceiverOperand | .MethodOperand | .FieldAccessExpression | .ContainerOperand | .FieldSelector | .IndexedFieldSelector | .NamedFieldSelector | .ClosureExpression | .ClosureBody | .ClosureBodyWithReturnType | .ReturnTypeWithoutBounds | .ClosureParameterList | .ClosureParameter | .LoopExpression | .Label | .LoopContent | .LoopBody | .ForLoopExpression | .InfiniteLoopExpression | .WhileLoopExpression | .IterationExpression | .WhileLetLoopExpression | .LabelIndication | .BreakExpression | .ContinueExpression | .RangeExpression | .RangeFromExpression | .RangeFromToExpression | .RangeFullExpression | .RangeInclusiveExpression | .RangeToExpression | .RangeToInclusiveExpression | .RangeExpressionLowBound | .RangeExpressionHighBound | .IfExpression | .ElseExpression | .IfLetExpression | .MatchExpression | .MatchArmList | .IntermediateMatchArm | .FinalMatchArm | .MatchArmMatcher | .MatchArmGuard | .MatchArmGuardConditions | .MatchArmGuardChain | .MatchArmGuardCondition | .MatchArmGuardLetPattern | .MatchArmGuardOperand | .ReturnExpression | .AwaitExpression | .FutureOperand => "expressions"
  | .AbiSpecification | .AbiKind | .ExternalBlock | .ExternItem | .ExternalItemWithVisibility => "ffi"
  | .FunctionDeclaration | .FunctionQualifierList | .FunctionParameterList | .FunctionParameter | .FunctionParameterCore | .ReturnType | .FunctionBody | .SelfParameter | .ShorthandSelf | .TypedSelf | .VariadicPart => "functions"
  | .GenericParameterList | .GenericParameter | .ConstantParameter | .ConstantParameterInitializer | .LifetimeParameter | .TypeParameter | .TypeParameterInitializer | .WhereClause | .WhereClausePredicateList | .WhereClausePredicate | .LifetimeBoundPredicate | .TypeBoundPredicate | .GenericArgumentList | .GenericArgument | .BindingArgument | .BindingBoundArgument | .ConstantArgument | .LifetimeArgument | .TypeArgument => "generics"
  | .Implementation | .InherentImplementation | .TraitImplementation | .ImplementingType | .ImplementedTrait | .ImplementationBody => "implementations"
  | .RegisterName | .ExplicitRegisterName | .RegisterClassName | .RegisterArgument | .DirectionModifier | .RegisterExpression | .InputOutputRegisterExpression | .InputRegisterExpression | .OutputRegisterExpression | .SimpleRegisterExpression | .ConstRegisterExpression | .SymPathExpression | .AssemblyCodeBlock | .AssemblyTemplate | .AssemblyInstruction | .AbiClobber | .AbiKindList | .AssemblyOption | .OptionList | .Option | .AsmArguments | .GlobalAsmArguments | .AssemblyAttributeRegisterArgument | .AssemblyAttributeAbiClobber | .AssemblyAttributeAssemblyOption | .LabelBlock => "inline-assembly"
  | .Item | .ItemWithVisibility | .MacroItem | .ItemSafety => "items"
  | .LexicalElement | .Punctuation | .Delimiter | .Identifier | .IdentifierList | .NonKeywordIdentifier | .RawIdentifier | .PureIdentifier | .IdentifierOrUnderscore | .Renaming | .Literal | .ByteLiteral | .ByteContent | .ByteEscape | .ByteStringLiteral | .SimpleByteStringLiteral | .SimpleByteStringContent | .RawByteStringLiteral | .RawByteStringContent | .NestedRawByteStringContent | .CStringLiteral | .SimpleCStringLiteral | .SimpleCStringContent | .RawCStringLiteral | .RawCStringContent | .NestedRawCStringContent | .NumericLiteral | .IntegerLiteral | .IntegerContent | .BinaryLiteral | .BinaryDigitOrUnderscore | .BinaryDigit | .DecimalLiteral | .DecimalDigitOrUnderscore | .DecimalDigit | .HexadecimalLiteral | .HexadecimalDigitOrUnderscore | .HexadecimalDigit | .OctalLiteral | .OctalDigitOrUnderscore | .OctalDigit | .IntegerSuffix | .SignedIntegerSuffix | .UnsignedIntegerSuffix | .FloatLiteral | .FloatExponent | .ExponentLetter | .ExponentSign | .ExponentMagnitude | .FloatSuffix | .CharacterLiteral | .CharacterContent | .AsciiEscape | .StringLiteral | .SimpleStringLiteral | .SimpleStringContent | .RawStringLiteral | .RawStringContent | .NestedRawStringContent | .BooleanLiteral | .Comment | .BlockCommentOrDoc | .LineCommentOrDoc | .LineComment | .BlockComment | .InnerBlockDoc | .InnerLineDoc | .OuterBlockDoc | .OuterLineDoc | .Keyword | .StrictKeyword | .ReservedKeyword | .WeakKeyword => "lexical-elements"
  | .MacroRulesDeclaration | .MacroRulesDefinition | .MacroRuleList | .MacroRule | .MacroMatcher | .MacroTranscriber | .MacroMatch | .MacroMetavariableMatch | .MacroMetavariable | .MacroFragmentSpecifier | .MacroMetavariableIndication | .MacroRepetitionMatch | .MacroRepetitionMatchContent | .MacroRepetitionTranscriber | .MacroRepetitionOperator | .MacroInvocation | .DelimitedTokenTree | .TokenTree | .TerminatedMacroInvocation => "macros"
  | .Pattern | .PatternList | .PatternWithoutAlternation | .PatternWithoutRange | .IdentifierPattern | .BoundPattern | .LiteralPattern | .ParenthesizedPattern | .PathPattern | .RangePattern | .HalfOpenRangePattern | .InclusiveRangePattern | .ExclusiveRangePattern | .ObsoleteRangePattern | .RangePatternLowBound | .RangePatternHighBound | .RangePatternBound | .ReferencePattern | .RestPattern | .SlicePattern | .StructPattern | .Deconstructee | .RecordStructPattern | .RecordStructPatternContent | .RecordStructRestPattern | .FieldDeconstructorList | .FieldDeconstructor | .IndexedDeconstructor | .NamedDeconstructor | .ShorthandDeconstructor | .FieldIndex | .TupleStructPattern | .TuplePattern | .UnderscorePattern | .Binding => "patterns"
  | .SourceFile | .ZeroWidthNoBreakSpace | .Shebang | .NewLine | .ModuleDeclaration | .ModuleSpecification | .InlineModuleSpecification | .OutlineModuleSpecification | .ExternalCrateImport | .CrateIndication => "program-structure-and-compilation"
  | .Statement | .LetStatement | .LetInitializer | .ExpressionStatement => "statements"
  | .TypeSpecification | .TypeSpecificationList | .TypeSpecificationWithoutBounds | .TypeAscription | .ArrayTypeSpecification | .ElementType | .SliceTypeSpecification | .TupleTypeSpecification | .TupleFieldList | .TupleField | .EnumDeclaration | .EnumVariantList | .EnumVariant | .EnumVariantKind | .DiscriminantInitializer | .StructDeclaration | .RecordStructDeclaration | .RecordStructFieldList | .RecordStructField | .TupleStructDeclaration | .TupleStructFieldList | .TupleStructField | .UnitStructDeclaration | .UnionDeclaration | .RawPointerTypeSpecification | .ReferenceTypeSpecification | .FunctionPointerTypeSpecification | .FunctionPointerTypeQualifierList | .FunctionPointerTypeParameterList | .FunctionPointerTypeParameter | .FunctionPointerTypeParameterCore | .ImplTraitTypeSpecification | .ImplTraitTypeSpecificationOneBound | .UseCaptures | .UseCapturesGenericArgs | .UseCapturesGenericArg | .TraitObjectTypeSpecification | .TraitObjectTypeSpecificationOneBound | .InferredType | .NeverType | .ParenthesizedTypeSpecification | .TypeAliasDeclaration | .InitializationType | .TraitDeclaration | .SupertraitList | .TraitBody | .TypeBoundList | .TypeBound | .LifetimeIndication | .LifetimeIndicationList | .ParenthesizedTraitBound | .TraitBound | .ForGenericParameterList | .Lifetime | .AttributedLifetime | .AttributedLifetimeList => "types-and-traits"
  | .ConstantDeclaration | .ConstantInitializer | .StaticDeclaration | .StaticInitializer => "values"
  | .Feature => "attributes"
  | .SubjectExpression => "expressions"
  | .SubjectLetExpression => "expressions"
  | .MatchArmGuardConditionOperand => "expressions"
  | .MatchArmGuardScrutinee => "expressions"
  | .AsciiCharacter => "lexical-elements"
  | .RawIdentifierKeyword => "lexical-elements"
  | .XID_Start => "lexical-elements"
  | .XID_Continue => "lexical-elements"
  | .ByteCharacter => "lexical-elements"
  | .SimpleByteStringCharacter => "lexical-elements"
  | .CharacterLiteralCharacter => "lexical-elements"
  | .UnicodeEscape => "lexical-elements"
  | .SimpleStringCharacter => "lexical-elements"
  | .StringContinuation => "lexical-elements"
  | .MacroMatchToken => "macros"
  | .MacroRepetitionSeparator => "macros"
  | .NonDelimitedToken => "macros"

/-- The rule or the section that a production stands in. -/
def unit : Name → String
  | .AssociatedItem => "associated-items.syntax"
  | .AssociatedItemWithVisibility => "associated-items.syntax"
  | .InnerAttributeOrDoc => "attributes.syntax"
  | .InnerAttribute => "attributes.syntax"
  | .OuterAttributeOrDoc => "attributes.syntax"
  | .OuterAttribute => "attributes.syntax"
  | .AttributeContent => "attributes.syntax"
  | .AttributeInput => "attributes.syntax"
  | .AttributeContentList => "attributes.syntax"
  | .InnerBuiltinAttribute => "attributes.fls_ahmnqhm8anlb.syntax"
  | .OuterBuiltinAttribute => "attributes.fls_ahmnqhm8anlb.syntax"
  | .BuiltinAttributeContent => "attributes.fls_ahmnqhm8anlb.syntax"
  | .ColdContent => "attributes.fls_kpwbpp5hc00s.syntax"
  | .InlineContent => "attributes.fls_ypio6boj3pwf.syntax"
  | .InlineHint => "attributes.fls_ypio6boj3pwf.syntax"
  | .NoBuiltinsContent => "attributes.fls_zakwockktml8.syntax"
  | .TargetFeatureContent => "attributes.fls_spdmit5fy7el.syntax"
  | .FeatureList => "attributes.fls_spdmit5fy7el.syntax"
  | .TrackCallerContent => "attributes.fls_6qj249hphj1s.syntax"
  | .NakedContent => "attributes.fls_Sd6rUmpEb355.syntax"
  | .CfgContent => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationPredicate => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationOption => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationOptionName => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationOptionValue => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationPredicateAll => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationPredicateAny => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationPredicateNot => "attributes.fls_fymvsy6ig99a.syntax"
  | .ConfigurationPredicateList => "attributes.fls_fymvsy6ig99a.syntax"
  | .CfgAttrContent => "attributes.fls_dd9xh3wdjudo.syntax"
  | .AutomaticallyDerivedContent => "attributes.fls_bqw87nz4qbrb.syntax"
  | .DeriveContent => "attributes.fls_r6gj1p4gajnq.syntax"
  | .DocContent => "attributes.fls_63v1fqedzwfd.syntax"
  | .DocInput => "attributes.fls_63v1fqedzwfd.syntax"
  | .CrateNameContent => "attributes.fls_sun645voqex6.syntax"
  | .CrateTypeContent => "attributes.fls_ujig607lmwbm.syntax"
  | .CrateType => "attributes.fls_ujig607lmwbm.syntax"
  | .ExportNameContent => "attributes.fls_olzilmy8n0nl.syntax"
  | .LinkContent => "attributes.fls_o0f9ae22ug1x.syntax"
  | .LinkOption => "attributes.fls_o0f9ae22ug1x.syntax"
  | .NativeLibraryName => "attributes.fls_o0f9ae22ug1x.syntax"
  | .NativeLibraryNameWithKind => "attributes.fls_o0f9ae22ug1x.syntax"
  | .WebAssemblyModuleName => "attributes.fls_o0f9ae22ug1x.syntax"
  | .NativeLibraryKind => "attributes.fls_o0f9ae22ug1x.syntax"
  | .NativeLibraryKindType => "attributes.fls_o0f9ae22ug1x.syntax"
  | .LinkNameContent => "attributes.fls_p44fky7fifc.syntax"
  | .LinkOrdinalContent => "attributes.fls_Obik2w9gvhLN.syntax"
  | .LinkSectionContent => "attributes.fls_hffpo88r61rh.syntax"
  | .NoLinkContent => "attributes.fls_ch9nkxkloozv.syntax"
  | .NoMainContent => "attributes.fls_fh27ljezn3qz.syntax"
  | .NoMangleContent => "attributes.fls_mvd7nz8k3wcy.syntax"
  | .ReprContent => "attributes.fls_aibb2quva4mn.syntax"
  | .RepresentationList => "attributes.fls_aibb2quva4mn.syntax"
  | .Representation => "attributes.fls_aibb2quva4mn.syntax"
  | .RepresentationKind => "attributes.fls_aibb2quva4mn.syntax"
  | .Alignment => "attributes.fls_aibb2quva4mn.syntax"
  | .PrimitiveRepresentation => "attributes.fls_aibb2quva4mn.syntax"
  | .AlignmentDecrease => "attributes.fls_aibb2quva4mn.syntax"
  | .AlignmentIncrease => "attributes.fls_aibb2quva4mn.syntax"
  | .AlignmentValue => "attributes.fls_aibb2quva4mn.syntax"
  | .UnsafeContent => "attributes.fls_19LnTi3WabFd.syntax"
  | .UsedContent => "attributes.fls_7skf24auayqy.syntax"
  | .RecursionLimitContent => "attributes.fls_u2hzlzpzh7yy.syntax"
  | .TypeLengthLimitContent => "attributes.fls_tdjjuwbr7mkg.syntax"
  | .CollapseDebuginfoContent => "attributes.fls_qyudjGHZfyJH.syntax"
  | .CollapseDebuginfoKind => "attributes.fls_qyudjGHZfyJH.syntax"
  | .MacroExportContent => "attributes.fls_e0a96eb6ux3y.syntax"
  | .MacroUseContent => "attributes.fls_qxjy0f758x5s.syntax"
  | .ImportedMacroList => "attributes.fls_qxjy0f758x5s.syntax"
  | .ProcMacroContent => "attributes.fls_qkmkev85o5jf.syntax"
  | .ProcMacroAttributeContent => "attributes.fls_ejhlylrcajo.syntax"
  | .ProcMacroDeriveContent => "attributes.fls_q6qecp6e413.syntax"
  | .DeriveName => "attributes.fls_q6qecp6e413.syntax"
  | .HelperAttributeList => "attributes.fls_q6qecp6e413.syntax"
  | .PathContent => "attributes.fls_1zbaajz5prpn.syntax"
  | .NoImplicitPreludeContent => "attributes.fls_iikmhqsp1r5a.syntax"
  | .NoStdContent => "attributes.fls_9xnaxd7qbakp.syntax"
  | .GlobalAllocatorContent => "attributes.fls_fs0lcfllamj.syntax"
  | .PanicHandlerContent => "attributes.fls_ls5eryuoxlp9.syntax"
  | .WindowsSubsystemContent => "attributes.fls_1l4mnlfk5rr2.syntax"
  | .SubsystemKind => "attributes.fls_1l4mnlfk5rr2.syntax"
  | .IgnoreContent => "attributes.fls_x849a4u7h82j.syntax"
  | .IgnoreReason => "attributes.fls_x849a4u7h82j.syntax"
  | .ShouldPanicContent => "attributes.fls_aes2d94g12b9.syntax"
  | .ExpectedPanicMessage => "attributes.fls_aes2d94g12b9.syntax"
  | .TestContent => "attributes.fls_dv2j1fvvnk1t.syntax"
  | .NonExhaustiveContent => "attributes.fls_9tmvuqrmk3ug.syntax"
  | .Name => "entities-and-resolution.fls_151r19d7xbgz.syntax"
  | .VisibilityModifier => "entities-and-resolution.fls_jdknpu3kf865.syntax"
  | .CratePublicModifier => "entities-and-resolution.fls_jdknpu3kf865.syntax"
  | .SelfPublicModifier => "entities-and-resolution.fls_jdknpu3kf865.syntax"
  | .SimplePathPublicModifier => "entities-and-resolution.fls_jdknpu3kf865.syntax"
  | .SimplePublicModifier => "entities-and-resolution.fls_jdknpu3kf865.syntax"
  | .SuperPublicModifier => "entities-and-resolution.fls_jdknpu3kf865.syntax"
  | .SimplePath => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .SimplePathSegment => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .SimplePathList => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .QualifiedType => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .QualifyingTrait => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .UnqualifiedPathExpression => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .PathExpressionSegment => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .PathSegment => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .QualifiedPathExpression => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .TypePath => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .TypePathSegment => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .QualifiedFnTrait => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .QualifiedTypePath => "entities-and-resolution.fls_9i5msiuuyihf.syntax"
  | .UseImport => "entities-and-resolution.fls_9gprp17h6t1q.syntax"
  | .UseImportContent => "entities-and-resolution.fls_9gprp17h6t1q.syntax"
  | .GlobImport => "entities-and-resolution.fls_9gprp17h6t1q.syntax"
  | .NestingImport => "entities-and-resolution.fls_9gprp17h6t1q.syntax"
  | .SimpleImport => "entities-and-resolution.fls_9gprp17h6t1q.syntax"
  | .CommonPathPrefix => "entities-and-resolution.fls_9gprp17h6t1q.syntax"
  | .UseImportContentList => "entities-and-resolution.fls_9gprp17h6t1q.syntax"
  | .Expression => "expressions.syntax"
  | .ExpressionWithBlock => "expressions.syntax"
  | .ExpressionWithoutBlock => "expressions.syntax"
  | .ExpressionList => "expressions.syntax"
  | .Operand => "expressions.syntax"
  | .LeftOperand => "expressions.syntax"
  | .RightOperand => "expressions.syntax"
  | .LiteralExpression => "expressions.fls_h0dvogc64tfh.syntax"
  | .PathExpression => "expressions.fls_6l60b5hwnjbm.syntax"
  | .BlockExpression => "expressions.fls_hndm19t57wby.syntax"
  | .StatementList => "expressions.fls_hndm19t57wby.syntax"
  | .AsyncBlockExpression => "expressions.fls_aadan19t5006.syntax"
  | .ConstBlockExpression => "expressions.fls_G59PiNQkVUnQ.syntax"
  | .NamedBlockExpression => "expressions.fls_0ybsR1hEo7wV.syntax"
  | .UnsafeBlockExpression => "expressions.fls_8wnyln2nmg4y.syntax"
  | .OperatorExpression => "expressions.fls_izdv9i4spokw.syntax"
  | .BorrowExpression => "expressions.fls_qztk0bkju9u.syntax"
  | .RawBorrowExpression => "expressions.fls_vXGuvRWOLbEE.syntax"
  | .DereferenceExpression => "expressions.fls_5cm4gkt55hjh.syntax"
  | .ErrorPropagationExpression => "expressions.fls_pocsh1neugpc.syntax"
  | .NegationExpression => "expressions.fls_wrecura8u5ar.syntax"
  | .NegationOperator => "expressions.fls_wrecura8u5ar.syntax"
  | .BitwiseNegationOperator => "expressions.fls_wrecura8u5ar.syntax"
  | .SignNegationOperator => "expressions.fls_wrecura8u5ar.syntax"
  | .ArithmeticExpression => "expressions.fls_1k9mkv7rbezi.syntax"
  | .AdditionExpression => "expressions.fls_1k9mkv7rbezi.syntax"
  | .DivisionExpression => "expressions.fls_1k9mkv7rbezi.syntax"
  | .MultiplicationExpression => "expressions.fls_1k9mkv7rbezi.syntax"
  | .RemainderExpression => "expressions.fls_1k9mkv7rbezi.syntax"
  | .SubtractionExpression => "expressions.fls_1k9mkv7rbezi.syntax"
  | .BitExpression => "expressions.fls_abp6tjbz8tpn.syntax"
  | .BitAndExpression => "expressions.fls_abp6tjbz8tpn.syntax"
  | .BitOrExpression => "expressions.fls_abp6tjbz8tpn.syntax"
  | .BitXorExpression => "expressions.fls_abp6tjbz8tpn.syntax"
  | .ShiftLeftExpression => "expressions.fls_abp6tjbz8tpn.syntax"
  | .ShiftRightExpression => "expressions.fls_abp6tjbz8tpn.syntax"
  | .ComparisonExpression => "expressions.fls_nsvzzbldhq53.syntax"
  | .EqualsExpression => "expressions.fls_nsvzzbldhq53.syntax"
  | .GreaterThanExpression => "expressions.fls_nsvzzbldhq53.syntax"
  | .GreaterThanOrEqualsExpression => "expressions.fls_nsvzzbldhq53.syntax"
  | .LessThanExpression => "expressions.fls_nsvzzbldhq53.syntax"
  | .LessThanOrEqualsExpression => "expressions.fls_nsvzzbldhq53.syntax"
  | .NotEqualsExpression => "expressions.fls_nsvzzbldhq53.syntax"
  | .LazyBooleanExpression => "expressions.fls_lstusiu2c8lu.syntax"
  | .LazyAndExpression => "expressions.fls_lstusiu2c8lu.syntax"
  | .LazyOrExpression => "expressions.fls_lstusiu2c8lu.syntax"
  | .TypeCastExpression => "expressions.fls_1qhsun1vyarz.syntax"
  | .AssignmentExpression => "expressions.fls_y4by2i8dl05o.syntax"
  | .AssigneeOperand => "expressions.fls_y4by2i8dl05o.syntax"
  | .ValueOperand => "expressions.fls_y4by2i8dl05o.syntax"
  | .CompoundAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .AdditionAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .BitAndAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .BitOrAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .BitXorAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .DivisionAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .MultiplicationAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .RemainderAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .ShiftLeftAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .ShiftRightAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .SubtractionAssignmentExpression => "expressions.fls_290jmzfh7x4e.syntax"
  | .AssignedOperand => "expressions.fls_290jmzfh7x4e.syntax"
  | .ModifyingOperand => "expressions.fls_290jmzfh7x4e.syntax"
  | .UnderscoreExpression => "expressions.fls_tpwp86mronn2.syntax"
  | .ParenthesizedExpression => "expressions.fls_g0uyl7qw4c7w.syntax"
  | .ArrayExpression => "expressions.fls_xinykul167l.syntax"
  | .ArrayElementExpression => "expressions.fls_xinykul167l.syntax"
  | .ArrayElementConstructor => "expressions.fls_xinykul167l.syntax"
  | .ArrayRepetitionConstructor => "expressions.fls_xinykul167l.syntax"
  | .RepeatOperand => "expressions.fls_xinykul167l.syntax"
  | .SizeOperand => "expressions.fls_xinykul167l.syntax"
  | .IndexExpression => "expressions.fls_sxcr4aa098i6.syntax"
  | .IndexedOperand => "expressions.fls_sxcr4aa098i6.syntax"
  | .IndexingOperand => "expressions.fls_sxcr4aa098i6.syntax"
  | .TupleExpression => "expressions.fls_k64tfywtn0g8.syntax"
  | .TupleInitializerList => "expressions.fls_k64tfywtn0g8.syntax"
  | .StructExpression => "expressions.fls_8tsynkj2cufj.syntax"
  | .Constructee => "expressions.fls_8tsynkj2cufj.syntax"
  | .StructExpressionContent => "expressions.fls_8tsynkj2cufj.syntax"
  | .BaseInitializer => "expressions.fls_8tsynkj2cufj.syntax"
  | .FieldInitializerList => "expressions.fls_8tsynkj2cufj.syntax"
  | .FieldInitializer => "expressions.fls_8tsynkj2cufj.syntax"
  | .IndexedInitializer => "expressions.fls_8tsynkj2cufj.syntax"
  | .NamedInitializer => "expressions.fls_8tsynkj2cufj.syntax"
  | .ShorthandInitializer => "expressions.fls_8tsynkj2cufj.syntax"
  | .CallExpression => "expressions.fls_xa4nbfas01cj.syntax"
  | .CallOperand => "expressions.fls_xa4nbfas01cj.syntax"
  | .ArgumentOperandList => "expressions.fls_xa4nbfas01cj.syntax"
  | .MethodCallExpression => "expressions.fls_z7q8kbjwdc7g.syntax"
  | .ReceiverOperand => "expressions.fls_z7q8kbjwdc7g.syntax"
  | .MethodOperand => "expressions.fls_z7q8kbjwdc7g.syntax"
  | .FieldAccessExpression => "expressions.fls_18k3uajrgq5f.syntax"
  | .ContainerOperand => "expressions.fls_18k3uajrgq5f.syntax"
  | .FieldSelector => "expressions.fls_18k3uajrgq5f.syntax"
  | .IndexedFieldSelector => "expressions.fls_18k3uajrgq5f.syntax"
  | .NamedFieldSelector => "expressions.fls_18k3uajrgq5f.syntax"
  | .ClosureExpression => "expressions.fls_tjyexqrx0fx5.syntax"
  | .ClosureBody => "expressions.fls_tjyexqrx0fx5.syntax"
  | .ClosureBodyWithReturnType => "expressions.fls_tjyexqrx0fx5.syntax"
  | .ReturnTypeWithoutBounds => "expressions.fls_tjyexqrx0fx5.syntax"
  | .ClosureParameterList => "expressions.fls_tjyexqrx0fx5.syntax"
  | .ClosureParameter => "expressions.fls_tjyexqrx0fx5.syntax"
  | .LoopExpression => "expressions.fls_rr908hgunja7.syntax"
  | .Label => "expressions.fls_rr908hgunja7.syntax"
  | .LoopContent => "expressions.fls_rr908hgunja7.syntax"
  | .LoopBody => "expressions.fls_rr908hgunja7.syntax"
  | .ForLoopExpression => "expressions.fls_onfyolkcbeh3.syntax"
  | .InfiniteLoopExpression => "expressions.fls_sf4qnd43z2wc.syntax"
  | .WhileLoopExpression => "expressions.fls_5jjm1kt43axd.syntax"
  | .IterationExpression => "expressions.fls_5jjm1kt43axd.syntax"
  | .WhileLetLoopExpression => "expressions.fls_m6kd5i9dy8dx.syntax"
  | .LabelIndication => "expressions.fls_uusi0zej55is.syntax"
  | .BreakExpression => "expressions.fls_jr4tpuyksr75.syntax"
  | .ContinueExpression => "expressions.fls_sjwrlwvpulp.syntax"
  | .RangeExpression => "expressions.fls_18swodqqzadj.syntax"
  | .RangeFromExpression => "expressions.fls_18swodqqzadj.syntax"
  | .RangeFromToExpression => "expressions.fls_18swodqqzadj.syntax"
  | .RangeFullExpression => "expressions.fls_18swodqqzadj.syntax"
  | .RangeInclusiveExpression => "expressions.fls_18swodqqzadj.syntax"
  | .RangeToExpression => "expressions.fls_18swodqqzadj.syntax"
  | .RangeToInclusiveExpression => "expressions.fls_18swodqqzadj.syntax"
  | .RangeExpressionLowBound => "expressions.fls_18swodqqzadj.syntax"
  | .RangeExpressionHighBound => "expressions.fls_18swodqqzadj.syntax"
  | .IfExpression => "expressions.fls_mkut7gut49gi.syntax"
  | .ElseExpression => "expressions.fls_mkut7gut49gi.syntax"
  | .IfLetExpression => "expressions.fls_p0t1ch115tra.syntax"
  | .MatchExpression => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmList => "expressions.fls_e5td0fa92fay.syntax"
  | .IntermediateMatchArm => "expressions.fls_e5td0fa92fay.syntax"
  | .FinalMatchArm => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmMatcher => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmGuard => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmGuardConditions => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmGuardChain => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmGuardCondition => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmGuardLetPattern => "expressions.fls_e5td0fa92fay.syntax"
  | .MatchArmGuardOperand => "expressions.fls_e5td0fa92fay.syntax"
  | .ReturnExpression => "expressions.fls_8l74abhlxzdl.syntax"
  | .AwaitExpression => "expressions.fls_hyrbmfmf6r8g.syntax"
  | .FutureOperand => "expressions.fls_hyrbmfmf6r8g.syntax"
  | .AbiSpecification => "ffi.fls_usgd0xlijoxv.syntax"
  | .AbiKind => "ffi.fls_usgd0xlijoxv.syntax"
  | .ExternalBlock => "ffi.fls_tmoh3y9oyqsy.syntax"
  | .ExternItem => "ffi.fls_tmoh3y9oyqsy.syntax"
  | .ExternalItemWithVisibility => "ffi.fls_tmoh3y9oyqsy.syntax"
  | .FunctionDeclaration => "functions.syntax"
  | .FunctionQualifierList => "functions.syntax"
  | .FunctionParameterList => "functions.syntax"
  | .FunctionParameter => "functions.syntax"
  | .FunctionParameterCore => "functions.syntax"
  | .ReturnType => "functions.syntax"
  | .FunctionBody => "functions.syntax"
  | .SelfParameter => "functions.syntax"
  | .ShorthandSelf => "functions.syntax"
  | .TypedSelf => "functions.syntax"
  | .VariadicPart => "functions.fls_mtPH3Q90xNwE.syntax"
  | .GenericParameterList => "generics.fls_vhpwge5123cm.syntax"
  | .GenericParameter => "generics.fls_vhpwge5123cm.syntax"
  | .ConstantParameter => "generics.fls_vhpwge5123cm.syntax"
  | .ConstantParameterInitializer => "generics.fls_vhpwge5123cm.syntax"
  | .LifetimeParameter => "generics.fls_vhpwge5123cm.syntax"
  | .TypeParameter => "generics.fls_vhpwge5123cm.syntax"
  | .TypeParameterInitializer => "generics.fls_vhpwge5123cm.syntax"
  | .WhereClause => "generics.fls_7nv8ualeaqe3.syntax"
  | .WhereClausePredicateList => "generics.fls_7nv8ualeaqe3.syntax"
  | .WhereClausePredicate => "generics.fls_7nv8ualeaqe3.syntax"
  | .LifetimeBoundPredicate => "generics.fls_7nv8ualeaqe3.syntax"
  | .TypeBoundPredicate => "generics.fls_7nv8ualeaqe3.syntax"
  | .GenericArgumentList => "generics.fls_utuu8mdbuyxm.syntax"
  | .GenericArgument => "generics.fls_utuu8mdbuyxm.syntax"
  | .BindingArgument => "generics.fls_utuu8mdbuyxm.syntax"
  | .BindingBoundArgument => "generics.fls_utuu8mdbuyxm.syntax"
  | .ConstantArgument => "generics.fls_utuu8mdbuyxm.syntax"
  | .LifetimeArgument => "generics.fls_utuu8mdbuyxm.syntax"
  | .TypeArgument => "generics.fls_utuu8mdbuyxm.syntax"
  | .Implementation => "implementations.syntax"
  | .InherentImplementation => "implementations.syntax"
  | .TraitImplementation => "implementations.syntax"
  | .ImplementingType => "implementations.syntax"
  | .ImplementedTrait => "implementations.syntax"
  | .ImplementationBody => "implementations.syntax"
  | .RegisterName => "inline-assembly.fls_j9l8wn6wgm06.syntax"
  | .ExplicitRegisterName => "inline-assembly.fls_j9l8wn6wgm06.syntax"
  | .RegisterClassName => "inline-assembly.fls_pz2ioqchjtym.syntax"
  | .RegisterArgument => "inline-assembly.fls_hejgghwzblf.syntax"
  | .DirectionModifier => "inline-assembly.fls_hejgghwzblf.syntax"
  | .RegisterExpression => "inline-assembly.fls_hejgghwzblf.syntax"
  | .InputOutputRegisterExpression => "inline-assembly.fls_hejgghwzblf.syntax"
  | .InputRegisterExpression => "inline-assembly.fls_hejgghwzblf.syntax"
  | .OutputRegisterExpression => "inline-assembly.fls_hejgghwzblf.syntax"
  | .SimpleRegisterExpression => "inline-assembly.fls_hejgghwzblf.syntax"
  | .ConstRegisterExpression => "inline-assembly.fls_hejgghwzblf.syntax"
  | .SymPathExpression => "inline-assembly.fls_hejgghwzblf.syntax"
  | .AssemblyCodeBlock => "inline-assembly.fls_e0896uk0mdyl.syntax"
  | .AssemblyTemplate => "inline-assembly.fls_e0896uk0mdyl.syntax"
  | .AssemblyInstruction => "inline-assembly.fls_e0896uk0mdyl.syntax"
  | .AbiClobber => "inline-assembly.fls_a3joqzqp1v9d.syntax"
  | .AbiKindList => "inline-assembly.fls_a3joqzqp1v9d.syntax"
  | .AssemblyOption => "inline-assembly.fls_ylli0ortyegk.syntax"
  | .OptionList => "inline-assembly.fls_ylli0ortyegk.syntax"
  | .Option => "inline-assembly.fls_ylli0ortyegk.syntax"
  | .AsmArguments => "inline-assembly.fls_qezwyridmjob.syntax"
  | .GlobalAsmArguments => "inline-assembly.fls_qezwyridmjob.syntax"
  | .AssemblyAttributeRegisterArgument => "inline-assembly.fls_qezwyridmjob.syntax"
  | .AssemblyAttributeAbiClobber => "inline-assembly.fls_qezwyridmjob.syntax"
  | .AssemblyAttributeAssemblyOption => "inline-assembly.fls_qezwyridmjob.syntax"
  | .LabelBlock => "inline-assembly.fls_qezwyridmjob.syntax"
  | .Item => "items.syntax"
  | .ItemWithVisibility => "items.syntax"
  | .MacroItem => "items.syntax"
  | .ItemSafety => "items.syntax"
  | .LexicalElement => "lexical-elements.fls_fgnllgz5k3e6.syntax"
  | .Punctuation => "lexical-elements.fls_fgnllgz5k3e6.syntax"
  | .Delimiter => "lexical-elements.fls_fgnllgz5k3e6.syntax"
  | .Identifier => "lexical-elements.fls_21vnag69kbwe.syntax"
  | .IdentifierList => "lexical-elements.fls_21vnag69kbwe.syntax"
  | .NonKeywordIdentifier => "lexical-elements.fls_21vnag69kbwe.syntax"
  | .RawIdentifier => "lexical-elements.fls_21vnag69kbwe.syntax"
  | .PureIdentifier => "lexical-elements.fls_21vnag69kbwe.syntax"
  | .IdentifierOrUnderscore => "lexical-elements.fls_21vnag69kbwe.syntax"
  | .Renaming => "lexical-elements.fls_21vnag69kbwe.syntax"
  | .Literal => "lexical-elements.fls_nrkd5wpi64oo.syntax"
  | .ByteLiteral => "lexical-elements.fls_2ifjqwnw03ms.syntax"
  | .ByteContent => "lexical-elements.fls_2ifjqwnw03ms.syntax"
  | .ByteEscape => "lexical-elements.fls_2ifjqwnw03ms.syntax"
  | .ByteStringLiteral => "lexical-elements.fls_fqaffyrjob7v.syntax"
  | .SimpleByteStringLiteral => "lexical-elements.fls_msbaxfC09VkK.syntax"
  | .SimpleByteStringContent => "lexical-elements.fls_msbaxfC09VkK.syntax"
  | .RawByteStringLiteral => "lexical-elements.fls_jps9102q0qfi.syntax"
  | .RawByteStringContent => "lexical-elements.fls_jps9102q0qfi.syntax"
  | .NestedRawByteStringContent => "lexical-elements.fls_jps9102q0qfi.syntax"
  | .CStringLiteral => "lexical-elements.fls_U1gHCy16emVe.syntax"
  | .SimpleCStringLiteral => "lexical-elements.fls_p090c5oTnElW.syntax"
  | .SimpleCStringContent => "lexical-elements.fls_p090c5oTnElW.syntax"
  | .RawCStringLiteral => "lexical-elements.fls_G4LdypF3rL6i.syntax"
  | .RawCStringContent => "lexical-elements.fls_G4LdypF3rL6i.syntax"
  | .NestedRawCStringContent => "lexical-elements.fls_G4LdypF3rL6i.syntax"
  | .NumericLiteral => "lexical-elements.fls_hv9jtycp0o1y.syntax"
  | .IntegerLiteral => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .IntegerContent => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .BinaryLiteral => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .BinaryDigitOrUnderscore => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .BinaryDigit => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .DecimalLiteral => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .DecimalDigitOrUnderscore => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .DecimalDigit => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .HexadecimalLiteral => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .HexadecimalDigitOrUnderscore => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .HexadecimalDigit => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .OctalLiteral => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .OctalDigitOrUnderscore => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .OctalDigit => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .IntegerSuffix => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .SignedIntegerSuffix => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .UnsignedIntegerSuffix => "lexical-elements.fls_2ed4axpsy9u0.syntax"
  | .FloatLiteral => "lexical-elements.fls_29tlg1vyqay2.syntax"
  | .FloatExponent => "lexical-elements.fls_29tlg1vyqay2.syntax"
  | .ExponentLetter => "lexical-elements.fls_29tlg1vyqay2.syntax"
  | .ExponentSign => "lexical-elements.fls_29tlg1vyqay2.syntax"
  | .ExponentMagnitude => "lexical-elements.fls_29tlg1vyqay2.syntax"
  | .FloatSuffix => "lexical-elements.fls_29tlg1vyqay2.syntax"
  | .CharacterLiteral => "lexical-elements.fls_ypa86oqxhn9u.syntax"
  | .CharacterContent => "lexical-elements.fls_ypa86oqxhn9u.syntax"
  | .AsciiEscape => "lexical-elements.fls_ypa86oqxhn9u.syntax"
  | .StringLiteral => "lexical-elements.fls_boyhlu5srp6u.syntax"
  | .SimpleStringLiteral => "lexical-elements.fls_hucd52suu6it.syntax"
  | .SimpleStringContent => "lexical-elements.fls_hucd52suu6it.syntax"
  | .RawStringLiteral => "lexical-elements.fls_usr6iuwpwqqh.syntax"
  | .RawStringContent => "lexical-elements.fls_usr6iuwpwqqh.syntax"
  | .NestedRawStringContent => "lexical-elements.fls_usr6iuwpwqqh.syntax"
  | .BooleanLiteral => "lexical-elements.fls_jkab8eevzbte.syntax"
  | .Comment => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .BlockCommentOrDoc => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .LineCommentOrDoc => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .LineComment => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .BlockComment => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .InnerBlockDoc => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .InnerLineDoc => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .OuterBlockDoc => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .OuterLineDoc => "lexical-elements.fls_q8l2jza7d9xa.syntax"
  | .Keyword => "lexical-elements.fls_lish33a1naw5.syntax"
  | .StrictKeyword => "lexical-elements.fls_mec5cg5aptf8.syntax"
  | .ReservedKeyword => "lexical-elements.fls_cbsgp6k0qa82.syntax"
  | .WeakKeyword => "lexical-elements.fls_9kjpxri0axvg.syntax"
  | .MacroRulesDeclaration => "macros.fls_xa7lp0zg1ol2.syntax"
  | .MacroRulesDefinition => "macros.fls_xa7lp0zg1ol2.syntax"
  | .MacroRuleList => "macros.fls_xa7lp0zg1ol2.syntax"
  | .MacroRule => "macros.fls_xa7lp0zg1ol2.syntax"
  | .MacroMatcher => "macros.fls_xa7lp0zg1ol2.syntax"
  | .MacroTranscriber => "macros.fls_xa7lp0zg1ol2.syntax"
  | .MacroMatch => "macros.fls_xa7lp0zg1ol2.syntax"
  | .MacroMetavariableMatch => "macros.fls_8nzypdu9j3ge.syntax"
  | .MacroMetavariable => "macros.fls_8nzypdu9j3ge.syntax"
  | .MacroFragmentSpecifier => "macros.fls_8nzypdu9j3ge.syntax"
  | .MacroMetavariableIndication => "macros.fls_8nzypdu9j3ge.syntax"
  | .MacroRepetitionMatch => "macros.fls_k01lsksqtq1r.syntax"
  | .MacroRepetitionMatchContent => "macros.fls_k01lsksqtq1r.syntax"
  | .MacroRepetitionTranscriber => "macros.fls_k01lsksqtq1r.syntax"
  | .MacroRepetitionOperator => "macros.fls_k01lsksqtq1r.syntax"
  | .MacroInvocation => "macros.fls_vnvt40pa48n8.syntax"
  | .DelimitedTokenTree => "macros.fls_vnvt40pa48n8.syntax"
  | .TokenTree => "macros.fls_vnvt40pa48n8.syntax"
  | .TerminatedMacroInvocation => "macros.fls_vnvt40pa48n8.syntax"
  | .Pattern => "patterns.syntax"
  | .PatternList => "patterns.syntax"
  | .PatternWithoutAlternation => "patterns.syntax"
  | .PatternWithoutRange => "patterns.syntax"
  | .IdentifierPattern => "patterns.fls_7bxv8lybxm18.syntax"
  | .BoundPattern => "patterns.fls_7bxv8lybxm18.syntax"
  | .LiteralPattern => "patterns.fls_2krxnq8q9ef1.syntax"
  | .ParenthesizedPattern => "patterns.fls_1xit18et4ohh.syntax"
  | .PathPattern => "patterns.fls_uloyjbaso8pz.syntax"
  | .RangePattern => "patterns.fls_6tl1fx99yn6c.syntax"
  | .HalfOpenRangePattern => "patterns.fls_6tl1fx99yn6c.syntax"
  | .InclusiveRangePattern => "patterns.fls_6tl1fx99yn6c.syntax"
  | .ExclusiveRangePattern => "patterns.fls_6tl1fx99yn6c.syntax"
  | .ObsoleteRangePattern => "patterns.fls_6tl1fx99yn6c.syntax"
  | .RangePatternLowBound => "patterns.fls_6tl1fx99yn6c.syntax"
  | .RangePatternHighBound => "patterns.fls_6tl1fx99yn6c.syntax"
  | .RangePatternBound => "patterns.fls_6tl1fx99yn6c.syntax"
  | .ReferencePattern => "patterns.fls_d2sc9hl3v0mk.syntax"
  | .RestPattern => "patterns.fls_7wpgnp4kjq82.syntax"
  | .SlicePattern => "patterns.fls_qte70mgzpras.syntax"
  | .StructPattern => "patterns.fls_7dbd5t2750ce.syntax"
  | .Deconstructee => "patterns.fls_7dbd5t2750ce.syntax"
  | .RecordStructPattern => "patterns.fls_nruvg0es3kx7.syntax"
  | .RecordStructPatternContent => "patterns.fls_nruvg0es3kx7.syntax"
  | .RecordStructRestPattern => "patterns.fls_nruvg0es3kx7.syntax"
  | .FieldDeconstructorList => "patterns.fls_nruvg0es3kx7.syntax"
  | .FieldDeconstructor => "patterns.fls_nruvg0es3kx7.syntax"
  | .IndexedDeconstructor => "patterns.fls_nruvg0es3kx7.syntax"
  | .NamedDeconstructor => "patterns.fls_nruvg0es3kx7.syntax"
  | .ShorthandDeconstructor => "patterns.fls_nruvg0es3kx7.syntax"
  | .FieldIndex => "patterns.fls_nruvg0es3kx7.syntax"
  | .TupleStructPattern => "patterns.fls_vlrto778v49m.syntax"
  | .TuplePattern => "patterns.fls_urbr5rg9206v.syntax"
  | .UnderscorePattern => "patterns.fls_qfsfnql1t7m.syntax"
  | .Binding => "patterns.fls_qssijtofa9i8.syntax"
  | .SourceFile => "program-structure-and-compilation.fls_s35hob3i7lr.syntax"
  | .ZeroWidthNoBreakSpace => "program-structure-and-compilation.fls_s35hob3i7lr.syntax"
  | .Shebang => "program-structure-and-compilation.fls_s35hob3i7lr.syntax"
  | .NewLine => "program-structure-and-compilation.fls_s35hob3i7lr.syntax"
  | .ModuleDeclaration => "program-structure-and-compilation.fls_e9hwvqsib5d5.syntax"
  | .ModuleSpecification => "program-structure-and-compilation.fls_e9hwvqsib5d5.syntax"
  | .InlineModuleSpecification => "program-structure-and-compilation.fls_e9hwvqsib5d5.syntax"
  | .OutlineModuleSpecification => "program-structure-and-compilation.fls_e9hwvqsib5d5.syntax"
  | .ExternalCrateImport => "program-structure-and-compilation.fls_gklst7joeo33.syntax"
  | .CrateIndication => "program-structure-and-compilation.fls_gklst7joeo33.syntax"
  | .Statement => "statements.syntax"
  | .LetStatement => "statements.fls_yivm43r5wnp1.syntax"
  | .LetInitializer => "statements.fls_yivm43r5wnp1.syntax"
  | .ExpressionStatement => "statements.fls_1pg5ig740tg1.syntax"
  | .TypeSpecification => "types-and-traits.fls_kwsBxMQNTRnL.syntax"
  | .TypeSpecificationList => "types-and-traits.fls_kwsBxMQNTRnL.syntax"
  | .TypeSpecificationWithoutBounds => "types-and-traits.fls_kwsBxMQNTRnL.syntax"
  | .TypeAscription => "types-and-traits.fls_kwsBxMQNTRnL.syntax"
  | .ArrayTypeSpecification => "types-and-traits.fls_uj0kpjwyld60.syntax"
  | .ElementType => "types-and-traits.fls_uj0kpjwyld60.syntax"
  | .SliceTypeSpecification => "types-and-traits.fls_vpbikb73dw4k.syntax"
  | .TupleTypeSpecification => "types-and-traits.fls_4ckl3n2ko3i4.syntax"
  | .TupleFieldList => "types-and-traits.fls_4ckl3n2ko3i4.syntax"
  | .TupleField => "types-and-traits.fls_4ckl3n2ko3i4.syntax"
  | .EnumDeclaration => "types-and-traits.fls_szibmtfv117b.syntax"
  | .EnumVariantList => "types-and-traits.fls_szibmtfv117b.syntax"
  | .EnumVariant => "types-and-traits.fls_szibmtfv117b.syntax"
  | .EnumVariantKind => "types-and-traits.fls_szibmtfv117b.syntax"
  | .DiscriminantInitializer => "types-and-traits.fls_szibmtfv117b.syntax"
  | .StructDeclaration => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .RecordStructDeclaration => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .RecordStructFieldList => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .RecordStructField => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .TupleStructDeclaration => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .TupleStructFieldList => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .TupleStructField => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .UnitStructDeclaration => "types-and-traits.fls_9ucqbbd0s2yo.syntax"
  | .UnionDeclaration => "types-and-traits.fls_fmdn7n7s413d.syntax"
  | .RawPointerTypeSpecification => "types-and-traits.fls_ppd1xwve3tr7.syntax"
  | .ReferenceTypeSpecification => "types-and-traits.fls_142vncdktbin.syntax"
  | .FunctionPointerTypeSpecification => "types-and-traits.fls_xztr1kebz8bo.syntax"
  | .FunctionPointerTypeQualifierList => "types-and-traits.fls_xztr1kebz8bo.syntax"
  | .FunctionPointerTypeParameterList => "types-and-traits.fls_xztr1kebz8bo.syntax"
  | .FunctionPointerTypeParameter => "types-and-traits.fls_xztr1kebz8bo.syntax"
  | .FunctionPointerTypeParameterCore => "types-and-traits.fls_xztr1kebz8bo.syntax"
  | .ImplTraitTypeSpecification => "types-and-traits.fls_3xqobbu7wfsf.syntax"
  | .ImplTraitTypeSpecificationOneBound => "types-and-traits.fls_3xqobbu7wfsf.syntax"
  | .UseCaptures => "types-and-traits.fls_3xqobbu7wfsf.syntax"
  | .UseCapturesGenericArgs => "types-and-traits.fls_3xqobbu7wfsf.syntax"
  | .UseCapturesGenericArg => "types-and-traits.fls_3xqobbu7wfsf.syntax"
  | .TraitObjectTypeSpecification => "types-and-traits.fls_qa98qdi42orq.syntax"
  | .TraitObjectTypeSpecificationOneBound => "types-and-traits.fls_qa98qdi42orq.syntax"
  | .InferredType => "types-and-traits.fls_s45k21yn4qur.syntax"
  | .NeverType => "types-and-traits.fls_98lnexk53ru4.syntax"
  | .ParenthesizedTypeSpecification => "types-and-traits.fls_olbj67eyxz2k.syntax"
  | .TypeAliasDeclaration => "types-and-traits.fls_kgvleup5mdhq.syntax"
  | .InitializationType => "types-and-traits.fls_kgvleup5mdhq.syntax"
  | .TraitDeclaration => "types-and-traits.fls_85vx1qfa061i.syntax"
  | .SupertraitList => "types-and-traits.fls_85vx1qfa061i.syntax"
  | .TraitBody => "types-and-traits.fls_85vx1qfa061i.syntax"
  | .TypeBoundList => "types-and-traits.fls_jeoas4n6su4.syntax"
  | .TypeBound => "types-and-traits.fls_jeoas4n6su4.syntax"
  | .LifetimeIndication => "types-and-traits.fls_jeoas4n6su4.syntax"
  | .LifetimeIndicationList => "types-and-traits.fls_jeoas4n6su4.syntax"
  | .ParenthesizedTraitBound => "types-and-traits.fls_jeoas4n6su4.syntax"
  | .TraitBound => "types-and-traits.fls_jeoas4n6su4.syntax"
  | .ForGenericParameterList => "types-and-traits.fls_jeoas4n6su4.syntax"
  | .Lifetime => "types-and-traits.fls_yqcygq3y6m5j.syntax"
  | .AttributedLifetime => "types-and-traits.fls_yqcygq3y6m5j.syntax"
  | .AttributedLifetimeList => "types-and-traits.fls_yqcygq3y6m5j.syntax"
  | .ConstantDeclaration => "values.fls_ixjc5jaamx84.syntax"
  | .ConstantInitializer => "values.fls_ixjc5jaamx84.syntax"
  | .StaticDeclaration => "values.fls_xdvdl2ssnhlo.syntax"
  | .StaticInitializer => "values.fls_xdvdl2ssnhlo.syntax"
  | .Feature => "attributes.fls_Vj39b83o4Q5L"
  | .SubjectExpression => "expressions.fls_pwut2jbmk66k"
  | .SubjectLetExpression => "expressions.fls_361q9ljc6ybz"
  | .MatchArmGuardConditionOperand => "expressions.fls_3TGpt9OGydQi"
  | .MatchArmGuardScrutinee => "expressions.fls_7OkU5RVrAyev"
  | .AsciiCharacter => "lexical-elements.fls_PIDKEm8GiLNL"
  | .RawIdentifierKeyword => "lexical-elements.fls_ls7ymvgd5kfa"
  | .XID_Start => "lexical-elements.fls_aqj9aguczgqs"
  | .XID_Continue => "lexical-elements.fls_aqj9aguczgqs"
  | .ByteCharacter => "lexical-elements.fls_3hpzf12h60u4"
  | .SimpleByteStringCharacter => "lexical-elements.fls_3dcqhuosqb84"
  | .CharacterLiteralCharacter => "lexical-elements.fls_j9q9ton57rvl"
  | .UnicodeEscape => "lexical-elements.fls_5v9gx22g5wPm"
  | .SimpleStringCharacter => "lexical-elements.fls_1pdzwkt5txfj"
  | .StringContinuation => "lexical-elements.fls_wawtu6j3fiqn"
  | .MacroMatchToken => "macros.fls_ikzjsq8heyk6"
  | .MacroRepetitionSeparator => "macros.fls_4ps4x4513xau"
  | .NonDelimitedToken => "macros.fls_wushtmw9qt3y"

end Rust.Grammar.Fls
