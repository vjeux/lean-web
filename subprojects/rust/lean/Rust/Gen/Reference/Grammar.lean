/- Written by `rust-texts gen`, and edited by nobody. -/
import Rust.Grammar.Notation

/-!
# The grammar of the Reference

The 351 productions of The Rust Reference, each as it stands there, with the rule or the section that it is in and its term below.
-/

namespace Rust.Grammar.Reference

open Expr

/-- The names of the productions. -/
inductive Name where
  -- attributes
  | InnerAttribute
  | OuterAttribute
  | Attr
  | AttrInput
  | MetaItem
  | MetaSeq
  | MetaItemInner
  | MetaWord
  | MetaNameValueStr
  | MetaListPaths
  | MetaListIdents
  | MetaListNameValueStr
  | InlineAttribute
  | CollapseDebuginfoAttribute
  | CollapseDebuginfoOption
  -- lexer
  | COMMENT
  | LINE_COMMENT
  | BLOCK_COMMENT
  | INNER_LINE_DOC
  | LINE_DOC_COMMENT_CONTENT
  | INNER_BLOCK_DOC
  | OUTER_LINE_DOC
  | OUTER_BLOCK_DOC
  | BLOCK_CHAR
  | DOC_BLOCK_CHAR
  | NESTED_BLOCK_DOC_COMMENT
  -- configuration
  | ConfigurationPredicate
  | ConfigurationOption
  | ConfigurationAll
  | ConfigurationAny
  | ConfigurationNot
  | ConfigurationPredicateList
  | CfgAttribute
  | CfgAttrAttribute
  | CfgAttrs
  | CfgSelect
  | CfgSelectArms
  | CfgSelectConfigurationPredicate
  -- items
  | Crate
  -- expressions
  | Expression
  | ExpressionWithoutBlock
  | ExpressionWithoutBlockNoAttrs
  | ExpressionWithBlock
  | ExpressionWithBlockNoAttrs
  | ArrayExpression
  | ArrayElements
  | IndexExpression
  | AwaitExpression
  | BlockExpression
  | BlockExpressionNoInnerAttributes
  | Statements
  | AsyncBlockExpression
  | ConstBlockExpression
  | UnsafeBlockExpression
  | CallExpression
  | CallParams
  | ClosureExpression
  | ClosureParameters
  | ClosureParam
  | FieldExpression
  | GroupedExpression
  | IfExpression
  | Conditions
  | LetChain
  | LetChainCondition
  | ExcludedConditions
  | LiteralExpression
  | LoopExpression
  | InfiniteLoopExpression
  | PredicateLoopExpression
  | IteratorLoopExpression
  | LoopLabel
  | BreakExpression
  | LabelBlockExpression
  | ContinueExpression
  | MatchExpression
  | Scrutinee
  | MatchArms
  | MatchArm
  | MatchArmGuard
  | MatchConditions
  | MatchGuardChain
  | MatchGuardCondition
  | MatchGuardScrutinee
  | ExcludedMatchConditions
  | MethodCallExpression
  | OperatorExpression
  | BorrowExpression
  | DereferenceExpression
  | TryPropagationExpression
  | NegationExpression
  | ArithmeticOrLogicalExpression
  | ComparisonExpression
  | LazyBooleanExpression
  | TypeCastExpression
  | AssignmentExpression
  | CompoundAssignmentExpression
  | PathExpression
  | RangeExpression
  | RangeExpr
  | RangeFromExpr
  | RangeToExpr
  | RangeFullExpr
  | RangeInclusiveExpr
  | RangeToInclusiveExpr
  | ReturnExpression
  | StructExpression
  | StructExprFields
  | StructExprField
  | StructBase
  | TupleExpression
  | TupleElements
  | TupleIndexingExpression
  | UnderscoreExpression
  -- lexer
  | IDENTIFIER_OR_KEYWORD
  | XID_Start
  | XID_Continue
  | RAW_IDENTIFIER
  | NON_KEYWORD_IDENTIFIER
  | IDENTIFIER
  | RESERVED_RAW_IDENTIFIER
  -- assembly
  | AsmArgs
  | FormatString
  | AsmAttrFormatString
  | AsmOperand
  | AsmAttrOperand
  | ClobberAbi
  | AsmOptions
  | AsmOption
  | RegOperand
  | ParamName
  | DualDirSpecExpression
  | RegSpec
  | RegisterClass
  | ExplicitRegister
  | DirSpec
  | DualDirSpec
  -- lexer
  | CHAR
  | ASCII
  | NUL
  | EOF
  -- items
  | Item
  | VisItem
  | MacroItem
  | AssociatedItem
  | ConstantItem
  | Enumeration
  | EnumVariants
  | EnumVariant
  | EnumVariantTuple
  | EnumVariantStruct
  | EnumVariantDiscriminant
  | ExternCrate
  | CrateRef
  | AsClause
  | ExternBlock
  | ExternalItem
  | Function
  | FunctionQualifiers
  | ItemSafety
  | Abi
  | FunctionParameters
  | SelfParam
  | ShorthandSelf
  | TypedSelf
  | FunctionParam
  | FunctionParamPattern
  | FunctionReturnType
  | GenericParams
  | GenericParam
  | LifetimeParam
  | TypeParam
  | ConstParam
  | WhereClause
  | WhereClauseItem
  | LifetimeWhereClauseItem
  | TypeBoundWhereClauseItem
  | Implementation
  | InherentImpl
  | TraitImpl
  | Module
  | StaticItem
  | Struct
  | StructStruct
  | TupleStruct
  | StructFields
  | StructField
  | TupleFields
  | TupleField
  | Trait
  | TypeAlias
  | Union
  | UseDeclaration
  | UseTree
  -- lexer
  | STRICT_KEYWORDS
  | RESERVED_KEYWORDS
  | WEAK_KEYWORDS
  -- macros
  | MacroRulesDefinition
  | MacroRulesDef
  | MacroRules
  | MacroRule
  | MacroMatcher
  | MacroMatch
  | MacroFragSpec
  | MacroRepSep
  | MacroRepOp
  | MacroTranscriber
  | MacroInvocation
  | DelimTokenTree
  | TokenTree
  | MacroInvocationSemi
  -- paths
  | SimplePath
  | SimplePathSegment
  | PathInExpression
  | PathExprSegment
  | PathIdentSegment
  | GenericArgs
  | GenericArgList
  | TypeList
  | GenericArg
  | GenericArgsConst
  | GenericArgsBinding
  | GenericArgsBounds
  | QualifiedPathInExpression
  | QualifiedPathType
  | QualifiedPathInType
  | TypePath
  | TypePathSegment
  -- patterns
  | Pattern
  | PatternNoTopAlt
  | PatternWithoutModernRange
  | LiteralPattern
  | IdentifierPattern
  | WildcardPattern
  | RestPattern
  | ModernRangePattern
  | RangeExclusivePattern
  | RangeInclusivePattern
  | RangeFromPattern
  | RangeToExclusivePattern
  | RangeToInclusivePattern
  | ObsoleteRangePattern
  | RangePatternBound
  | ReferencePattern
  | StructPattern
  | StructPatternElements
  | StructPatternFields
  | StructPatternField
  | StructPatternEtCetera
  | TupleStructPattern
  | TupleStructItems
  | TuplePattern
  | TuplePatternItems
  | GroupedPattern
  | SlicePattern
  | SlicePatternItems
  | PathPattern
  -- attributes
  | ProcMacroDeriveAttribute
  | DeriveMacroName
  | DeriveMacroAttributes
  -- lexer
  | SHEBANG
  | SHEBANG_BLOCK_COMMENT
  | SHEBANG_NESTED_BLOCK_COMMENT
  -- statements
  | Statement
  | LetStatement
  | ExpressionStatement
  -- lexer
  | Token
  | SUFFIX
  | CHAR_LITERAL
  | QUOTE_ESCAPE
  | ASCII_ESCAPE
  | UNICODE_ESCAPE
  | STRING_LITERAL
  | STRING_CONTINUE
  | RAW_STRING_LITERAL
  | RAW_STRING_CONTENT
  | RAW_STRING_CONTENT_HASHED
  | BYTE_LITERAL
  | ASCII_FOR_CHAR
  | BYTE_ESCAPE
  | BYTE_STRING_LITERAL
  | ASCII_FOR_STRING
  | RAW_BYTE_STRING_LITERAL
  | RAW_BYTE_STRING_CONTENT
  | RAW_BYTE_STRING_CONTENT_HASHED
  | ASCII_FOR_RAW
  | C_STRING_LITERAL
  | RAW_C_STRING_LITERAL
  | RAW_C_STRING_CONTENT
  | RAW_C_STRING_CONTENT_HASHED
  | INTEGER_LITERAL
  | DEC_LITERAL
  | BIN_LITERAL
  | OCT_LITERAL
  | HEX_LITERAL
  | BIN_DIGIT
  | OCT_DIGIT
  | DEC_DIGIT
  | HEX_DIGIT
  | RESERVED_FLOAT
  | TUPLE_INDEX
  | FLOAT_LITERAL
  | FLOAT_EXPONENT
  | LIFETIME_TOKEN
  | LIFETIME_OR_LABEL
  | RAW_LIFETIME
  | RESERVED_RAW_LIFETIME
  | PUNCTUATION
  | RESERVED_TOKEN
  | RESERVED_TOKEN_DOUBLE_QUOTE
  | RESERVED_TOKEN_SINGLE_QUOTE
  | RESERVED_TOKEN_POUND
  | RESERVED_TOKEN_LIFETIME
  | RESERVED_GUARDED_STRING_LITERAL
  | RESERVED_POUNDS
  -- miscellaneous
  | Bounds
  | Bound
  | TraitBound
  | LifetimeBounds
  | Lifetime
  | UseBound
  | UseBoundGenericArgs
  | UseBoundGenericArg
  | ForLifetimes
  -- types
  | «Type»
  | TypeNoBounds
  | ParenthesizedType
  | ArrayType
  | BareFunctionType
  | FunctionTypeQualifiers
  | BareFunctionReturnType
  | FunctionParametersMaybeNamedVariadic
  | MaybeNamedFunctionParameters
  | MaybeNamedParam
  | MaybeNamedFunctionParametersVariadic
  | ImplTraitType
  | ImplTraitTypeOneBound
  | InferredType
  | NeverType
  | ReferenceType
  | RawPointerType
  | SliceType
  | TraitObjectType
  | TraitObjectTypeOneBound
  | TupleType
  -- items
  | Visibility
  -- lexer
  | WHITESPACE
  | TAB
  | LF
  | CR
  | SP
  -- What only the library's own source has, by features that are not stable.
  | BoundConstness
  | BuiltinSyntax
  | Defaultness
  | ImplRestriction
  | MacroDefinition
  | TraitAlias
  | TryBlockExpression
  deriving DecidableEq, Repr

/-- What each production says. -/
def rule : Name → Expr Name
  -- attributes.syntax:
  -- InnerAttribute -> `#` `!` `[` Attr `]`
  | .InnerAttribute =>
    seq [text "#", text "!", text "[", name .Attr, text "]"]
  -- attributes.syntax:
  -- OuterAttribute -> `#` `[` Attr `]`
  | .OuterAttribute =>
    seq [text "#", text "[", name .Attr, text "]"]
  -- attributes.syntax:
  -- Attr ->
  --       SimplePath AttrInput?
  --     | `unsafe` `(` SimplePath AttrInput? `)`
  | .Attr =>
    choice [seq [name .SimplePath, optional (name .AttrInput)], seq [text "unsafe", text "(", name .SimplePath, optional (name .AttrInput), text ")"]]
  -- attributes.syntax:
  -- AttrInput ->
  --       DelimTokenTree
  --     | `=` Expression
  | .AttrInput =>
    choice [name .DelimTokenTree, seq [text "=", name .Expression]]
  -- attributes.meta.syntax:
  -- @root MetaItem ->
  --       SimplePath
  --     | SimplePath `=` Expression
  --     | SimplePath `(` MetaSeq? `)`
  | .MetaItem =>
    choice [name .SimplePath, seq [name .SimplePath, text "=", name .Expression], seq [name .SimplePath, text "(", optional (name .MetaSeq), text ")"]]
  -- attributes.meta.syntax:
  -- MetaSeq ->
  --     MetaItemInner ( `,` MetaItemInner )* `,`?
  | .MetaSeq =>
    seq [name .MetaItemInner, any (seq [text ",", name .MetaItemInner]), optional (text ",")]
  -- attributes.meta.syntax:
  -- MetaItemInner ->
  --       MetaItem
  --     | Expression
  | .MetaItemInner =>
    choice [name .MetaItem, name .Expression]
  -- attributes.meta.builtin-syntax:
  -- @root MetaWord ->
  --     IDENTIFIER
  | .MetaWord =>
    name .IDENTIFIER
  -- attributes.meta.builtin-syntax:
  -- MetaNameValueStr ->
  --     IDENTIFIER `=` (STRING_LITERAL | RAW_STRING_LITERAL)
  | .MetaNameValueStr =>
    seq [name .IDENTIFIER, text "=", choice [name .STRING_LITERAL, name .RAW_STRING_LITERAL]]
  -- attributes.meta.builtin-syntax:
  -- @root MetaListPaths ->
  --     IDENTIFIER `(` ( SimplePath (`,` SimplePath)* `,`? )? `)`
  | .MetaListPaths =>
    seq [name .IDENTIFIER, text "(", optional (seq [name .SimplePath, any (seq [text ",", name .SimplePath]), optional (text ",")]), text ")"]
  -- attributes.meta.builtin-syntax:
  -- @root MetaListIdents ->
  --     IDENTIFIER `(` ( IDENTIFIER (`,` IDENTIFIER)* `,`? )? `)`
  | .MetaListIdents =>
    seq [name .IDENTIFIER, text "(", optional (seq [name .IDENTIFIER, any (seq [text ",", name .IDENTIFIER]), optional (text ",")]), text ")"]
  -- attributes.meta.builtin-syntax:
  -- @root MetaListNameValueStr ->
  --     IDENTIFIER `(` ( MetaNameValueStr (`,` MetaNameValueStr)* `,`? )? `)`
  | .MetaListNameValueStr =>
    seq [name .IDENTIFIER, text "(", optional (seq [name .MetaNameValueStr, any (seq [text ",", name .MetaNameValueStr]), optional (text ",")]), text ")"]
  -- attributes.codegen.inline.syntax:
  -- @root InlineAttribute ->
  --       `inline` `(` `always` `)`
  --     | `inline` `(` `never` `)`
  --     | `inline`
  | .InlineAttribute =>
    choice [seq [text "inline", text "(", text "always", text ")"], seq [text "inline", text "(", text "never", text ")"], text "inline"]
  -- attributes.debugger.collapse_debuginfo.syntax:
  -- @root CollapseDebuginfoAttribute -> `collapse_debuginfo` `(` CollapseDebuginfoOption `)`
  | .CollapseDebuginfoAttribute =>
    seq [text "collapse_debuginfo", text "(", name .CollapseDebuginfoOption, text ")"]
  -- attributes.debugger.collapse_debuginfo.syntax:
  -- CollapseDebuginfoOption ->
  --       `yes`
  --     | `no`
  --     | `external`
  | .CollapseDebuginfoOption =>
    choice [text "yes", text "no", text "external"]
  -- comments.syntax:
  -- @root COMMENT ->
  --       LINE_COMMENT
  --     | INNER_LINE_DOC
  --     | OUTER_LINE_DOC
  --     | INNER_BLOCK_DOC
  --     | OUTER_BLOCK_DOC
  --     | BLOCK_COMMENT
  | .COMMENT =>
    choice [name .LINE_COMMENT, name .INNER_LINE_DOC, name .OUTER_LINE_DOC, name .INNER_BLOCK_DOC, name .OUTER_BLOCK_DOC, name .BLOCK_COMMENT]
  -- comments.syntax:
  -- LINE_COMMENT ->
  --       `//` (~[`/` `!` LF] | `//`) ~LF*
  --     | `//` EOF
  --     | `//` _immediately followed by LF_
  | .LINE_COMMENT =>
    choice [seq [text "//", choice [except (choice [range '/' '/', range '!' '!', name .LF]), text "//"], any (except (name .LF))], seq [text "//", name .EOF], seq [text "//", isNext (name .LF)]]
  -- comments.syntax:
  -- BLOCK_COMMENT ->
  --     `/*` ^
  --       ( BLOCK_COMMENT | BLOCK_CHAR )*
  --     `*/`
  | .BLOCK_COMMENT =>
    seq [text "/*", cut, any (choice [name .BLOCK_COMMENT, name .BLOCK_CHAR]), text "*/"]
  -- comments.syntax:
  -- INNER_LINE_DOC ->
  --     `//!` ^ LINE_DOC_COMMENT_CONTENT (LF | EOF)
  | .INNER_LINE_DOC =>
    seq [text "//!", cut, name .LINE_DOC_COMMENT_CONTENT, choice [name .LF, name .EOF]]
  -- comments.syntax:
  -- LINE_DOC_COMMENT_CONTENT -> (!CR ~LF)*
  | .LINE_DOC_COMMENT_CONTENT =>
    any (seq [notNext (name .CR), except (name .LF)])
  -- comments.syntax:
  -- INNER_BLOCK_DOC ->
  --     `/*!` ^ ( NESTED_BLOCK_DOC_COMMENT | DOC_BLOCK_CHAR )* `*/`
  | .INNER_BLOCK_DOC =>
    seq [text "/*!", cut, any (choice [name .NESTED_BLOCK_DOC_COMMENT, name .DOC_BLOCK_CHAR]), text "*/"]
  -- comments.syntax:
  -- OUTER_LINE_DOC ->
  --     `///` ^ LINE_DOC_COMMENT_CONTENT (LF | EOF)
  | .OUTER_LINE_DOC =>
    seq [text "///", cut, name .LINE_DOC_COMMENT_CONTENT, choice [name .LF, name .EOF]]
  -- comments.syntax:
  -- OUTER_BLOCK_DOC ->
  --     `/**` ![`*` `/`]
  --       ^
  --       ~[`*` CR]
  --       ( NESTED_BLOCK_DOC_COMMENT | DOC_BLOCK_CHAR )*
  --     `*/`
  | .OUTER_BLOCK_DOC =>
    seq [text "/**", notNext (choice [range '*' '*', range '/' '/']), cut, except (choice [range '*' '*', name .CR]), any (choice [name .NESTED_BLOCK_DOC_COMMENT, name .DOC_BLOCK_CHAR]), text "*/"]
  -- comments.syntax:
  -- BLOCK_CHAR -> !`*/` CHAR
  | .BLOCK_CHAR =>
    seq [notNext (text "*/"), name .CHAR]
  -- comments.syntax:
  -- DOC_BLOCK_CHAR -> (!(`*/` | CR) CHAR)
  | .DOC_BLOCK_CHAR =>
    seq [notNext (choice [text "*/", name .CR]), name .CHAR]
  -- comments.syntax:
  -- NESTED_BLOCK_DOC_COMMENT ->
  --     `/*` ( NESTED_BLOCK_DOC_COMMENT | DOC_BLOCK_CHAR )* `*/`
  | .NESTED_BLOCK_DOC_COMMENT =>
    seq [text "/*", any (choice [name .NESTED_BLOCK_DOC_COMMENT, name .DOC_BLOCK_CHAR]), text "*/"]
  -- cfg.syntax:
  -- ConfigurationPredicate ->
  --       ConfigurationOption
  --     | ConfigurationAll
  --     | ConfigurationAny
  --     | ConfigurationNot
  --     | `true`
  --     | `false`
  | .ConfigurationPredicate =>
    choice [name .ConfigurationOption, name .ConfigurationAll, name .ConfigurationAny, name .ConfigurationNot, text "true", text "false"]
  -- cfg.syntax:
  -- ConfigurationOption ->
  --     IDENTIFIER ( `=` ( STRING_LITERAL | RAW_STRING_LITERAL ) )?
  | .ConfigurationOption =>
    seq [name .IDENTIFIER, optional (seq [text "=", choice [name .STRING_LITERAL, name .RAW_STRING_LITERAL]])]
  -- cfg.syntax:
  -- ConfigurationAll ->
  --     `all` `(` ConfigurationPredicateList? `)`
  | .ConfigurationAll =>
    seq [text "all", text "(", optional (name .ConfigurationPredicateList), text ")"]
  -- cfg.syntax:
  -- ConfigurationAny ->
  --     `any` `(` ConfigurationPredicateList? `)`
  | .ConfigurationAny =>
    seq [text "any", text "(", optional (name .ConfigurationPredicateList), text ")"]
  -- cfg.syntax:
  -- ConfigurationNot ->
  --     `not` `(` ConfigurationPredicate `)`
  | .ConfigurationNot =>
    seq [text "not", text "(", name .ConfigurationPredicate, text ")"]
  -- cfg.syntax:
  -- ConfigurationPredicateList ->
  --     ConfigurationPredicate (`,` ConfigurationPredicate)* `,`?
  | .ConfigurationPredicateList =>
    seq [name .ConfigurationPredicate, any (seq [text ",", name .ConfigurationPredicate]), optional (text ",")]
  -- cfg.attr.syntax:
  -- @root CfgAttribute -> `cfg` `(` ConfigurationPredicate `)`
  | .CfgAttribute =>
    seq [text "cfg", text "(", name .ConfigurationPredicate, text ")"]
  -- cfg.cfg_attr.syntax:
  -- @root CfgAttrAttribute -> `cfg_attr` `(` ConfigurationPredicate `,` CfgAttrs? `)`
  | .CfgAttrAttribute =>
    seq [text "cfg_attr", text "(", name .ConfigurationPredicate, text ",", optional (name .CfgAttrs), text ")"]
  -- cfg.cfg_attr.syntax:
  -- CfgAttrs -> Attr (`,` Attr)* `,`?
  | .CfgAttrs =>
    seq [name .Attr, any (seq [text ",", name .Attr]), optional (text ",")]
  -- cfg.cfg_select.syntax:
  -- @root CfgSelect -> CfgSelectArms?
  | .CfgSelect =>
    optional (name .CfgSelectArms)
  -- cfg.cfg_select.syntax:
  -- CfgSelectArms ->
  --     CfgSelectConfigurationPredicate `=>`
  --     (
  --         `{` ^ TokenTree `}` `,`? CfgSelectArms?
  --       | ExpressionWithBlockNoAttrs `,`? CfgSelectArms?
  --       | ExpressionWithoutBlockNoAttrs ( `,` CfgSelectArms? )?
  --     )
  | .CfgSelectArms =>
    seq [name .CfgSelectConfigurationPredicate, text "=>", choice [seq [text "{", cut, name .TokenTree, text "}", optional (text ","), optional (name .CfgSelectArms)], seq [name .ExpressionWithBlockNoAttrs, optional (text ","), optional (name .CfgSelectArms)], seq [name .ExpressionWithoutBlockNoAttrs, optional (seq [text ",", optional (name .CfgSelectArms)])]]]
  -- cfg.cfg_select.syntax:
  -- CfgSelectConfigurationPredicate ->
  --     ConfigurationPredicate | `_`
  | .CfgSelectConfigurationPredicate =>
    choice [name .ConfigurationPredicate, text "_"]
  -- crate.syntax:
  -- @root Crate ->
  --     InnerAttribute*
  --     Item*
  | .Crate =>
    seq [any (name .InnerAttribute), any (name .Item)]
  -- expr.syntax:
  -- Expression ->
  --       ExpressionWithoutBlock
  --     | ExpressionWithBlock
  | .Expression =>
    choice [name .ExpressionWithoutBlock, name .ExpressionWithBlock]
  -- expr.syntax:
  -- ExpressionWithoutBlock ->
  --     OuterAttribute* ExpressionWithoutBlockNoAttrs
  | .ExpressionWithoutBlock =>
    seq [any (name .OuterAttribute), name .ExpressionWithoutBlockNoAttrs]
  -- expr.syntax:
  -- ExpressionWithoutBlockNoAttrs ->
  --       LiteralExpression
  --     | PathExpression
  --     | OperatorExpression
  --     | GroupedExpression
  --     | ArrayExpression
  --     | AwaitExpression
  --     | IndexExpression
  --     | TupleExpression
  --     | TupleIndexingExpression
  --     | StructExpression
  --     | CallExpression
  --     | MethodCallExpression
  --     | FieldExpression
  --     | ClosureExpression
  --     | AsyncBlockExpression
  --     | ContinueExpression
  --     | BreakExpression
  --     | RangeExpression
  --     | ReturnExpression
  --     | UnderscoreExpression
  --     | MacroInvocation
  | .ExpressionWithoutBlockNoAttrs =>
    choice [name .LiteralExpression, name .PathExpression, name .OperatorExpression, name .GroupedExpression, name .ArrayExpression, name .AwaitExpression, name .IndexExpression, name .TupleExpression, name .TupleIndexingExpression, name .StructExpression, name .CallExpression, name .MethodCallExpression, name .FieldExpression, name .ClosureExpression, name .AsyncBlockExpression, name .ContinueExpression, name .BreakExpression, name .RangeExpression, name .ReturnExpression, name .UnderscoreExpression, name .MacroInvocation]
  -- expr.syntax:
  -- ExpressionWithBlock ->
  --     OuterAttribute* ExpressionWithBlockNoAttrs
  | .ExpressionWithBlock =>
    seq [any (name .OuterAttribute), name .ExpressionWithBlockNoAttrs]
  -- expr.syntax:
  -- ExpressionWithBlockNoAttrs ->
  --       BlockExpression
  --     | ConstBlockExpression
  --     | UnsafeBlockExpression
  --     | LoopExpression
  --     | IfExpression
  --     | MatchExpression
  | .ExpressionWithBlockNoAttrs =>
    choice [name .BlockExpression, name .ConstBlockExpression, name .UnsafeBlockExpression, name .LoopExpression, name .IfExpression, name .MatchExpression]
  -- expr.array.syntax:
  -- ArrayExpression -> `[` ArrayElements? `]`
  | .ArrayExpression =>
    seq [text "[", optional (name .ArrayElements), text "]"]
  -- expr.array.syntax:
  -- ArrayElements ->
  --       Expression ( `,` Expression )* `,`?
  --     | Expression `;` Expression
  | .ArrayElements =>
    choice [seq [name .Expression, any (seq [text ",", name .Expression]), optional (text ",")], seq [name .Expression, text ";", name .Expression]]
  -- expr.array.index.syntax:
  -- IndexExpression -> Expression `[` Expression `]`
  | .IndexExpression =>
    seq [name .Expression, text "[", name .Expression, text "]"]
  -- expr.await.syntax:
  -- AwaitExpression -> Expression `.` `await`
  | .AwaitExpression =>
    seq [name .Expression, text ".", text "await"]
  -- expr.block.syntax:
  -- BlockExpression ->
  --     `{`
  --         InnerAttribute*
  --         Statements?
  --     `}`
  | .BlockExpression =>
    seq [text "{", any (name .InnerAttribute), optional (name .Statements), text "}"]
  -- expr.block.syntax:
  -- BlockExpressionNoInnerAttributes ->
  --     `{`
  --         Statements?
  --     `}`
  | .BlockExpressionNoInnerAttributes =>
    seq [text "{", optional (name .Statements), text "}"]
  -- expr.block.syntax:
  -- Statements ->
  --       Statement+
  --     | Statement+ ExpressionWithoutBlock
  --     | ExpressionWithoutBlock
  | .Statements =>
    choice [some (name .Statement), seq [some (name .Statement), name .ExpressionWithoutBlock], name .ExpressionWithoutBlock]
  -- expr.block.async.syntax:
  -- AsyncBlockExpression -> `async` `move`? BlockExpression
  | .AsyncBlockExpression =>
    seq [text "async", optional (text "move"), name .BlockExpression]
  -- expr.block.const.syntax:
  -- ConstBlockExpression -> `const` BlockExpression
  | .ConstBlockExpression =>
    seq [text "const", name .BlockExpression]
  -- expr.block.unsafe.syntax:
  -- UnsafeBlockExpression -> `unsafe` BlockExpression
  | .UnsafeBlockExpression =>
    seq [text "unsafe", name .BlockExpression]
  -- expr.call.syntax:
  -- CallExpression -> Expression `(` CallParams? `)`
  | .CallExpression =>
    seq [name .Expression, text "(", optional (name .CallParams), text ")"]
  -- expr.call.syntax:
  -- CallParams -> Expression ( `,` Expression )* `,`?
  | .CallParams =>
    seq [name .Expression, any (seq [text ",", name .Expression]), optional (text ",")]
  -- expr.closure.syntax:
  -- ClosureExpression ->
  --     `async`?[^cl-async-edition]
  --     `move`?
  --     ( `||` | `|` ClosureParameters? `|` )
  --     (Expression | `->` TypeNoBounds BlockExpression)
  | .ClosureExpression =>
    seq [optional (text "async"), optional (text "move"), choice [text "||", seq [text "|", optional (name .ClosureParameters), text "|"]], choice [name .Expression, seq [text "->", name .TypeNoBounds, name .BlockExpression]]]
  -- expr.closure.syntax:
  -- ClosureParameters -> ClosureParam (`,` ClosureParam)* `,`?
  | .ClosureParameters =>
    seq [name .ClosureParam, any (seq [text ",", name .ClosureParam]), optional (text ",")]
  -- expr.closure.syntax:
  -- ClosureParam -> OuterAttribute* PatternNoTopAlt ( `:` Type )?
  | .ClosureParam =>
    seq [any (name .OuterAttribute), name .PatternNoTopAlt, optional (seq [text ":", name .«Type»])]
  -- expr.field.syntax:
  -- FieldExpression -> Expression `.` IDENTIFIER
  | .FieldExpression =>
    seq [name .Expression, text ".", name .IDENTIFIER]
  -- expr.paren.syntax:
  -- GroupedExpression -> `(` Expression `)`
  | .GroupedExpression =>
    seq [text "(", name .Expression, text ")"]
  -- expr.if.syntax:
  -- IfExpression ->
  --     `if` Conditions BlockExpressionNoInnerAttributes
  --     (`else` ( BlockExpressionNoInnerAttributes | IfExpression ) )?
  | .IfExpression =>
    seq [text "if", name .Conditions, name .BlockExpressionNoInnerAttributes, optional (seq [text "else", choice [name .BlockExpressionNoInnerAttributes, name .IfExpression]])]
  -- expr.if.syntax:
  -- Conditions ->
  --       Expression _except [StructExpression]_
  --     | LetChain
  | .Conditions =>
    choice [such (name .Expression) .except [name .StructExpression], name .LetChain]
  -- expr.if.syntax:
  -- LetChain -> LetChainCondition ( `&&` LetChainCondition )*
  | .LetChain =>
    seq [name .LetChainCondition, any (seq [text "&&", name .LetChainCondition])]
  -- expr.if.syntax:
  -- LetChainCondition ->
  --       Expression _except [ExcludedConditions]_
  --     | OuterAttribute* `let` Pattern `=` Scrutinee _except [ExcludedConditions]_
  | .LetChainCondition =>
    choice [such (name .Expression) .except [name .ExcludedConditions], seq [any (name .OuterAttribute), text "let", name .Pattern, text "=", such (name .Scrutinee) .except [name .ExcludedConditions]]]
  -- expr.if.syntax:
  -- @root ExcludedConditions ->
  --       StructExpression
  --     | LazyBooleanExpression
  --     | RangeExpr
  --     | RangeFromExpr
  --     | RangeInclusiveExpr
  --     | AssignmentExpression
  --     | CompoundAssignmentExpression
  | .ExcludedConditions =>
    choice [name .StructExpression, name .LazyBooleanExpression, name .RangeExpr, name .RangeFromExpr, name .RangeInclusiveExpr, name .AssignmentExpression, name .CompoundAssignmentExpression]
  -- expr.literal.syntax:
  -- LiteralExpression ->
  --       CHAR_LITERAL
  --     | STRING_LITERAL
  --     | RAW_STRING_LITERAL
  --     | BYTE_LITERAL
  --     | BYTE_STRING_LITERAL
  --     | RAW_BYTE_STRING_LITERAL
  --     | C_STRING_LITERAL
  --     | RAW_C_STRING_LITERAL
  --     | INTEGER_LITERAL
  --     | FLOAT_LITERAL
  --     | `true`
  --     | `false`
  | .LiteralExpression =>
    choice [name .CHAR_LITERAL, name .STRING_LITERAL, name .RAW_STRING_LITERAL, name .BYTE_LITERAL, name .BYTE_STRING_LITERAL, name .RAW_BYTE_STRING_LITERAL, name .C_STRING_LITERAL, name .RAW_C_STRING_LITERAL, name .INTEGER_LITERAL, name .FLOAT_LITERAL, text "true", text "false"]
  -- expr.loop.syntax:
  -- LoopExpression ->
  --     LoopLabel? (
  --         InfiniteLoopExpression
  --       | PredicateLoopExpression
  --       | IteratorLoopExpression
  --       | LabelBlockExpression
  --     )
  | .LoopExpression =>
    seq [optional (name .LoopLabel), choice [name .InfiniteLoopExpression, name .PredicateLoopExpression, name .IteratorLoopExpression, name .LabelBlockExpression]]
  -- expr.loop.infinite.syntax:
  -- InfiniteLoopExpression -> `loop` BlockExpression
  | .InfiniteLoopExpression =>
    seq [text "loop", name .BlockExpression]
  -- expr.loop.while.syntax:
  -- PredicateLoopExpression -> `while` Conditions BlockExpression
  | .PredicateLoopExpression =>
    seq [text "while", name .Conditions, name .BlockExpression]
  -- expr.loop.for.syntax:
  -- IteratorLoopExpression ->
  --     `for` Pattern `in` Expression _except [StructExpression]_ BlockExpression
  | .IteratorLoopExpression =>
    seq [text "for", name .Pattern, text "in", such (name .Expression) .except [name .StructExpression], name .BlockExpression]
  -- expr.loop.label.syntax:
  -- LoopLabel -> LIFETIME_OR_LABEL `:`
  | .LoopLabel =>
    seq [name .LIFETIME_OR_LABEL, text ":"]
  -- expr.loop.break.syntax:
  -- BreakExpression -> `break` LIFETIME_OR_LABEL? Expression?
  | .BreakExpression =>
    seq [text "break", optional (name .LIFETIME_OR_LABEL), optional (name .Expression)]
  -- expr.loop.block-labels.syntax:
  -- LabelBlockExpression -> BlockExpression
  | .LabelBlockExpression =>
    name .BlockExpression
  -- expr.loop.continue.syntax:
  -- ContinueExpression -> `continue` LIFETIME_OR_LABEL?
  | .ContinueExpression =>
    seq [text "continue", optional (name .LIFETIME_OR_LABEL)]
  -- expr.match.syntax:
  -- MatchExpression ->
  --     `match` Scrutinee `{`
  --         InnerAttribute*
  --         MatchArms?
  --     `}`
  | .MatchExpression =>
    seq [text "match", name .Scrutinee, text "{", any (name .InnerAttribute), optional (name .MatchArms), text "}"]
  -- expr.match.syntax:
  -- Scrutinee -> Expression _except [StructExpression]_
  | .Scrutinee =>
    such (name .Expression) .except [name .StructExpression]
  -- expr.match.syntax:
  -- MatchArms ->
  --     ( MatchArm `=>` ( ExpressionWithoutBlock `,` | ExpressionWithBlock `,`? ) )*
  --     MatchArm `=>` Expression `,`?
  | .MatchArms =>
    seq [any (seq [name .MatchArm, text "=>", choice [seq [name .ExpressionWithoutBlock, text ","], seq [name .ExpressionWithBlock, optional (text ",")]]]), name .MatchArm, text "=>", name .Expression, optional (text ",")]
  -- expr.match.syntax:
  -- MatchArm -> OuterAttribute* Pattern MatchArmGuard?
  | .MatchArm =>
    seq [any (name .OuterAttribute), name .Pattern, optional (name .MatchArmGuard)]
  -- expr.match.syntax:
  -- MatchArmGuard -> `if` MatchConditions
  | .MatchArmGuard =>
    seq [text "if", name .MatchConditions]
  -- expr.match.syntax:
  -- MatchConditions ->
  --      MatchGuardChain
  --    | Expression
  | .MatchConditions =>
    choice [name .MatchGuardChain, name .Expression]
  -- expr.match.syntax:
  -- MatchGuardChain -> MatchGuardCondition ( `&&` MatchGuardCondition )*
  | .MatchGuardChain =>
    seq [name .MatchGuardCondition, any (seq [text "&&", name .MatchGuardCondition])]
  -- expr.match.syntax:
  -- MatchGuardCondition ->
  --      Expression _except [ExcludedMatchConditions]_
  --    | OuterAttribute* `let` Pattern `=` MatchGuardScrutinee
  | .MatchGuardCondition =>
    choice [such (name .Expression) .except [name .ExcludedMatchConditions], seq [any (name .OuterAttribute), text "let", name .Pattern, text "=", name .MatchGuardScrutinee]]
  -- expr.match.syntax:
  -- MatchGuardScrutinee -> Expression _except [ExcludedMatchConditions]_
  | .MatchGuardScrutinee =>
    such (name .Expression) .except [name .ExcludedMatchConditions]
  -- expr.match.syntax:
  -- @root ExcludedMatchConditions ->
  --       LazyBooleanExpression
  --     | RangeExpr
  --     | RangeFromExpr
  --     | RangeInclusiveExpr
  --     | AssignmentExpression
  --     | CompoundAssignmentExpression
  | .ExcludedMatchConditions =>
    choice [name .LazyBooleanExpression, name .RangeExpr, name .RangeFromExpr, name .RangeInclusiveExpr, name .AssignmentExpression, name .CompoundAssignmentExpression]
  -- expr.method.syntax:
  -- MethodCallExpression -> Expression `.` PathExprSegment `(`CallParams? `)`
  | .MethodCallExpression =>
    seq [name .Expression, text ".", name .PathExprSegment, text "(", optional (name .CallParams), text ")"]
  -- expr.operator.syntax:
  -- OperatorExpression ->
  --       BorrowExpression
  --     | DereferenceExpression
  --     | TryPropagationExpression
  --     | NegationExpression
  --     | ArithmeticOrLogicalExpression
  --     | ComparisonExpression
  --     | LazyBooleanExpression
  --     | TypeCastExpression
  --     | AssignmentExpression
  --     | CompoundAssignmentExpression
  | .OperatorExpression =>
    choice [name .BorrowExpression, name .DereferenceExpression, name .TryPropagationExpression, name .NegationExpression, name .ArithmeticOrLogicalExpression, name .ComparisonExpression, name .LazyBooleanExpression, name .TypeCastExpression, name .AssignmentExpression, name .CompoundAssignmentExpression]
  -- expr.operator.borrow.syntax:
  -- BorrowExpression ->
  --       (`&`|`&&`) Expression
  --     | (`&`|`&&`) `mut` Expression
  --     | (`&`|`&&`) `raw` `const` Expression
  --     | (`&`|`&&`) `raw` `mut` Expression
  | .BorrowExpression =>
    choice [seq [choice [text "&", text "&&"], name .Expression], seq [choice [text "&", text "&&"], text "mut", name .Expression], seq [choice [text "&", text "&&"], text "raw", text "const", name .Expression], seq [choice [text "&", text "&&"], text "raw", text "mut", name .Expression]]
  -- expr.deref.syntax:
  -- DereferenceExpression -> `*` Expression
  | .DereferenceExpression =>
    seq [text "*", name .Expression]
  -- expr.try.syntax:
  -- TryPropagationExpression -> Expression `?`
  | .TryPropagationExpression =>
    seq [name .Expression, text "?"]
  -- expr.negate.syntax:
  -- NegationExpression ->
  --       `-` Expression
  --     | `!` Expression
  | .NegationExpression =>
    choice [seq [text "-", name .Expression], seq [text "!", name .Expression]]
  -- expr.arith-logic.syntax:
  -- ArithmeticOrLogicalExpression ->
  --       Expression `+` Expression
  --     | Expression `-` Expression
  --     | Expression `*` Expression
  --     | Expression `/` Expression
  --     | Expression `%` Expression
  --     | Expression `&` Expression
  --     | Expression `|` Expression
  --     | Expression `^` Expression
  --     | Expression `<<` Expression
  --     | Expression `>>` Expression
  | .ArithmeticOrLogicalExpression =>
    choice [seq [name .Expression, text "+", name .Expression], seq [name .Expression, text "-", name .Expression], seq [name .Expression, text "*", name .Expression], seq [name .Expression, text "/", name .Expression], seq [name .Expression, text "%", name .Expression], seq [name .Expression, text "&", name .Expression], seq [name .Expression, text "|", name .Expression], seq [name .Expression, text "^", name .Expression], seq [name .Expression, text "<<", name .Expression], seq [name .Expression, text ">>", name .Expression]]
  -- expr.cmp.syntax:
  -- ComparisonExpression ->
  --       Expression `==` Expression
  --     | Expression `!=` Expression
  --     | Expression `>` Expression
  --     | Expression `<` Expression
  --     | Expression `>=` Expression
  --     | Expression `<=` Expression
  | .ComparisonExpression =>
    choice [seq [name .Expression, text "==", name .Expression], seq [name .Expression, text "!=", name .Expression], seq [name .Expression, text ">", name .Expression], seq [name .Expression, text "<", name .Expression], seq [name .Expression, text ">=", name .Expression], seq [name .Expression, text "<=", name .Expression]]
  -- expr.bool-logic.syntax:
  -- LazyBooleanExpression ->
  --       Expression `||` Expression
  --     | Expression `&&` Expression
  | .LazyBooleanExpression =>
    choice [seq [name .Expression, text "||", name .Expression], seq [name .Expression, text "&&", name .Expression]]
  -- expr.as.syntax:
  -- TypeCastExpression -> Expression `as` TypeNoBounds
  | .TypeCastExpression =>
    seq [name .Expression, text "as", name .TypeNoBounds]
  -- expr.assign.syntax:
  -- AssignmentExpression -> Expression `=` Expression
  | .AssignmentExpression =>
    seq [name .Expression, text "=", name .Expression]
  -- expr.compound-assign.syntax:
  -- CompoundAssignmentExpression ->
  --       Expression `+=` Expression
  --     | Expression `-=` Expression
  --     | Expression `*=` Expression
  --     | Expression `/=` Expression
  --     | Expression `%=` Expression
  --     | Expression `&=` Expression
  --     | Expression `|=` Expression
  --     | Expression `^=` Expression
  --     | Expression `<<=` Expression
  --     | Expression `>>=` Expression
  | .CompoundAssignmentExpression =>
    choice [seq [name .Expression, text "+=", name .Expression], seq [name .Expression, text "-=", name .Expression], seq [name .Expression, text "*=", name .Expression], seq [name .Expression, text "/=", name .Expression], seq [name .Expression, text "%=", name .Expression], seq [name .Expression, text "&=", name .Expression], seq [name .Expression, text "|=", name .Expression], seq [name .Expression, text "^=", name .Expression], seq [name .Expression, text "<<=", name .Expression], seq [name .Expression, text ">>=", name .Expression]]
  -- expr.path.syntax:
  -- PathExpression ->
  --       PathInExpression
  --     | QualifiedPathInExpression
  | .PathExpression =>
    choice [name .PathInExpression, name .QualifiedPathInExpression]
  -- expr.range.syntax:
  -- RangeExpression ->
  --       RangeExpr
  --     | RangeFromExpr
  --     | RangeToExpr
  --     | RangeFullExpr
  --     | RangeInclusiveExpr
  --     | RangeToInclusiveExpr
  | .RangeExpression =>
    choice [name .RangeExpr, name .RangeFromExpr, name .RangeToExpr, name .RangeFullExpr, name .RangeInclusiveExpr, name .RangeToInclusiveExpr]
  -- expr.range.syntax:
  -- RangeExpr -> Expression `..` Expression
  | .RangeExpr =>
    seq [name .Expression, text "..", name .Expression]
  -- expr.range.syntax:
  -- RangeFromExpr -> Expression `..`
  | .RangeFromExpr =>
    seq [name .Expression, text ".."]
  -- expr.range.syntax:
  -- RangeToExpr -> `..` Expression
  | .RangeToExpr =>
    seq [text "..", name .Expression]
  -- expr.range.syntax:
  -- RangeFullExpr -> `..`
  | .RangeFullExpr =>
    text ".."
  -- expr.range.syntax:
  -- RangeInclusiveExpr -> Expression `..=` Expression
  | .RangeInclusiveExpr =>
    seq [name .Expression, text "..=", name .Expression]
  -- expr.range.syntax:
  -- RangeToInclusiveExpr -> `..=` Expression
  | .RangeToInclusiveExpr =>
    seq [text "..=", name .Expression]
  -- expr.return.syntax:
  -- ReturnExpression -> `return` Expression?
  | .ReturnExpression =>
    seq [text "return", optional (name .Expression)]
  -- expr.struct.syntax:
  -- StructExpression ->
  --     PathInExpression `{` (StructExprFields | StructBase)? `}`
  | .StructExpression =>
    seq [name .PathInExpression, text "{", optional (choice [name .StructExprFields, name .StructBase]), text "}"]
  -- expr.struct.syntax:
  -- StructExprFields ->
  --     StructExprField (`,` StructExprField)* (`,` StructBase | `,`?)
  | .StructExprFields =>
    seq [name .StructExprField, any (seq [text ",", name .StructExprField]), choice [seq [text ",", name .StructBase], optional (text ",")]]
  -- expr.struct.syntax:
  -- StructExprField ->
  --     OuterAttribute*
  --     (
  --         IDENTIFIER
  --       | (IDENTIFIER | TUPLE_INDEX) `:` Expression
  --     )
  | .StructExprField =>
    seq [any (name .OuterAttribute), choice [name .IDENTIFIER, seq [choice [name .IDENTIFIER, name .TUPLE_INDEX], text ":", name .Expression]]]
  -- expr.struct.syntax:
  -- StructBase -> `..` Expression
  | .StructBase =>
    seq [text "..", name .Expression]
  -- expr.tuple.syntax:
  -- TupleExpression -> `(` TupleElements? `)`
  | .TupleExpression =>
    seq [text "(", optional (name .TupleElements), text ")"]
  -- expr.tuple.syntax:
  -- TupleElements -> ( Expression `,` )+ Expression?
  | .TupleElements =>
    seq [some (seq [name .Expression, text ","]), optional (name .Expression)]
  -- expr.tuple-index.syntax:
  -- TupleIndexingExpression -> Expression `.` TUPLE_INDEX
  | .TupleIndexingExpression =>
    seq [name .Expression, text ".", name .TUPLE_INDEX]
  -- expr.placeholder.syntax:
  -- UnderscoreExpression -> `_`
  | .UnderscoreExpression =>
    text "_"
  -- ident.syntax:
  -- IDENTIFIER_OR_KEYWORD -> ( XID_Start | `_` ) XID_Continue*
  | .IDENTIFIER_OR_KEYWORD =>
    seq [choice [name .XID_Start, text "_"], any (name .XID_Continue)]
  -- ident.syntax:
  -- XID_Start -> <`XID_Start` defined by Unicode>
  | .XID_Start =>
    property .xidStart
  -- ident.syntax:
  -- XID_Continue -> <`XID_Continue` defined by Unicode>
  | .XID_Continue =>
    property .xidContinue
  -- ident.syntax:
  -- RAW_IDENTIFIER -> `r#` IDENTIFIER_OR_KEYWORD
  | .RAW_IDENTIFIER =>
    seq [text "r#", name .IDENTIFIER_OR_KEYWORD]
  -- ident.syntax:
  -- NON_KEYWORD_IDENTIFIER -> IDENTIFIER_OR_KEYWORD _except a [strict][lex.keywords.strict] or [reserved][lex.keywords.reserved] keyword_
  | .NON_KEYWORD_IDENTIFIER =>
    such (name .IDENTIFIER_OR_KEYWORD) .noKeyword [name .STRICT_KEYWORDS, name .RESERVED_KEYWORDS]
  -- ident.syntax:
  -- IDENTIFIER -> NON_KEYWORD_IDENTIFIER | RAW_IDENTIFIER
  | .IDENTIFIER =>
    choice [name .NON_KEYWORD_IDENTIFIER, name .RAW_IDENTIFIER]
  -- ident.syntax:
  -- RESERVED_RAW_IDENTIFIER ->
  --     `r#` (`_` | `crate` | `self` | `Self` | `super`) !XID_Continue
  | .RESERVED_RAW_IDENTIFIER =>
    seq [text "r#", choice [text "_", text "crate", text "self", text "Self", text "super"], notNext (name .XID_Continue)]
  -- asm.syntax:
  -- @root AsmArgs -> AsmAttrFormatString (`,` AsmAttrFormatString)* (`,` AsmAttrOperand)* `,`?
  | .AsmArgs =>
    seq [name .AsmAttrFormatString, any (seq [text ",", name .AsmAttrFormatString]), any (seq [text ",", name .AsmAttrOperand]), optional (text ",")]
  -- asm.syntax:
  -- FormatString -> STRING_LITERAL | RAW_STRING_LITERAL | MacroInvocation
  | .FormatString =>
    choice [name .STRING_LITERAL, name .RAW_STRING_LITERAL, name .MacroInvocation]
  -- asm.syntax:
  -- AsmAttrFormatString -> (OuterAttribute)* FormatString
  | .AsmAttrFormatString =>
    seq [any (name .OuterAttribute), name .FormatString]
  -- asm.syntax:
  -- AsmOperand ->
  --       ClobberAbi
  --     | AsmOptions
  --     | RegOperand
  | .AsmOperand =>
    choice [name .ClobberAbi, name .AsmOptions, name .RegOperand]
  -- asm.syntax:
  -- AsmAttrOperand -> (OuterAttribute)* AsmOperand
  | .AsmAttrOperand =>
    seq [any (name .OuterAttribute), name .AsmOperand]
  -- asm.syntax:
  -- ClobberAbi -> `clobber_abi` `(` Abi (`,` Abi)* `,`? `)`
  | .ClobberAbi =>
    seq [text "clobber_abi", text "(", name .Abi, any (seq [text ",", name .Abi]), optional (text ","), text ")"]
  -- asm.syntax:
  -- AsmOptions ->
  --     `options` `(` ( AsmOption (`,` AsmOption)* `,`? )? `)`
  | .AsmOptions =>
    seq [text "options", text "(", optional (seq [name .AsmOption, any (seq [text ",", name .AsmOption]), optional (text ",")]), text ")"]
  -- asm.syntax:
  -- AsmOption ->
  --       `pure`
  --     | `nomem`
  --     | `readonly`
  --     | `preserves_flags`
  --     | `noreturn`
  --     | `nostack`
  --     | `att_syntax`
  --     | `raw`
  | .AsmOption =>
    choice [text "pure", text "nomem", text "readonly", text "preserves_flags", text "noreturn", text "nostack", text "att_syntax", text "raw"]
  -- asm.syntax:
  -- RegOperand -> (ParamName `=`)?
  --     (
  --           DirSpec `(` RegSpec `)` Expression
  --         | DualDirSpec `(` RegSpec `)` DualDirSpecExpression
  --         | `sym` PathExpression
  --         | `const` Expression
  --         | `label` `{` Statements? `}`
  --     )
  | .RegOperand =>
    seq [optional (seq [name .ParamName, text "="]), choice [seq [name .DirSpec, text "(", name .RegSpec, text ")", name .Expression], seq [name .DualDirSpec, text "(", name .RegSpec, text ")", name .DualDirSpecExpression], seq [text "sym", name .PathExpression], seq [text "const", name .Expression], seq [text "label", text "{", optional (name .Statements), text "}"]]]
  -- asm.syntax:
  -- ParamName -> IDENTIFIER_OR_KEYWORD | RAW_IDENTIFIER
  | .ParamName =>
    choice [name .IDENTIFIER_OR_KEYWORD, name .RAW_IDENTIFIER]
  -- asm.syntax:
  -- DualDirSpecExpression ->
  --       Expression
  --     | Expression `=>` Expression
  | .DualDirSpecExpression =>
    choice [name .Expression, seq [name .Expression, text "=>", name .Expression]]
  -- asm.syntax:
  -- RegSpec -> RegisterClass | ExplicitRegister
  | .RegSpec =>
    choice [name .RegisterClass, name .ExplicitRegister]
  -- asm.syntax:
  -- RegisterClass -> IDENTIFIER_OR_KEYWORD
  | .RegisterClass =>
    name .IDENTIFIER_OR_KEYWORD
  -- asm.syntax:
  -- ExplicitRegister -> STRING_LITERAL
  | .ExplicitRegister =>
    name .STRING_LITERAL
  -- asm.syntax:
  -- DirSpec ->
  --       `in`
  --     | `out`
  --     | `lateout`
  | .DirSpec =>
    choice [text "in", text "out", text "lateout"]
  -- asm.syntax:
  -- DualDirSpec ->
  --       `inout`
  --     | `inlateout`
  | .DualDirSpec =>
    choice [text "inout", text "inlateout"]
  -- input.syntax:
  -- CHAR -> [U+0000-U+D7FF U+E000-U+10FFFF] // a Unicode scalar value
  | .CHAR =>
    choice [range '\x00' '\ud7ff', range '\ue000' (Char.ofNat 0x10ffff)]
  -- input.syntax:
  -- ASCII -> [U+0000-U+007F]
  | .ASCII =>
    range '\x00' '\x7f'
  -- input.syntax:
  -- NUL -> U+0000
  | .NUL =>
    range '\x00' '\x00'
  -- input.syntax:
  -- EOF -> !CHAR  // End of file or input
  | .EOF =>
    notNext (name .CHAR)
  -- items.syntax:
  -- Item ->
  --     OuterAttribute* ( VisItem | MacroItem )
  | .Item =>
    seq [any (name .OuterAttribute), choice [name .VisItem, name .MacroItem]]
  -- items.syntax:
  -- VisItem ->
  --     Visibility?
  --     (
  --         Module
  --       | ExternCrate
  --       | UseDeclaration
  --       | Function
  --       | TypeAlias
  --       | Struct
  --       | Enumeration
  --       | Union
  --       | ConstantItem
  --       | StaticItem
  --       | Trait
  --       | Implementation
  --       | ExternBlock
  --     )
  | .VisItem =>
    seq [optional (name .Visibility), choice [name .Module, name .ExternCrate, name .UseDeclaration, name .Function, name .TypeAlias, name .Struct, name .Enumeration, name .Union, name .ConstantItem, name .StaticItem, name .Trait, name .Implementation, name .ExternBlock]]
  -- items.syntax:
  -- MacroItem ->
  --       MacroInvocationSemi
  --     | MacroRulesDefinition
  | .MacroItem =>
    choice [name .MacroInvocationSemi, name .MacroRulesDefinition]
  -- items.associated.syntax:
  -- AssociatedItem ->
  --     OuterAttribute* (
  --         MacroInvocationSemi
  --       | ( Visibility? ( TypeAlias | ConstantItem | Function ) )
  --     )
  | .AssociatedItem =>
    seq [any (name .OuterAttribute), choice [name .MacroInvocationSemi, seq [optional (name .Visibility), choice [name .TypeAlias, name .ConstantItem, name .Function]]]]
  -- items.const.syntax:
  -- ConstantItem ->
  --     `const` ( IDENTIFIER | `_` ) `:` Type ( `=` Expression )? `;`
  | .ConstantItem =>
    seq [text "const", choice [name .IDENTIFIER, text "_"], text ":", name .«Type», optional (seq [text "=", name .Expression]), text ";"]
  -- items.enum.syntax:
  -- Enumeration ->
  --     `enum` IDENTIFIER GenericParams? WhereClause? `{` EnumVariants? `}`
  | .Enumeration =>
    seq [text "enum", name .IDENTIFIER, optional (name .GenericParams), optional (name .WhereClause), text "{", optional (name .EnumVariants), text "}"]
  -- items.enum.syntax:
  -- EnumVariants -> EnumVariant ( `,` EnumVariant )* `,`?
  | .EnumVariants =>
    seq [name .EnumVariant, any (seq [text ",", name .EnumVariant]), optional (text ",")]
  -- items.enum.syntax:
  -- EnumVariant ->
  --     OuterAttribute* Visibility?
  --     IDENTIFIER ( EnumVariantTuple | EnumVariantStruct )? EnumVariantDiscriminant?
  | .EnumVariant =>
    seq [any (name .OuterAttribute), optional (name .Visibility), name .IDENTIFIER, optional (choice [name .EnumVariantTuple, name .EnumVariantStruct]), optional (name .EnumVariantDiscriminant)]
  -- items.enum.syntax:
  -- EnumVariantTuple -> `(` TupleFields? `)`
  | .EnumVariantTuple =>
    seq [text "(", optional (name .TupleFields), text ")"]
  -- items.enum.syntax:
  -- EnumVariantStruct -> `{` StructFields? `}`
  | .EnumVariantStruct =>
    seq [text "{", optional (name .StructFields), text "}"]
  -- items.enum.syntax:
  -- EnumVariantDiscriminant -> `=` Expression
  | .EnumVariantDiscriminant =>
    seq [text "=", name .Expression]
  -- items.extern-crate.syntax:
  -- ExternCrate -> `extern` `crate` CrateRef AsClause? `;`
  | .ExternCrate =>
    seq [text "extern", text "crate", name .CrateRef, optional (name .AsClause), text ";"]
  -- items.extern-crate.syntax:
  -- CrateRef -> IDENTIFIER | `self`
  | .CrateRef =>
    choice [name .IDENTIFIER, text "self"]
  -- items.extern-crate.syntax:
  -- AsClause -> `as` ( IDENTIFIER | `_` )
  | .AsClause =>
    seq [text "as", choice [name .IDENTIFIER, text "_"]]
  -- items.extern.syntax:
  -- ExternBlock ->
  --     `unsafe`?[^unsafe-2024] `extern` Abi? `{`
  --         InnerAttribute*
  --         ExternalItem*
  --     `}`
  | .ExternBlock =>
    seq [optional (text "unsafe"), text "extern", optional (name .Abi), text "{", any (name .InnerAttribute), any (name .ExternalItem), text "}"]
  -- items.extern.syntax:
  -- ExternalItem ->
  --     OuterAttribute* (
  --         MacroInvocationSemi
  --       | Visibility? StaticItem
  --       | Visibility? Function
  --     )
  | .ExternalItem =>
    seq [any (name .OuterAttribute), choice [name .MacroInvocationSemi, seq [optional (name .Visibility), name .StaticItem], seq [optional (name .Visibility), name .Function]]]
  -- items.fn.syntax:
  -- Function ->
  --     FunctionQualifiers `fn` IDENTIFIER GenericParams?
  --         `(` FunctionParameters? `)`
  --         FunctionReturnType? WhereClause?
  --         ( BlockExpression | `;` )
  | .Function =>
    seq [name .FunctionQualifiers, text "fn", name .IDENTIFIER, optional (name .GenericParams), text "(", optional (name .FunctionParameters), text ")", optional (name .FunctionReturnType), optional (name .WhereClause), choice [name .BlockExpression, text ";"]]
  -- items.fn.syntax:
  -- FunctionQualifiers -> `const`? `async`?[^async-edition] ItemSafety?[^extern-qualifiers] (`extern` Abi?)?
  | .FunctionQualifiers =>
    seq [optional (text "const"), optional (text "async"), optional (name .ItemSafety), optional (seq [text "extern", optional (name .Abi)])]
  -- items.fn.syntax:
  -- ItemSafety -> `safe`[^extern-safe] | `unsafe`
  | .ItemSafety =>
    choice [text "safe", text "unsafe"]
  -- items.fn.syntax:
  -- Abi -> STRING_LITERAL | RAW_STRING_LITERAL
  | .Abi =>
    choice [name .STRING_LITERAL, name .RAW_STRING_LITERAL]
  -- items.fn.syntax:
  -- FunctionParameters ->
  --       SelfParam `,`?
  --     | (SelfParam `,`)? FunctionParam (`,` FunctionParam)* `,`?
  | .FunctionParameters =>
    choice [seq [name .SelfParam, optional (text ",")], seq [optional (seq [name .SelfParam, text ","]), name .FunctionParam, any (seq [text ",", name .FunctionParam]), optional (text ",")]]
  -- items.fn.syntax:
  -- SelfParam -> OuterAttribute* ( ShorthandSelf | TypedSelf )
  | .SelfParam =>
    seq [any (name .OuterAttribute), choice [name .ShorthandSelf, name .TypedSelf]]
  -- items.fn.syntax:
  -- ShorthandSelf -> (`&` | `&` Lifetime)? `mut`? `self`
  | .ShorthandSelf =>
    seq [optional (choice [text "&", seq [text "&", name .Lifetime]]), optional (text "mut"), text "self"]
  -- items.fn.syntax:
  -- TypedSelf -> `mut`? `self` `:` Type
  | .TypedSelf =>
    seq [optional (text "mut"), text "self", text ":", name .«Type»]
  -- items.fn.syntax:
  -- FunctionParam -> OuterAttribute* ( FunctionParamPattern | `...` | Type[^fn-param-2015] )
  | .FunctionParam =>
    seq [any (name .OuterAttribute), choice [name .FunctionParamPattern, text "...", name .«Type»]]
  -- items.fn.syntax:
  -- FunctionParamPattern -> PatternNoTopAlt `:` ( Type | `...` )
  | .FunctionParamPattern =>
    seq [name .PatternNoTopAlt, text ":", choice [name .«Type», text "..."]]
  -- items.fn.syntax:
  -- FunctionReturnType -> `->` Type
  | .FunctionReturnType =>
    seq [text "->", name .«Type»]
  -- items.generics.syntax:
  -- GenericParams -> `<` ( GenericParam (`,` GenericParam)* `,`? )? `>`
  | .GenericParams =>
    seq [text "<", optional (seq [name .GenericParam, any (seq [text ",", name .GenericParam]), optional (text ",")]), text ">"]
  -- items.generics.syntax:
  -- GenericParam -> OuterAttribute* ( LifetimeParam | TypeParam | ConstParam )
  | .GenericParam =>
    seq [any (name .OuterAttribute), choice [name .LifetimeParam, name .TypeParam, name .ConstParam]]
  -- items.generics.syntax:
  -- LifetimeParam -> Lifetime ( `:` LifetimeBounds? )?
  | .LifetimeParam =>
    seq [name .Lifetime, optional (seq [text ":", optional (name .LifetimeBounds)])]
  -- items.generics.syntax:
  -- TypeParam -> IDENTIFIER ( `:` Bounds? )? ( `=` Type )?
  | .TypeParam =>
    seq [name .IDENTIFIER, optional (seq [text ":", optional (name .Bounds)]), optional (seq [text "=", name .«Type»])]
  -- items.generics.syntax:
  -- ConstParam ->
  --     `const` IDENTIFIER `:` Type
  --     ( `=` ( BlockExpression | IDENTIFIER | `-`?LiteralExpression ) )?
  | .ConstParam =>
    seq [text "const", name .IDENTIFIER, text ":", name .«Type», optional (seq [text "=", choice [name .BlockExpression, name .IDENTIFIER, seq [optional (text "-"), name .LiteralExpression]]])]
  -- items.generics.where.syntax:
  -- WhereClause -> `where` ( WhereClauseItem `,` )* WhereClauseItem?
  | .WhereClause =>
    seq [text "where", any (seq [name .WhereClauseItem, text ","]), optional (name .WhereClauseItem)]
  -- items.generics.where.syntax:
  -- WhereClauseItem ->
  --       LifetimeWhereClauseItem
  --     | TypeBoundWhereClauseItem
  | .WhereClauseItem =>
    choice [name .LifetimeWhereClauseItem, name .TypeBoundWhereClauseItem]
  -- items.generics.where.syntax:
  -- LifetimeWhereClauseItem -> Lifetime `:` LifetimeBounds?
  | .LifetimeWhereClauseItem =>
    seq [name .Lifetime, text ":", optional (name .LifetimeBounds)]
  -- items.generics.where.syntax:
  -- TypeBoundWhereClauseItem -> ForLifetimes? Type `:` Bounds?
  | .TypeBoundWhereClauseItem =>
    seq [optional (name .ForLifetimes), name .«Type», text ":", optional (name .Bounds)]
  -- items.impl.syntax:
  -- Implementation -> InherentImpl | TraitImpl
  | .Implementation =>
    choice [name .InherentImpl, name .TraitImpl]
  -- items.impl.syntax:
  -- InherentImpl ->
  --     `impl` GenericParams? Type WhereClause? `{`
  --         InnerAttribute*
  --         AssociatedItem*
  --     `}`
  | .InherentImpl =>
    seq [text "impl", optional (name .GenericParams), name .«Type», optional (name .WhereClause), text "{", any (name .InnerAttribute), any (name .AssociatedItem), text "}"]
  -- items.impl.syntax:
  -- TraitImpl ->
  --     `unsafe`? `impl` GenericParams? `!`? TypePath `for` Type
  --     WhereClause?
  --     `{`
  --         InnerAttribute*
  --         AssociatedItem*
  --     `}`
  | .TraitImpl =>
    seq [optional (text "unsafe"), text "impl", optional (name .GenericParams), optional (text "!"), name .TypePath, text "for", name .«Type», optional (name .WhereClause), text "{", any (name .InnerAttribute), any (name .AssociatedItem), text "}"]
  -- items.mod.syntax:
  -- Module ->
  --       `unsafe`? `mod` IDENTIFIER `;`
  --     | `unsafe`? `mod` IDENTIFIER `{`
  --         InnerAttribute*
  --         Item*
  --       `}`
  | .Module =>
    choice [seq [optional (text "unsafe"), text "mod", name .IDENTIFIER, text ";"], seq [optional (text "unsafe"), text "mod", name .IDENTIFIER, text "{", any (name .InnerAttribute), any (name .Item), text "}"]]
  -- items.static.syntax:
  -- StaticItem ->
  --     ItemSafety?[^extern-safety] `static` `mut`? IDENTIFIER `:` Type ( `=` Expression )? `;`
  | .StaticItem =>
    seq [optional (name .ItemSafety), text "static", optional (text "mut"), name .IDENTIFIER, text ":", name .«Type», optional (seq [text "=", name .Expression]), text ";"]
  -- items.struct.syntax:
  -- Struct ->
  --       StructStruct
  --     | TupleStruct
  | .Struct =>
    choice [name .StructStruct, name .TupleStruct]
  -- items.struct.syntax:
  -- StructStruct ->
  --     `struct` IDENTIFIER GenericParams? WhereClause? ( `{` StructFields? `}` | `;` )
  | .StructStruct =>
    seq [text "struct", name .IDENTIFIER, optional (name .GenericParams), optional (name .WhereClause), choice [seq [text "{", optional (name .StructFields), text "}"], text ";"]]
  -- items.struct.syntax:
  -- TupleStruct ->
  --     `struct` IDENTIFIER GenericParams? `(` TupleFields? `)` WhereClause? `;`
  | .TupleStruct =>
    seq [text "struct", name .IDENTIFIER, optional (name .GenericParams), text "(", optional (name .TupleFields), text ")", optional (name .WhereClause), text ";"]
  -- items.struct.syntax:
  -- StructFields -> StructField (`,` StructField)* `,`?
  | .StructFields =>
    seq [name .StructField, any (seq [text ",", name .StructField]), optional (text ",")]
  -- items.struct.syntax:
  -- StructField -> OuterAttribute* Visibility? IDENTIFIER `:` Type
  | .StructField =>
    seq [any (name .OuterAttribute), optional (name .Visibility), name .IDENTIFIER, text ":", name .«Type»]
  -- items.struct.syntax:
  -- TupleFields -> TupleField (`,` TupleField)* `,`?
  | .TupleFields =>
    seq [name .TupleField, any (seq [text ",", name .TupleField]), optional (text ",")]
  -- items.struct.syntax:
  -- TupleField -> OuterAttribute* Visibility? Type
  | .TupleField =>
    seq [any (name .OuterAttribute), optional (name .Visibility), name .«Type»]
  -- items.traits.syntax:
  -- Trait ->
  --     `unsafe`? `trait` IDENTIFIER GenericParams? ( `:` Bounds? )? WhereClause?
  --     `{`
  --         InnerAttribute*
  --         AssociatedItem*
  --     `}`
  | .Trait =>
    seq [optional (text "unsafe"), text "trait", name .IDENTIFIER, optional (name .GenericParams), optional (seq [text ":", optional (name .Bounds)]), optional (name .WhereClause), text "{", any (name .InnerAttribute), any (name .AssociatedItem), text "}"]
  -- items.type.syntax:
  -- TypeAlias ->
  --     `type` IDENTIFIER GenericParams? ( `:` Bounds? )?
  --         WhereClause?
  --         ( `=` Type WhereClause?)? `;`
  | .TypeAlias =>
    seq [text "type", name .IDENTIFIER, optional (name .GenericParams), optional (seq [text ":", optional (name .Bounds)]), optional (name .WhereClause), optional (seq [text "=", name .«Type», optional (name .WhereClause)]), text ";"]
  -- items.union.syntax:
  -- Union ->
  --     `union` IDENTIFIER GenericParams? WhereClause? `{` StructFields? `}`
  | .Union =>
    seq [text "union", name .IDENTIFIER, optional (name .GenericParams), optional (name .WhereClause), text "{", optional (name .StructFields), text "}"]
  -- items.use.syntax:
  -- UseDeclaration -> `use` UseTree `;`
  | .UseDeclaration =>
    seq [text "use", name .UseTree, text ";"]
  -- items.use.syntax:
  -- UseTree ->
  --       (SimplePath? `::`)? `*`
  --     | (SimplePath? `::`)? `{` (UseTree ( `,`  UseTree )* `,`?)? `}`
  --     | SimplePath ( `as` ( IDENTIFIER | `_` ) )?
  | .UseTree =>
    choice [seq [optional (seq [optional (name .SimplePath), text "::"]), text "*"], seq [optional (seq [optional (name .SimplePath), text "::"]), text "{", optional (seq [name .UseTree, any (seq [text ",", name .UseTree]), optional (text ",")]), text "}"], seq [name .SimplePath, optional (seq [text "as", choice [name .IDENTIFIER, text "_"]])]]
  -- lex.keywords.strict.syntax:
  -- @root STRICT_KEYWORDS ->
  --       `_`
  --     | `as`
  --     | `async`
  --     | `await`
  --     | `break`
  --     | `const`
  --     | `continue`
  --     | `crate`
  --     | `dyn`
  --     | `else`
  --     | `enum`
  --     | `extern`
  --     | `false`
  --     | `fn`
  --     | `for`
  --     | `if`
  --     | `impl`
  --     | `in`
  --     | `let`
  --     | `loop`
  --     | `match`
  --     | `mod`
  --     | `move`
  --     | `mut`
  --     | `pub`
  --     | `ref`
  --     | `return`
  --     | `self`
  --     | `Self`
  --     | `static`
  --     | `struct`
  --     | `super`
  --     | `trait`
  --     | `true`
  --     | `type`
  --     | `unsafe`
  --     | `use`
  --     | `where`
  --     | `while`
  | .STRICT_KEYWORDS =>
    choice [text "_", text "as", text "async", text "await", text "break", text "const", text "continue", text "crate", text "dyn", text "else", text "enum", text "extern", text "false", text "fn", text "for", text "if", text "impl", text "in", text "let", text "loop", text "match", text "mod", text "move", text "mut", text "pub", text "ref", text "return", text "self", text "Self", text "static", text "struct", text "super", text "trait", text "true", text "type", text "unsafe", text "use", text "where", text "while"]
  -- lex.keywords.reserved.syntax:
  -- @root RESERVED_KEYWORDS ->
  --       `abstract`
  --     | `become`
  --     | `box`
  --     | `do`
  --     | `final`
  --     | `gen`
  --     | `macro`
  --     | `override`
  --     | `priv`
  --     | `try`
  --     | `typeof`
  --     | `unsized`
  --     | `virtual`
  --     | `yield`
  | .RESERVED_KEYWORDS =>
    choice [text "abstract", text "become", text "box", text "do", text "final", text "gen", text "macro", text "override", text "priv", text "try", text "typeof", text "unsized", text "virtual", text "yield"]
  -- lex.keywords.weak.syntax:
  -- @root WEAK_KEYWORDS ->
  --       `'static`
  --     | `macro_rules`
  --     | `raw`
  --     | `safe`
  --     | `union`
  | .WEAK_KEYWORDS =>
    choice [text "'static", text "macro_rules", text "raw", text "safe", text "union"]
  -- macro.decl.syntax:
  -- MacroRulesDefinition ->
  --     `macro_rules` `!` IDENTIFIER MacroRulesDef
  | .MacroRulesDefinition =>
    seq [text "macro_rules", text "!", name .IDENTIFIER, name .MacroRulesDef]
  -- macro.decl.syntax:
  -- MacroRulesDef ->
  --       `(` MacroRules `)` `;`
  --     | `[` MacroRules `]` `;`
  --     | `{` MacroRules `}`
  | .MacroRulesDef =>
    choice [seq [text "(", name .MacroRules, text ")", text ";"], seq [text "[", name .MacroRules, text "]", text ";"], seq [text "{", name .MacroRules, text "}"]]
  -- macro.decl.syntax:
  -- MacroRules ->
  --     MacroRule ( `;` MacroRule )* `;`?
  | .MacroRules =>
    seq [name .MacroRule, any (seq [text ";", name .MacroRule]), optional (text ";")]
  -- macro.decl.syntax:
  -- MacroRule ->
  --     MacroMatcher `=>` MacroTranscriber
  | .MacroRule =>
    seq [name .MacroMatcher, text "=>", name .MacroTranscriber]
  -- macro.decl.syntax:
  -- MacroMatcher ->
  --       `(` MacroMatch* `)`
  --     | `[` MacroMatch* `]`
  --     | `{` MacroMatch* `}`
  | .MacroMatcher =>
    choice [seq [text "(", any (name .MacroMatch), text ")"], seq [text "[", any (name .MacroMatch), text "]"], seq [text "{", any (name .MacroMatch), text "}"]]
  -- macro.decl.syntax:
  -- MacroMatch ->
  --       Token _except `$` and [delimiters][lex.token.delim]_
  --     | MacroMatcher
  --     | `$` ( IDENTIFIER_OR_KEYWORD _except `crate`_ | RAW_IDENTIFIER ) `:` MacroFragSpec
  --     | `$` `(` MacroMatch+ `)` MacroRepSep? MacroRepOp
  | .MacroMatch =>
    choice [such (name .Token) .except [text "{", text "}", text "[", text "]", text "(", text ")", text "$"], name .MacroMatcher, seq [text "$", choice [such (name .IDENTIFIER_OR_KEYWORD) .except [text "crate"], name .RAW_IDENTIFIER], text ":", name .MacroFragSpec], seq [text "$", text "(", some (name .MacroMatch), text ")", optional (name .MacroRepSep), name .MacroRepOp]]
  -- macro.decl.syntax:
  -- MacroFragSpec ->
  --       `block` | `expr` | `expr_2021` | `ident` | `item` | `lifetime` | `literal`
  --     | `meta` | `pat` | `pat_param` | `path` | `stmt` | `tt` | `ty` | `vis`
  | .MacroFragSpec =>
    choice [text "block", text "expr", text "expr_2021", text "ident", text "item", text "lifetime", text "literal", text "meta", text "pat", text "pat_param", text "path", text "stmt", text "tt", text "ty", text "vis"]
  -- macro.decl.syntax:
  -- MacroRepSep -> Token _except [delimiters][lex.token.delim] and [MacroRepOp]_
  | .MacroRepSep =>
    such (name .Token) .except [text "{", text "}", text "[", text "]", text "(", text ")", name .MacroRepOp]
  -- macro.decl.syntax:
  -- MacroRepOp -> `*` | `+` | `?`
  | .MacroRepOp =>
    choice [text "*", text "+", text "?"]
  -- macro.decl.syntax:
  -- MacroTranscriber -> DelimTokenTree
  | .MacroTranscriber =>
    name .DelimTokenTree
  -- macro.invocation.syntax:
  -- MacroInvocation ->
  --     SimplePath `!` DelimTokenTree
  | .MacroInvocation =>
    seq [name .SimplePath, text "!", name .DelimTokenTree]
  -- macro.invocation.syntax:
  -- DelimTokenTree ->
  --       `(` TokenTree* `)`
  --     | `[` TokenTree* `]`
  --     | `{` TokenTree* `}`
  | .DelimTokenTree =>
    choice [seq [text "(", any (name .TokenTree), text ")"], seq [text "[", any (name .TokenTree), text "]"], seq [text "{", any (name .TokenTree), text "}"]]
  -- macro.invocation.syntax:
  -- TokenTree ->
  --     Token _except [delimiters][lex.token.delim]_ | DelimTokenTree
  | .TokenTree =>
    choice [such (name .Token) .except [text "{", text "}", text "[", text "]", text "(", text ")"], name .DelimTokenTree]
  -- macro.invocation.syntax:
  -- MacroInvocationSemi ->
  --       SimplePath `!` `(` TokenTree* `)` `;`
  --     | SimplePath `!` `[` TokenTree* `]` `;`
  --     | SimplePath `!` `{` TokenTree* `}`
  | .MacroInvocationSemi =>
    choice [seq [name .SimplePath, text "!", text "(", any (name .TokenTree), text ")", text ";"], seq [name .SimplePath, text "!", text "[", any (name .TokenTree), text "]", text ";"], seq [name .SimplePath, text "!", text "{", any (name .TokenTree), text "}"]]
  -- paths.simple.syntax:
  -- SimplePath ->
  --     `::`? SimplePathSegment (`::` SimplePathSegment)*
  | .SimplePath =>
    seq [optional (text "::"), name .SimplePathSegment, any (seq [text "::", name .SimplePathSegment])]
  -- paths.simple.syntax:
  -- SimplePathSegment ->
  --     IDENTIFIER | `super` | `self` | `crate` | `$crate`
  | .SimplePathSegment =>
    choice [name .IDENTIFIER, text "super", text "self", text "crate", text "$crate"]
  -- paths.expr.syntax:
  -- PathInExpression ->
  --     `::`? PathExprSegment (`::` PathExprSegment)*
  | .PathInExpression =>
    seq [optional (text "::"), name .PathExprSegment, any (seq [text "::", name .PathExprSegment])]
  -- paths.expr.syntax:
  -- PathExprSegment ->
  --     PathIdentSegment (`::` GenericArgs)?
  | .PathExprSegment =>
    seq [name .PathIdentSegment, optional (seq [text "::", name .GenericArgs])]
  -- paths.expr.syntax:
  -- PathIdentSegment ->
  --     IDENTIFIER | `super` | `self` | `Self` | `crate` | `$crate`
  | .PathIdentSegment =>
    choice [name .IDENTIFIER, text "super", text "self", text "Self", text "crate", text "$crate"]
  -- paths.expr.syntax:
  -- GenericArgs ->
  --       `<` GenericArgList? `>`
  --     | `(` TypeList? `)` (`->` TypeNoBounds)?
  | .GenericArgs =>
    choice [seq [text "<", optional (name .GenericArgList), text ">"], seq [text "(", optional (name .TypeList), text ")", optional (seq [text "->", name .TypeNoBounds])]]
  -- paths.expr.syntax:
  -- GenericArgList ->
  --     ( GenericArg `,` )* GenericArg `,`?
  | .GenericArgList =>
    seq [any (seq [name .GenericArg, text ","]), name .GenericArg, optional (text ",")]
  -- paths.expr.syntax:
  -- TypeList ->
  --     ( Type `,` )* Type `,`?
  | .TypeList =>
    seq [any (seq [name .«Type», text ","]), name .«Type», optional (text ",")]
  -- paths.expr.syntax:
  -- GenericArg ->
  --     Lifetime | Type | GenericArgsConst | GenericArgsBinding | GenericArgsBounds
  | .GenericArg =>
    choice [name .Lifetime, name .«Type», name .GenericArgsConst, name .GenericArgsBinding, name .GenericArgsBounds]
  -- paths.expr.syntax:
  -- GenericArgsConst ->
  --       BlockExpression
  --     | LiteralExpression
  --     | `-` LiteralExpression
  --     | SimplePathSegment
  | .GenericArgsConst =>
    choice [name .BlockExpression, name .LiteralExpression, seq [text "-", name .LiteralExpression], name .SimplePathSegment]
  -- paths.expr.syntax:
  -- GenericArgsBinding ->
  --     TypePathSegment `=` Type
  | .GenericArgsBinding =>
    seq [name .TypePathSegment, text "=", name .«Type»]
  -- paths.expr.syntax:
  -- GenericArgsBounds ->
  --     TypePathSegment `:` Bounds?
  | .GenericArgsBounds =>
    seq [name .TypePathSegment, text ":", optional (name .Bounds)]
  -- paths.qualified.syntax:
  -- QualifiedPathInExpression -> QualifiedPathType (`::` PathExprSegment)+
  | .QualifiedPathInExpression =>
    seq [name .QualifiedPathType, some (seq [text "::", name .PathExprSegment])]
  -- paths.qualified.syntax:
  -- QualifiedPathType -> `<` Type (`as` TypePath)? `>`
  | .QualifiedPathType =>
    seq [text "<", name .«Type», optional (seq [text "as", name .TypePath]), text ">"]
  -- paths.qualified.syntax:
  -- QualifiedPathInType -> QualifiedPathType (`::` TypePathSegment)+
  | .QualifiedPathInType =>
    seq [name .QualifiedPathType, some (seq [text "::", name .TypePathSegment])]
  -- paths.type.syntax:
  -- TypePath -> `::`? TypePathSegment (`::` TypePathSegment)*
  | .TypePath =>
    seq [optional (text "::"), name .TypePathSegment, any (seq [text "::", name .TypePathSegment])]
  -- paths.type.syntax:
  -- TypePathSegment -> PathIdentSegment (`::`? GenericArgs)?
  | .TypePathSegment =>
    seq [name .PathIdentSegment, optional (seq [optional (text "::"), name .GenericArgs])]
  -- patterns.syntax:
  -- Pattern -> `|`? PatternNoTopAlt  ( `|` PatternNoTopAlt )*
  | .Pattern =>
    seq [optional (text "|"), name .PatternNoTopAlt, any (seq [text "|", name .PatternNoTopAlt])]
  -- patterns.syntax:
  -- PatternNoTopAlt ->
  --       PatternWithoutModernRange
  --     | ModernRangePattern
  | .PatternNoTopAlt =>
    choice [name .PatternWithoutModernRange, name .ModernRangePattern]
  -- patterns.syntax:
  -- PatternWithoutModernRange ->
  --       LiteralPattern
  --     | IdentifierPattern
  --     | WildcardPattern
  --     | RestPattern
  --     | ReferencePattern
  --     | StructPattern
  --     | TupleStructPattern
  --     | TuplePattern
  --     | GroupedPattern
  --     | SlicePattern
  --     | PathPattern
  --     | MacroInvocation
  --     | ObsoleteRangePattern[^obsolete-range-edition]
  | .PatternWithoutModernRange =>
    choice [name .LiteralPattern, name .IdentifierPattern, name .WildcardPattern, name .RestPattern, name .ReferencePattern, name .StructPattern, name .TupleStructPattern, name .TuplePattern, name .GroupedPattern, name .SlicePattern, name .PathPattern, name .MacroInvocation, name .ObsoleteRangePattern]
  -- patterns.literal.syntax:
  -- LiteralPattern -> `-`? LiteralExpression
  | .LiteralPattern =>
    seq [optional (text "-"), name .LiteralExpression]
  -- patterns.ident.syntax:
  -- IdentifierPattern -> `ref`? `mut`? IDENTIFIER ( `@` PatternNoTopAlt )?
  | .IdentifierPattern =>
    seq [optional (text "ref"), optional (text "mut"), name .IDENTIFIER, optional (seq [text "@", name .PatternNoTopAlt])]
  -- patterns.wildcard.syntax:
  -- WildcardPattern -> `_`
  | .WildcardPattern =>
    text "_"
  -- patterns.rest.syntax:
  -- RestPattern -> `..`
  | .RestPattern =>
    text ".."
  -- patterns.range.syntax:
  -- ModernRangePattern ->
  --       RangeExclusivePattern
  --     | RangeInclusivePattern
  --     | RangeFromPattern
  --     | RangeToExclusivePattern
  --     | RangeToInclusivePattern
  | .ModernRangePattern =>
    choice [name .RangeExclusivePattern, name .RangeInclusivePattern, name .RangeFromPattern, name .RangeToExclusivePattern, name .RangeToInclusivePattern]
  -- patterns.range.syntax:
  -- RangeExclusivePattern ->
  --       RangePatternBound `..` RangePatternBound
  | .RangeExclusivePattern =>
    seq [name .RangePatternBound, text "..", name .RangePatternBound]
  -- patterns.range.syntax:
  -- RangeInclusivePattern ->
  --       RangePatternBound `..=` RangePatternBound
  | .RangeInclusivePattern =>
    seq [name .RangePatternBound, text "..=", name .RangePatternBound]
  -- patterns.range.syntax:
  -- RangeFromPattern ->
  --       RangePatternBound `..`
  | .RangeFromPattern =>
    seq [name .RangePatternBound, text ".."]
  -- patterns.range.syntax:
  -- RangeToExclusivePattern ->
  --       `..` RangePatternBound
  | .RangeToExclusivePattern =>
    seq [text "..", name .RangePatternBound]
  -- patterns.range.syntax:
  -- RangeToInclusivePattern ->
  --       `..=` RangePatternBound
  | .RangeToInclusivePattern =>
    seq [text "..=", name .RangePatternBound]
  -- patterns.range.syntax:
  -- ObsoleteRangePattern ->
  --     RangePatternBound `...` RangePatternBound
  | .ObsoleteRangePattern =>
    seq [name .RangePatternBound, text "...", name .RangePatternBound]
  -- patterns.range.syntax:
  -- RangePatternBound ->
  --       LiteralPattern
  --     | PathExpression
  | .RangePatternBound =>
    choice [name .LiteralPattern, name .PathExpression]
  -- patterns.ref.syntax:
  -- ReferencePattern -> (`&`|`&&`) `mut`? PatternWithoutModernRange
  | .ReferencePattern =>
    seq [choice [text "&", text "&&"], optional (text "mut"), name .PatternWithoutModernRange]
  -- patterns.struct.syntax:
  -- StructPattern ->
  --     PathInExpression `{`
  --         StructPatternElements?
  --     `}`
  | .StructPattern =>
    seq [name .PathInExpression, text "{", optional (name .StructPatternElements), text "}"]
  -- patterns.struct.syntax:
  -- StructPatternElements ->
  --       StructPatternFields (`,` | `,` StructPatternEtCetera)?
  --     | StructPatternEtCetera
  | .StructPatternElements =>
    choice [seq [name .StructPatternFields, optional (choice [text ",", seq [text ",", name .StructPatternEtCetera]])], name .StructPatternEtCetera]
  -- patterns.struct.syntax:
  -- StructPatternFields ->
  --     StructPatternField (`,` StructPatternField)*
  | .StructPatternFields =>
    seq [name .StructPatternField, any (seq [text ",", name .StructPatternField])]
  -- patterns.struct.syntax:
  -- StructPatternField ->
  --     OuterAttribute*
  --     (
  --         TUPLE_INDEX `:` Pattern
  --       | IDENTIFIER `:` Pattern
  --       | `ref`? `mut`? IDENTIFIER
  --     )
  | .StructPatternField =>
    seq [any (name .OuterAttribute), choice [seq [name .TUPLE_INDEX, text ":", name .Pattern], seq [name .IDENTIFIER, text ":", name .Pattern], seq [optional (text "ref"), optional (text "mut"), name .IDENTIFIER]]]
  -- patterns.struct.syntax:
  -- StructPatternEtCetera -> `..`
  | .StructPatternEtCetera =>
    text ".."
  -- patterns.tuple-struct.syntax:
  -- TupleStructPattern -> PathInExpression `(` TupleStructItems? `)`
  | .TupleStructPattern =>
    seq [name .PathInExpression, text "(", optional (name .TupleStructItems), text ")"]
  -- patterns.tuple-struct.syntax:
  -- TupleStructItems -> Pattern ( `,` Pattern )* `,`?
  | .TupleStructItems =>
    seq [name .Pattern, any (seq [text ",", name .Pattern]), optional (text ",")]
  -- patterns.tuple.syntax:
  -- TuplePattern -> `(` TuplePatternItems? `)`
  | .TuplePattern =>
    seq [text "(", optional (name .TuplePatternItems), text ")"]
  -- patterns.tuple.syntax:
  -- TuplePatternItems ->
  --       Pattern `,`
  --     | RestPattern
  --     | Pattern (`,` Pattern)+ `,`?
  | .TuplePatternItems =>
    choice [seq [name .Pattern, text ","], name .RestPattern, seq [name .Pattern, some (seq [text ",", name .Pattern]), optional (text ",")]]
  -- patterns.paren.syntax:
  -- GroupedPattern -> `(` Pattern `)`
  | .GroupedPattern =>
    seq [text "(", name .Pattern, text ")"]
  -- patterns.slice.syntax:
  -- SlicePattern -> `[` SlicePatternItems? `]`
  | .SlicePattern =>
    seq [text "[", optional (name .SlicePatternItems), text "]"]
  -- patterns.slice.syntax:
  -- SlicePatternItems -> Pattern (`,` Pattern)* `,`?
  | .SlicePatternItems =>
    seq [name .Pattern, any (seq [text ",", name .Pattern]), optional (text ",")]
  -- patterns.path.syntax:
  -- PathPattern -> PathExpression
  | .PathPattern =>
    name .PathExpression
  -- macro.proc.derive.syntax:
  -- @root ProcMacroDeriveAttribute ->
  --     `proc_macro_derive` `(` DeriveMacroName ( `,` DeriveMacroAttributes )? `,`? `)`
  | .ProcMacroDeriveAttribute =>
    seq [text "proc_macro_derive", text "(", name .DeriveMacroName, optional (seq [text ",", name .DeriveMacroAttributes]), optional (text ","), text ")"]
  -- macro.proc.derive.syntax:
  -- DeriveMacroName -> IDENTIFIER
  | .DeriveMacroName =>
    name .IDENTIFIER
  -- macro.proc.derive.syntax:
  -- DeriveMacroAttributes ->
  --     `attributes` `(` ( IDENTIFIER (`,` IDENTIFIER)* `,`?)? `)`
  | .DeriveMacroAttributes =>
    seq [text "attributes", text "(", optional (seq [name .IDENTIFIER, any (seq [text ",", name .IDENTIFIER]), optional (text ",")]), text ")"]
  -- shebang.syntax:
  -- @root SHEBANG ->
  --     `#!` !((WHITESPACE | LINE_COMMENT | SHEBANG_BLOCK_COMMENT)* `[`)
  --     ~LF* (LF | EOF)
  | .SHEBANG =>
    seq [text "#!", notNext (seq [any (choice [name .WHITESPACE, name .LINE_COMMENT, name .SHEBANG_BLOCK_COMMENT]), text "["]), any (except (name .LF)), choice [name .LF, name .EOF]]
  -- shebang.syntax:
  -- SHEBANG_BLOCK_COMMENT ->
  --     `/*` !(`!` | `*` ![`*` `/`])
  --       ( SHEBANG_NESTED_BLOCK_COMMENT | (!(`*/` | `/*`) CHAR) )*
  --     `*/`
  | .SHEBANG_BLOCK_COMMENT =>
    seq [text "/*", notNext (choice [text "!", seq [text "*", notNext (choice [range '*' '*', range '/' '/'])]]), any (choice [name .SHEBANG_NESTED_BLOCK_COMMENT, seq [notNext (choice [text "*/", text "/*"]), name .CHAR]]), text "*/"]
  -- shebang.syntax:
  -- SHEBANG_NESTED_BLOCK_COMMENT ->
  --     `/*`
  --       ( SHEBANG_NESTED_BLOCK_COMMENT | (!(`*/` | `/*`) CHAR) )*
  --     `*/`
  | .SHEBANG_NESTED_BLOCK_COMMENT =>
    seq [text "/*", any (choice [name .SHEBANG_NESTED_BLOCK_COMMENT, seq [notNext (choice [text "*/", text "/*"]), name .CHAR]]), text "*/"]
  -- statement.syntax:
  -- Statement ->
  --       `;`
  --     | Item
  --     | LetStatement
  --     | ExpressionStatement
  --     | OuterAttribute* MacroInvocationSemi
  | .Statement =>
    choice [text ";", name .Item, name .LetStatement, name .ExpressionStatement, seq [any (name .OuterAttribute), name .MacroInvocationSemi]]
  -- statement.let.syntax:
  -- LetStatement ->
  --     OuterAttribute* `let` PatternNoTopAlt ( `:` Type )?
  --     (
  --           `=` Expression
  --         | `=` Expression _except [LazyBooleanExpression] or end with a `}`_
  --               `else` BlockExpressionNoInnerAttributes
  --     )? `;`
  | .LetStatement =>
    seq [any (name .OuterAttribute), text "let", name .PatternNoTopAlt, optional (seq [text ":", name .«Type»]), optional (choice [seq [text "=", name .Expression], seq [text "=", such (name .Expression) .exceptOrEndsInBrace [name .LazyBooleanExpression], text "else", name .BlockExpressionNoInnerAttributes]]), text ";"]
  -- statement.expr.syntax:
  -- ExpressionStatement ->
  --       ExpressionWithoutBlock `;`
  --     | ExpressionWithBlock `;`?
  | .ExpressionStatement =>
    choice [seq [name .ExpressionWithoutBlock, text ";"], seq [name .ExpressionWithBlock, optional (text ";")]]
  -- lex.token.syntax:
  -- Token ->
  --       RESERVED_TOKEN
  --     | RAW_IDENTIFIER
  --     | CHAR_LITERAL
  --     | STRING_LITERAL
  --     | RAW_STRING_LITERAL
  --     | BYTE_LITERAL
  --     | BYTE_STRING_LITERAL
  --     | RAW_BYTE_STRING_LITERAL
  --     | C_STRING_LITERAL
  --     | RAW_C_STRING_LITERAL
  --     | FLOAT_LITERAL
  --     | INTEGER_LITERAL
  --     | LIFETIME_TOKEN
  --     | PUNCTUATION
  --     | IDENTIFIER_OR_KEYWORD
  | .Token =>
    choice [name .RESERVED_TOKEN, name .RAW_IDENTIFIER, name .CHAR_LITERAL, name .STRING_LITERAL, name .RAW_STRING_LITERAL, name .BYTE_LITERAL, name .BYTE_STRING_LITERAL, name .RAW_BYTE_STRING_LITERAL, name .C_STRING_LITERAL, name .RAW_C_STRING_LITERAL, name .FLOAT_LITERAL, name .INTEGER_LITERAL, name .LIFETIME_TOKEN, name .PUNCTUATION, name .IDENTIFIER_OR_KEYWORD]
  -- lex.token.literal.suffix.syntax:
  -- SUFFIX ->
  --       `_` ^ XID_Continue+
  --     | XID_Start XID_Continue*
  | .SUFFIX =>
    choice [seq [text "_", cut, some (name .XID_Continue)], seq [name .XID_Start, any (name .XID_Continue)]]
  -- lex.token.literal.char.syntax:
  -- CHAR_LITERAL ->
  --     `'`
  --         ( ~[`'` `\` LF CR TAB] | QUOTE_ESCAPE | ASCII_ESCAPE | UNICODE_ESCAPE )
  --     `'` SUFFIX?
  | .CHAR_LITERAL =>
    seq [text "'", choice [except (choice [range '\'' '\'', range '\\' '\\', name .LF, name .CR, name .TAB]), name .QUOTE_ESCAPE, name .ASCII_ESCAPE, name .UNICODE_ESCAPE], text "'", optional (name .SUFFIX)]
  -- lex.token.literal.char.syntax:
  -- QUOTE_ESCAPE -> `\'` | `\"`
  | .QUOTE_ESCAPE =>
    choice [text "\\'", text "\\\""]
  -- lex.token.literal.char.syntax:
  -- ASCII_ESCAPE ->
  --       `\x` OCT_DIGIT HEX_DIGIT
  --     | `\n` | `\r` | `\t` | `\\` | `\0`
  | .ASCII_ESCAPE =>
    choice [seq [text "\\x", name .OCT_DIGIT, name .HEX_DIGIT], text "\\n", text "\\r", text "\\t", text "\\\\", text "\\0"]
  -- lex.token.literal.char.syntax:
  -- UNICODE_ESCAPE ->
  --     `\u{` ( HEX_DIGIT `_`* ){1..=6} _valid hex char value_ `}`[^valid-hex-char]
  | .UNICODE_ESCAPE =>
    seq [text "\\u{", such (times (seq [name .HEX_DIGIT, any (text "_")]) 1 (some 6)) .scalarValue [], text "}"]
  -- lex.token.literal.str.syntax:
  -- STRING_LITERAL ->
  --     `"` (
  --         ~[`"` `\` CR]
  --       | QUOTE_ESCAPE
  --       | ASCII_ESCAPE
  --       | UNICODE_ESCAPE
  --       | STRING_CONTINUE
  --     )* `"` SUFFIX?
  | .STRING_LITERAL =>
    seq [text "\"", any (choice [except (choice [range '"' '"', range '\\' '\\', name .CR]), name .QUOTE_ESCAPE, name .ASCII_ESCAPE, name .UNICODE_ESCAPE, name .STRING_CONTINUE]), text "\"", optional (name .SUFFIX)]
  -- lex.token.literal.str.syntax:
  -- STRING_CONTINUE -> `\` LF [TAB LF CR SP]*
  | .STRING_CONTINUE =>
    seq [text "\\", name .LF, any (choice [name .TAB, name .LF, name .CR, name .SP])]
  -- lex.token.literal.str-raw.syntax:
  -- RAW_STRING_LITERAL ->
  --       `r` `"` ^ RAW_STRING_CONTENT `"` SUFFIX?
  --     | `r` `#`{n:1..=255} ^ `"` RAW_STRING_CONTENT_HASHED `"` `#`{n} SUFFIX?
  | .RAW_STRING_LITERAL =>
    choice [seq [text "r", text "\"", cut, name .RAW_STRING_CONTENT, text "\"", optional (name .SUFFIX)], seq [text "r", counted "n" (text "#") 1 (some 255), cut, text "\"", name .RAW_STRING_CONTENT_HASHED, text "\"", again "n" (text "#"), optional (name .SUFFIX)]]
  -- lex.token.literal.str-raw.syntax:
  -- RAW_STRING_CONTENT -> (!`"` ~CR )*
  | .RAW_STRING_CONTENT =>
    any (seq [notNext (text "\""), except (name .CR)])
  -- lex.token.literal.str-raw.syntax:
  -- RAW_STRING_CONTENT_HASHED -> (!(`"` `#`{n}) ~CR )*
  | .RAW_STRING_CONTENT_HASHED =>
    any (seq [notNext (seq [text "\"", again "n" (text "#")]), except (name .CR)])
  -- lex.token.byte.syntax:
  -- BYTE_LITERAL ->
  --     `b'` ^ ( ASCII_FOR_CHAR | BYTE_ESCAPE )  `'` SUFFIX?
  | .BYTE_LITERAL =>
    seq [text "b'", cut, choice [name .ASCII_FOR_CHAR, name .BYTE_ESCAPE], text "'", optional (name .SUFFIX)]
  -- lex.token.byte.syntax:
  -- ASCII_FOR_CHAR -> ![`'` `\` LF CR TAB] ASCII
  | .ASCII_FOR_CHAR =>
    seq [notNext (choice [range '\'' '\'', range '\\' '\\', name .LF, name .CR, name .TAB]), name .ASCII]
  -- lex.token.byte.syntax:
  -- BYTE_ESCAPE ->
  --       `\x` HEX_DIGIT HEX_DIGIT
  --     | `\n` | `\r` | `\t` | `\\` | `\0` | `\'` | `\"`
  | .BYTE_ESCAPE =>
    choice [seq [text "\\x", name .HEX_DIGIT, name .HEX_DIGIT], text "\\n", text "\\r", text "\\t", text "\\\\", text "\\0", text "\\'", text "\\\""]
  -- lex.token.str-byte.syntax:
  -- BYTE_STRING_LITERAL ->
  --     `b"` ^ ( ASCII_FOR_STRING | BYTE_ESCAPE | STRING_CONTINUE )* `"` SUFFIX?
  | .BYTE_STRING_LITERAL =>
    seq [text "b\"", cut, any (choice [name .ASCII_FOR_STRING, name .BYTE_ESCAPE, name .STRING_CONTINUE]), text "\"", optional (name .SUFFIX)]
  -- lex.token.str-byte.syntax:
  -- ASCII_FOR_STRING -> ![`"` `\` CR] ASCII
  | .ASCII_FOR_STRING =>
    seq [notNext (choice [range '"' '"', range '\\' '\\', name .CR]), name .ASCII]
  -- lex.token.str-byte-raw.syntax:
  -- RAW_BYTE_STRING_LITERAL ->
  --       `br` `"` ^ RAW_BYTE_STRING_CONTENT `"` SUFFIX?
  --     | `br` `#`{n:1..=255} ^ `"` RAW_BYTE_STRING_CONTENT_HASHED `"` `#`{n} SUFFIX?
  | .RAW_BYTE_STRING_LITERAL =>
    choice [seq [text "br", text "\"", cut, name .RAW_BYTE_STRING_CONTENT, text "\"", optional (name .SUFFIX)], seq [text "br", counted "n" (text "#") 1 (some 255), cut, text "\"", name .RAW_BYTE_STRING_CONTENT_HASHED, text "\"", again "n" (text "#"), optional (name .SUFFIX)]]
  -- lex.token.str-byte-raw.syntax:
  -- RAW_BYTE_STRING_CONTENT -> (!`"` ASCII_FOR_RAW )*
  | .RAW_BYTE_STRING_CONTENT =>
    any (seq [notNext (text "\""), name .ASCII_FOR_RAW])
  -- lex.token.str-byte-raw.syntax:
  -- RAW_BYTE_STRING_CONTENT_HASHED -> (!(`"` `#`{n}) ASCII_FOR_RAW )*
  | .RAW_BYTE_STRING_CONTENT_HASHED =>
    any (seq [notNext (seq [text "\"", again "n" (text "#")]), name .ASCII_FOR_RAW])
  -- lex.token.str-byte-raw.syntax:
  -- ASCII_FOR_RAW -> !CR ASCII
  | .ASCII_FOR_RAW =>
    seq [notNext (name .CR), name .ASCII]
  -- lex.token.str-c.syntax:
  -- C_STRING_LITERAL ->
  --     `c"` ^ (
  --         ~[`"` `\` CR NUL]
  --       | !(`\0` | `\x00`) BYTE_ESCAPE
  --       | !(`\u{` (`0` `_`*){1..=6} `}`) UNICODE_ESCAPE
  --       | STRING_CONTINUE
  --     )* `"` SUFFIX?
  | .C_STRING_LITERAL =>
    seq [text "c\"", cut, any (choice [except (choice [range '"' '"', range '\\' '\\', name .CR, name .NUL]), seq [notNext (choice [text "\\0", text "\\x00"]), name .BYTE_ESCAPE], seq [notNext (seq [text "\\u{", times (seq [text "0", any (text "_")]) 1 (some 6), text "}"]), name .UNICODE_ESCAPE], name .STRING_CONTINUE]), text "\"", optional (name .SUFFIX)]
  -- lex.token.str-c-raw.syntax:
  -- RAW_C_STRING_LITERAL ->
  --       `cr` `"` ^ RAW_C_STRING_CONTENT `"` SUFFIX?
  --     | `cr` `#`{n:1..=255} ^ `"` RAW_C_STRING_CONTENT_HASHED `"` `#`{n} SUFFIX?
  | .RAW_C_STRING_LITERAL =>
    choice [seq [text "cr", text "\"", cut, name .RAW_C_STRING_CONTENT, text "\"", optional (name .SUFFIX)], seq [text "cr", counted "n" (text "#") 1 (some 255), cut, text "\"", name .RAW_C_STRING_CONTENT_HASHED, text "\"", again "n" (text "#"), optional (name .SUFFIX)]]
  -- lex.token.str-c-raw.syntax:
  -- RAW_C_STRING_CONTENT -> (!`"` ~[CR NUL] )*
  | .RAW_C_STRING_CONTENT =>
    any (seq [notNext (text "\""), except (choice [name .CR, name .NUL])])
  -- lex.token.str-c-raw.syntax:
  -- RAW_C_STRING_CONTENT_HASHED -> (!(`"` `#`{n}) ~[CR NUL] )*
  | .RAW_C_STRING_CONTENT_HASHED =>
    any (seq [notNext (seq [text "\"", again "n" (text "#")]), except (choice [name .CR, name .NUL])])
  -- lex.token.literal.int.syntax:
  -- INTEGER_LITERAL ->
  --     ( BIN_LITERAL | OCT_LITERAL | HEX_LITERAL | DEC_LITERAL )
  --     ^ !RESERVED_FLOAT SUFFIX?
  | .INTEGER_LITERAL =>
    seq [choice [name .BIN_LITERAL, name .OCT_LITERAL, name .HEX_LITERAL, name .DEC_LITERAL], cut, notNext (name .RESERVED_FLOAT), optional (name .SUFFIX)]
  -- lex.token.literal.int.syntax:
  -- DEC_LITERAL -> DEC_DIGIT (DEC_DIGIT|`_`)*
  | .DEC_LITERAL =>
    seq [name .DEC_DIGIT, any (choice [name .DEC_DIGIT, text "_"])]
  -- lex.token.literal.int.syntax:
  -- BIN_LITERAL -> `0b` ^ `_`* BIN_DIGIT (BIN_DIGIT|`_`)* ![`e` `E` `2`-`9`]
  | .BIN_LITERAL =>
    seq [text "0b", cut, any (text "_"), name .BIN_DIGIT, any (choice [name .BIN_DIGIT, text "_"]), notNext (choice [range 'e' 'e', range 'E' 'E', range '2' '9'])]
  -- lex.token.literal.int.syntax:
  -- OCT_LITERAL -> `0o` ^ `_`* OCT_DIGIT (OCT_DIGIT|`_`)* ![`e` `E` `8`-`9`]
  | .OCT_LITERAL =>
    seq [text "0o", cut, any (text "_"), name .OCT_DIGIT, any (choice [name .OCT_DIGIT, text "_"]), notNext (choice [range 'e' 'e', range 'E' 'E', range '8' '9'])]
  -- lex.token.literal.int.syntax:
  -- HEX_LITERAL -> `0x` ^ `_`* HEX_DIGIT (HEX_DIGIT|`_`)*
  | .HEX_LITERAL =>
    seq [text "0x", cut, any (text "_"), name .HEX_DIGIT, any (choice [name .HEX_DIGIT, text "_"])]
  -- lex.token.literal.int.syntax:
  -- BIN_DIGIT -> [`0`-`1`]
  | .BIN_DIGIT =>
    range '0' '1'
  -- lex.token.literal.int.syntax:
  -- OCT_DIGIT -> [`0`-`7`]
  | .OCT_DIGIT =>
    range '0' '7'
  -- lex.token.literal.int.syntax:
  -- DEC_DIGIT -> [`0`-`9`]
  | .DEC_DIGIT =>
    range '0' '9'
  -- lex.token.literal.int.syntax:
  -- HEX_DIGIT -> [`0`-`9` `a`-`f` `A`-`F`]
  | .HEX_DIGIT =>
    choice [range '0' '9', range 'a' 'f', range 'A' 'F']
  -- lex.token.literal.int.syntax:
  -- RESERVED_FLOAT -> `.` !(`.` | `_` | XID_Start)
  | .RESERVED_FLOAT =>
    seq [text ".", notNext (choice [text ".", text "_", name .XID_Start])]
  -- lex.token.literal.int.tuple-field.syntax:
  -- TUPLE_INDEX -> DEC_LITERAL | BIN_LITERAL | OCT_LITERAL | HEX_LITERAL
  | .TUPLE_INDEX =>
    choice [name .DEC_LITERAL, name .BIN_LITERAL, name .OCT_LITERAL, name .HEX_LITERAL]
  -- lex.token.literal.float.syntax:
  -- FLOAT_LITERAL ->
  --       DEC_LITERAL (`.` DEC_LITERAL)? FLOAT_EXPONENT SUFFIX?
  --     | DEC_LITERAL `.` DEC_LITERAL SUFFIX?
  --     | DEC_LITERAL `.` !(`.` | `_` | XID_Start)
  | .FLOAT_LITERAL =>
    choice [seq [name .DEC_LITERAL, optional (seq [text ".", name .DEC_LITERAL]), name .FLOAT_EXPONENT, optional (name .SUFFIX)], seq [name .DEC_LITERAL, text ".", name .DEC_LITERAL, optional (name .SUFFIX)], seq [name .DEC_LITERAL, text ".", notNext (choice [text ".", text "_", name .XID_Start])]]
  -- lex.token.literal.float.syntax:
  -- FLOAT_EXPONENT ->
  --     (`e`|`E`) ^ (`+`|`-`)? `_`* DEC_DIGIT (DEC_DIGIT|`_`)*
  | .FLOAT_EXPONENT =>
    seq [choice [text "e", text "E"], cut, optional (choice [text "+", text "-"]), any (text "_"), name .DEC_DIGIT, any (choice [name .DEC_DIGIT, text "_"])]
  -- lex.token.life.syntax:
  -- LIFETIME_TOKEN ->
  --       RAW_LIFETIME
  --     | `'` IDENTIFIER_OR_KEYWORD !`'`
  | .LIFETIME_TOKEN =>
    choice [name .RAW_LIFETIME, seq [text "'", name .IDENTIFIER_OR_KEYWORD, notNext (text "'")]]
  -- lex.token.life.syntax:
  -- LIFETIME_OR_LABEL ->
  --       RAW_LIFETIME
  --     | `'` NON_KEYWORD_IDENTIFIER !`'`
  | .LIFETIME_OR_LABEL =>
    choice [name .RAW_LIFETIME, seq [text "'", name .NON_KEYWORD_IDENTIFIER, notNext (text "'")]]
  -- lex.token.life.syntax:
  -- RAW_LIFETIME ->
  --     `'r#` ^ IDENTIFIER_OR_KEYWORD !`'`
  | .RAW_LIFETIME =>
    seq [text "'r#", cut, name .IDENTIFIER_OR_KEYWORD, notNext (text "'")]
  -- lex.token.life.syntax:
  -- RESERVED_RAW_LIFETIME -> `'r#` (`_` | `crate` | `self` | `Self` | `super`) !(`'` | XID_Continue)
  | .RESERVED_RAW_LIFETIME =>
    seq [text "'r#", choice [text "_", text "crate", text "self", text "Self", text "super"], notNext (choice [text "'", name .XID_Continue])]
  -- lex.token.punct.syntax:
  -- PUNCTUATION ->
  --       `...`
  --     | `..=`
  --     | `<<=`
  --     | `>>=`
  --     | `!=`
  --     | `%=`
  --     | `&&`
  --     | `&=`
  --     | `*=`
  --     | `+=`
  --     | `-=`
  --     | `->`
  --     | `..`
  --     | `/=`
  --     | `::`
  --     | `<-`
  --     | `<<`
  --     | `<=`
  --     | `==`
  --     | `=>`
  --     | `>=`
  --     | `>>`
  --     | `^=`
  --     | `|=`
  --     | `||`
  --     | `!`
  --     | `#`
  --     | `$`
  --     | `%`
  --     | `&`
  --     | `(`
  --     | `)`
  --     | `*`
  --     | `+`
  --     | `,`
  --     | `-`
  --     | `.`
  --     | `/`
  --     | `:`
  --     | `;`
  --     | `<`
  --     | `=`
  --     | `>`
  --     | `?`
  --     | `@`
  --     | `[`
  --     | `]`
  --     | `^`
  --     | `{`
  --     | `|`
  --     | `}`
  --     | `~`
  | .PUNCTUATION =>
    choice [text "...", text "..=", text "<<=", text ">>=", text "!=", text "%=", text "&&", text "&=", text "*=", text "+=", text "-=", text "->", text "..", text "/=", text "::", text "<-", text "<<", text "<=", text "==", text "=>", text ">=", text ">>", text "^=", text "|=", text "||", text "!", text "#", text "$", text "%", text "&", text "(", text ")", text "*", text "+", text ",", text "-", text ".", text "/", text ":", text ";", text "<", text "=", text ">", text "?", text "@", text "[", text "]", text "^", text "{", text "|", text "}", text "~"]
  -- lex.token.reserved.syntax:
  -- RESERVED_TOKEN ->
  --       RESERVED_GUARDED_STRING_LITERAL
  --     | RESERVED_POUNDS
  --     | RESERVED_RAW_IDENTIFIER
  --     | RESERVED_RAW_LIFETIME
  --     | RESERVED_TOKEN_DOUBLE_QUOTE
  --     | RESERVED_TOKEN_LIFETIME
  --     | RESERVED_TOKEN_POUND
  --     | RESERVED_TOKEN_SINGLE_QUOTE
  | .RESERVED_TOKEN =>
    choice [name .RESERVED_GUARDED_STRING_LITERAL, name .RESERVED_POUNDS, name .RESERVED_RAW_IDENTIFIER, name .RESERVED_RAW_LIFETIME, name .RESERVED_TOKEN_DOUBLE_QUOTE, name .RESERVED_TOKEN_LIFETIME, name .RESERVED_TOKEN_POUND, name .RESERVED_TOKEN_SINGLE_QUOTE]
  -- lex.token.reserved-prefix.syntax:
  -- RESERVED_TOKEN_DOUBLE_QUOTE ->
  --     IDENTIFIER_OR_KEYWORD _except `b` or `c` or `r` or `br` or `cr`_ `"`
  | .RESERVED_TOKEN_DOUBLE_QUOTE =>
    seq [such (name .IDENTIFIER_OR_KEYWORD) .except [text "b", text "c", text "r", text "br", text "cr"], text "\""]
  -- lex.token.reserved-prefix.syntax:
  -- RESERVED_TOKEN_SINGLE_QUOTE ->
  --     IDENTIFIER_OR_KEYWORD _except `b`_ `'`
  | .RESERVED_TOKEN_SINGLE_QUOTE =>
    seq [such (name .IDENTIFIER_OR_KEYWORD) .except [text "b"], text "'"]
  -- lex.token.reserved-prefix.syntax:
  -- RESERVED_TOKEN_POUND ->
  --     IDENTIFIER_OR_KEYWORD _except `r` or `br` or `cr`_ `#`
  | .RESERVED_TOKEN_POUND =>
    seq [such (name .IDENTIFIER_OR_KEYWORD) .except [text "r", text "br", text "cr"], text "#"]
  -- lex.token.reserved-prefix.syntax:
  -- RESERVED_TOKEN_LIFETIME ->
  --     `'` IDENTIFIER_OR_KEYWORD _except `r`_ `#`
  | .RESERVED_TOKEN_LIFETIME =>
    seq [text "'", such (name .IDENTIFIER_OR_KEYWORD) .except [text "r"], text "#"]
  -- lex.token.reserved-guards.syntax:
  -- RESERVED_GUARDED_STRING_LITERAL -> `#`+ STRING_LITERAL
  | .RESERVED_GUARDED_STRING_LITERAL =>
    seq [some (text "#"), name .STRING_LITERAL]
  -- lex.token.reserved-guards.syntax:
  -- RESERVED_POUNDS -> `#`{2..}
  | .RESERVED_POUNDS =>
    times (text "#") 2 none
  -- bound.syntax:
  -- Bounds -> Bound ( `+` Bound )* `+`?
  | .Bounds =>
    seq [name .Bound, any (seq [text "+", name .Bound]), optional (text "+")]
  -- bound.syntax:
  -- Bound -> Lifetime | TraitBound | UseBound
  | .Bound =>
    choice [name .Lifetime, name .TraitBound, name .UseBound]
  -- bound.syntax:
  -- TraitBound ->
  --       ( `?` | ForLifetimes )? TypePath
  --     | `(` ( `?` | ForLifetimes )? TypePath `)`
  | .TraitBound =>
    choice [seq [optional (choice [text "?", name .ForLifetimes]), name .TypePath], seq [text "(", optional (choice [text "?", name .ForLifetimes]), name .TypePath, text ")"]]
  -- bound.syntax:
  -- LifetimeBounds -> ( Lifetime `+` )* Lifetime?
  | .LifetimeBounds =>
    seq [any (seq [name .Lifetime, text "+"]), optional (name .Lifetime)]
  -- bound.syntax:
  -- Lifetime ->
  --       LIFETIME_OR_LABEL
  --     | `'static`
  --     | `'_`
  | .Lifetime =>
    choice [name .LIFETIME_OR_LABEL, text "'static", text "'_"]
  -- bound.syntax:
  -- UseBound -> `use` UseBoundGenericArgs
  | .UseBound =>
    seq [text "use", name .UseBoundGenericArgs]
  -- bound.syntax:
  -- UseBoundGenericArgs ->
  --       `<` `>`
  --     | `<` ( UseBoundGenericArg `,`)* UseBoundGenericArg `,`? `>`
  | .UseBoundGenericArgs =>
    choice [seq [text "<", text ">"], seq [text "<", any (seq [name .UseBoundGenericArg, text ","]), name .UseBoundGenericArg, optional (text ","), text ">"]]
  -- bound.syntax:
  -- UseBoundGenericArg ->
  --       Lifetime
  --     | IDENTIFIER
  --     | `Self`
  | .UseBoundGenericArg =>
    choice [name .Lifetime, name .IDENTIFIER, text "Self"]
  -- bound.higher-ranked.syntax:
  -- ForLifetimes -> `for` GenericParams
  | .ForLifetimes =>
    seq [text "for", name .GenericParams]
  -- type.name.syntax:
  -- Type ->
  --       TypeNoBounds
  --     | ImplTraitType
  --     | TraitObjectType
  | .«Type» =>
    choice [name .TypeNoBounds, name .ImplTraitType, name .TraitObjectType]
  -- type.name.syntax:
  -- TypeNoBounds ->
  --       ParenthesizedType
  --     | ImplTraitTypeOneBound
  --     | TraitObjectTypeOneBound
  --     | TypePath
  --     | TupleType
  --     | NeverType
  --     | RawPointerType
  --     | ReferenceType
  --     | ArrayType
  --     | SliceType
  --     | InferredType
  --     | QualifiedPathInType
  --     | BareFunctionType
  --     | MacroInvocation
  | .TypeNoBounds =>
    choice [name .ParenthesizedType, name .ImplTraitTypeOneBound, name .TraitObjectTypeOneBound, name .TypePath, name .TupleType, name .NeverType, name .RawPointerType, name .ReferenceType, name .ArrayType, name .SliceType, name .InferredType, name .QualifiedPathInType, name .BareFunctionType, name .MacroInvocation]
  -- type.name.parenthesized.syntax:
  -- ParenthesizedType -> `(` Type `)`
  | .ParenthesizedType =>
    seq [text "(", name .«Type», text ")"]
  -- type.array.syntax:
  -- ArrayType -> `[` Type `;` Expression `]`
  | .ArrayType =>
    seq [text "[", name .«Type», text ";", name .Expression, text "]"]
  -- type.fn-pointer.syntax:
  -- BareFunctionType ->
  --     ForLifetimes? FunctionTypeQualifiers `fn`
  --        `(` FunctionParametersMaybeNamedVariadic? `)` BareFunctionReturnType?
  | .BareFunctionType =>
    seq [optional (name .ForLifetimes), name .FunctionTypeQualifiers, text "fn", text "(", optional (name .FunctionParametersMaybeNamedVariadic), text ")", optional (name .BareFunctionReturnType)]
  -- type.fn-pointer.syntax:
  -- FunctionTypeQualifiers -> `unsafe`? (`extern` Abi?)?
  | .FunctionTypeQualifiers =>
    seq [optional (text "unsafe"), optional (seq [text "extern", optional (name .Abi)])]
  -- type.fn-pointer.syntax:
  -- BareFunctionReturnType -> `->` TypeNoBounds
  | .BareFunctionReturnType =>
    seq [text "->", name .TypeNoBounds]
  -- type.fn-pointer.syntax:
  -- FunctionParametersMaybeNamedVariadic ->
  --     MaybeNamedFunctionParameters | MaybeNamedFunctionParametersVariadic
  | .FunctionParametersMaybeNamedVariadic =>
    choice [name .MaybeNamedFunctionParameters, name .MaybeNamedFunctionParametersVariadic]
  -- type.fn-pointer.syntax:
  -- MaybeNamedFunctionParameters ->
  --     MaybeNamedParam ( `,` MaybeNamedParam )* `,`?
  | .MaybeNamedFunctionParameters =>
    seq [name .MaybeNamedParam, any (seq [text ",", name .MaybeNamedParam]), optional (text ",")]
  -- type.fn-pointer.syntax:
  -- MaybeNamedParam ->
  --     OuterAttribute* ( ( IDENTIFIER | `_` ) `:` )? Type
  | .MaybeNamedParam =>
    seq [any (name .OuterAttribute), optional (seq [choice [name .IDENTIFIER, text "_"], text ":"]), name .«Type»]
  -- type.fn-pointer.syntax:
  -- MaybeNamedFunctionParametersVariadic ->
  --     ( MaybeNamedParam `,` )* MaybeNamedParam `,` OuterAttribute* `...`
  | .MaybeNamedFunctionParametersVariadic =>
    seq [any (seq [name .MaybeNamedParam, text ","]), name .MaybeNamedParam, text ",", any (name .OuterAttribute), text "..."]
  -- type.impl-trait.syntax:
  -- ImplTraitType -> `impl` Bounds?
  | .ImplTraitType =>
    seq [text "impl", optional (name .Bounds)]
  -- type.impl-trait.syntax:
  -- ImplTraitTypeOneBound -> `impl` TraitBound?
  | .ImplTraitTypeOneBound =>
    seq [text "impl", optional (name .TraitBound)]
  -- type.inferred.syntax:
  -- InferredType -> `_`
  | .InferredType =>
    text "_"
  -- type.never.syntax:
  -- NeverType -> `!`
  | .NeverType =>
    text "!"
  -- type.pointer.reference.syntax:
  -- ReferenceType -> `&` Lifetime? `mut`? TypeNoBounds
  | .ReferenceType =>
    seq [text "&", optional (name .Lifetime), optional (text "mut"), name .TypeNoBounds]
  -- type.pointer.raw.syntax:
  -- RawPointerType -> `*` ( `mut` | `const` ) TypeNoBounds
  | .RawPointerType =>
    seq [text "*", choice [text "mut", text "const"], name .TypeNoBounds]
  -- type.slice.syntax:
  -- SliceType -> `[` Type `]`
  | .SliceType =>
    seq [text "[", name .«Type», text "]"]
  -- type.trait-object.syntax:
  -- TraitObjectType -> Bounds[^bare-2021] | `dyn`[^dyn-2018] Bounds?
  | .TraitObjectType =>
    choice [name .Bounds, seq [text "dyn", optional (name .Bounds)]]
  -- type.trait-object.syntax:
  -- TraitObjectTypeOneBound -> TraitBound[^bare-2021] | `dyn`[^dyn-2018] TraitBound?
  | .TraitObjectTypeOneBound =>
    choice [name .TraitBound, seq [text "dyn", optional (name .TraitBound)]]
  -- type.tuple.syntax:
  -- TupleType ->
  --       `(` `)`
  --     | `(` ( Type `,` )+ Type? `)`
  | .TupleType =>
    choice [seq [text "(", text ")"], seq [text "(", some (seq [name .«Type», text ","]), optional (name .«Type»), text ")"]]
  -- vis.syntax:
  -- Visibility ->
  --       `pub`
  --     | `pub` `(` `crate` `)`
  --     | `pub` `(` `self` `)`
  --     | `pub` `(` `super` `)`
  --     | `pub` `(` `in` SimplePath `)`
  | .Visibility =>
    choice [text "pub", seq [text "pub", text "(", text "crate", text ")"], seq [text "pub", text "(", text "self", text ")"], seq [text "pub", text "(", text "super", text ")"], seq [text "pub", text "(", text "in", name .SimplePath, text ")"]]
  -- whitespace.syntax:
  -- WHITESPACE ->
  --       U+0009 // Horizontal tab, `'\t'`
  --     | U+000A // Line feed, `'\n'`
  --     | U+000B // Vertical tab
  --     | U+000C // Form feed
  --     | U+000D // Carriage return, `'\r'`
  --     | U+0020 // Space, `' '`
  --     | U+0085 // Next line
  --     | U+200E // Left-to-right mark
  --     | U+200F // Right-to-left mark
  --     | U+2028 // Line separator
  --     | U+2029 // Paragraph separator
  | .WHITESPACE =>
    choice [range '\t' '\t', range '\n' '\n', range '\x0b' '\x0b', range '\x0c' '\x0c', range '\r' '\r', range ' ' ' ', range '\x85' '\x85', range '\u200e' '\u200e', range '\u200f' '\u200f', range '\u2028' '\u2028', range '\u2029' '\u2029']
  -- whitespace.syntax:
  -- TAB -> U+0009 // Horizontal tab, `'\t'`
  | .TAB =>
    range '\t' '\t'
  -- whitespace.syntax:
  -- LF -> U+000A  // Line feed, `'\n'`
  | .LF =>
    range '\n' '\n'
  -- whitespace.syntax:
  -- CR -> U+000D  // Carriage return, `'\r'`
  | .CR =>
    range '\r' '\r'
  -- whitespace.syntax:
  -- SP -> U+0020  // Space, `' '`
  | .SP =>
    range ' ' ' '
  -- const_trait_impl
  | .BoundConstness =>
    choice []
  -- forced_keywords
  | .BuiltinSyntax =>
    choice []
  -- min_specialization, final_associated_functions
  | .Defaultness =>
    choice []
  -- impl_restriction
  | .ImplRestriction =>
    choice []
  -- decl_macro
  | .MacroDefinition =>
    choice []
  -- trait_alias
  | .TraitAlias =>
    choice []
  -- try_blocks
  | .TryBlockExpression =>
    choice []

/-- All productions, in the order of the text. -/
def names : Array Name := #[
  .InnerAttribute, .OuterAttribute, .Attr, .AttrInput, .MetaItem, .MetaSeq, .MetaItemInner, .MetaWord, .MetaNameValueStr, .MetaListPaths,
  .MetaListIdents, .MetaListNameValueStr, .InlineAttribute, .CollapseDebuginfoAttribute, .CollapseDebuginfoOption, .COMMENT, .LINE_COMMENT, .BLOCK_COMMENT, .INNER_LINE_DOC, .LINE_DOC_COMMENT_CONTENT,
  .INNER_BLOCK_DOC, .OUTER_LINE_DOC, .OUTER_BLOCK_DOC, .BLOCK_CHAR, .DOC_BLOCK_CHAR, .NESTED_BLOCK_DOC_COMMENT, .ConfigurationPredicate, .ConfigurationOption, .ConfigurationAll, .ConfigurationAny,
  .ConfigurationNot, .ConfigurationPredicateList, .CfgAttribute, .CfgAttrAttribute, .CfgAttrs, .CfgSelect, .CfgSelectArms, .CfgSelectConfigurationPredicate, .Crate, .Expression,
  .ExpressionWithoutBlock, .ExpressionWithoutBlockNoAttrs, .ExpressionWithBlock, .ExpressionWithBlockNoAttrs, .ArrayExpression, .ArrayElements, .IndexExpression, .AwaitExpression, .BlockExpression, .BlockExpressionNoInnerAttributes,
  .Statements, .AsyncBlockExpression, .ConstBlockExpression, .UnsafeBlockExpression, .CallExpression, .CallParams, .ClosureExpression, .ClosureParameters, .ClosureParam, .FieldExpression,
  .GroupedExpression, .IfExpression, .Conditions, .LetChain, .LetChainCondition, .ExcludedConditions, .LiteralExpression, .LoopExpression, .InfiniteLoopExpression, .PredicateLoopExpression,
  .IteratorLoopExpression, .LoopLabel, .BreakExpression, .LabelBlockExpression, .ContinueExpression, .MatchExpression, .Scrutinee, .MatchArms, .MatchArm, .MatchArmGuard,
  .MatchConditions, .MatchGuardChain, .MatchGuardCondition, .MatchGuardScrutinee, .ExcludedMatchConditions, .MethodCallExpression, .OperatorExpression, .BorrowExpression, .DereferenceExpression, .TryPropagationExpression,
  .NegationExpression, .ArithmeticOrLogicalExpression, .ComparisonExpression, .LazyBooleanExpression, .TypeCastExpression, .AssignmentExpression, .CompoundAssignmentExpression, .PathExpression, .RangeExpression, .RangeExpr,
  .RangeFromExpr, .RangeToExpr, .RangeFullExpr, .RangeInclusiveExpr, .RangeToInclusiveExpr, .ReturnExpression, .StructExpression, .StructExprFields, .StructExprField, .StructBase,
  .TupleExpression, .TupleElements, .TupleIndexingExpression, .UnderscoreExpression, .IDENTIFIER_OR_KEYWORD, .XID_Start, .XID_Continue, .RAW_IDENTIFIER, .NON_KEYWORD_IDENTIFIER, .IDENTIFIER,
  .RESERVED_RAW_IDENTIFIER, .AsmArgs, .FormatString, .AsmAttrFormatString, .AsmOperand, .AsmAttrOperand, .ClobberAbi, .AsmOptions, .AsmOption, .RegOperand,
  .ParamName, .DualDirSpecExpression, .RegSpec, .RegisterClass, .ExplicitRegister, .DirSpec, .DualDirSpec, .CHAR, .ASCII, .NUL,
  .EOF, .Item, .VisItem, .MacroItem, .AssociatedItem, .ConstantItem, .Enumeration, .EnumVariants, .EnumVariant, .EnumVariantTuple,
  .EnumVariantStruct, .EnumVariantDiscriminant, .ExternCrate, .CrateRef, .AsClause, .ExternBlock, .ExternalItem, .Function, .FunctionQualifiers, .ItemSafety,
  .Abi, .FunctionParameters, .SelfParam, .ShorthandSelf, .TypedSelf, .FunctionParam, .FunctionParamPattern, .FunctionReturnType, .GenericParams, .GenericParam,
  .LifetimeParam, .TypeParam, .ConstParam, .WhereClause, .WhereClauseItem, .LifetimeWhereClauseItem, .TypeBoundWhereClauseItem, .Implementation, .InherentImpl, .TraitImpl,
  .Module, .StaticItem, .Struct, .StructStruct, .TupleStruct, .StructFields, .StructField, .TupleFields, .TupleField, .Trait,
  .TypeAlias, .Union, .UseDeclaration, .UseTree, .STRICT_KEYWORDS, .RESERVED_KEYWORDS, .WEAK_KEYWORDS, .MacroRulesDefinition, .MacroRulesDef, .MacroRules,
  .MacroRule, .MacroMatcher, .MacroMatch, .MacroFragSpec, .MacroRepSep, .MacroRepOp, .MacroTranscriber, .MacroInvocation, .DelimTokenTree, .TokenTree,
  .MacroInvocationSemi, .SimplePath, .SimplePathSegment, .PathInExpression, .PathExprSegment, .PathIdentSegment, .GenericArgs, .GenericArgList, .TypeList, .GenericArg,
  .GenericArgsConst, .GenericArgsBinding, .GenericArgsBounds, .QualifiedPathInExpression, .QualifiedPathType, .QualifiedPathInType, .TypePath, .TypePathSegment, .Pattern, .PatternNoTopAlt,
  .PatternWithoutModernRange, .LiteralPattern, .IdentifierPattern, .WildcardPattern, .RestPattern, .ModernRangePattern, .RangeExclusivePattern, .RangeInclusivePattern, .RangeFromPattern, .RangeToExclusivePattern,
  .RangeToInclusivePattern, .ObsoleteRangePattern, .RangePatternBound, .ReferencePattern, .StructPattern, .StructPatternElements, .StructPatternFields, .StructPatternField, .StructPatternEtCetera, .TupleStructPattern,
  .TupleStructItems, .TuplePattern, .TuplePatternItems, .GroupedPattern, .SlicePattern, .SlicePatternItems, .PathPattern, .ProcMacroDeriveAttribute, .DeriveMacroName, .DeriveMacroAttributes,
  .SHEBANG, .SHEBANG_BLOCK_COMMENT, .SHEBANG_NESTED_BLOCK_COMMENT, .Statement, .LetStatement, .ExpressionStatement, .Token, .SUFFIX, .CHAR_LITERAL, .QUOTE_ESCAPE,
  .ASCII_ESCAPE, .UNICODE_ESCAPE, .STRING_LITERAL, .STRING_CONTINUE, .RAW_STRING_LITERAL, .RAW_STRING_CONTENT, .RAW_STRING_CONTENT_HASHED, .BYTE_LITERAL, .ASCII_FOR_CHAR, .BYTE_ESCAPE,
  .BYTE_STRING_LITERAL, .ASCII_FOR_STRING, .RAW_BYTE_STRING_LITERAL, .RAW_BYTE_STRING_CONTENT, .RAW_BYTE_STRING_CONTENT_HASHED, .ASCII_FOR_RAW, .C_STRING_LITERAL, .RAW_C_STRING_LITERAL, .RAW_C_STRING_CONTENT, .RAW_C_STRING_CONTENT_HASHED,
  .INTEGER_LITERAL, .DEC_LITERAL, .BIN_LITERAL, .OCT_LITERAL, .HEX_LITERAL, .BIN_DIGIT, .OCT_DIGIT, .DEC_DIGIT, .HEX_DIGIT, .RESERVED_FLOAT,
  .TUPLE_INDEX, .FLOAT_LITERAL, .FLOAT_EXPONENT, .LIFETIME_TOKEN, .LIFETIME_OR_LABEL, .RAW_LIFETIME, .RESERVED_RAW_LIFETIME, .PUNCTUATION, .RESERVED_TOKEN, .RESERVED_TOKEN_DOUBLE_QUOTE,
  .RESERVED_TOKEN_SINGLE_QUOTE, .RESERVED_TOKEN_POUND, .RESERVED_TOKEN_LIFETIME, .RESERVED_GUARDED_STRING_LITERAL, .RESERVED_POUNDS, .Bounds, .Bound, .TraitBound, .LifetimeBounds, .Lifetime,
  .UseBound, .UseBoundGenericArgs, .UseBoundGenericArg, .ForLifetimes, .«Type», .TypeNoBounds, .ParenthesizedType, .ArrayType, .BareFunctionType, .FunctionTypeQualifiers,
  .BareFunctionReturnType, .FunctionParametersMaybeNamedVariadic, .MaybeNamedFunctionParameters, .MaybeNamedParam, .MaybeNamedFunctionParametersVariadic, .ImplTraitType, .ImplTraitTypeOneBound, .InferredType, .NeverType, .ReferenceType,
  .RawPointerType, .SliceType, .TraitObjectType, .TraitObjectTypeOneBound, .TupleType, .Visibility, .WHITESPACE, .TAB, .LF, .CR,
  .SP, .BoundConstness, .BuiltinSyntax, .Defaultness, .ImplRestriction, .MacroDefinition, .TraitAlias, .TryBlockExpression]

/-- The part of the language that a production is of. -/
def part : Name → String
  | .InnerAttribute | .OuterAttribute | .Attr | .AttrInput | .MetaItem | .MetaSeq | .MetaItemInner | .MetaWord | .MetaNameValueStr | .MetaListPaths | .MetaListIdents | .MetaListNameValueStr | .InlineAttribute | .CollapseDebuginfoAttribute | .CollapseDebuginfoOption | .ProcMacroDeriveAttribute | .DeriveMacroName | .DeriveMacroAttributes => "attributes"
  | .COMMENT | .LINE_COMMENT | .BLOCK_COMMENT | .INNER_LINE_DOC | .LINE_DOC_COMMENT_CONTENT | .INNER_BLOCK_DOC | .OUTER_LINE_DOC | .OUTER_BLOCK_DOC | .BLOCK_CHAR | .DOC_BLOCK_CHAR | .NESTED_BLOCK_DOC_COMMENT | .IDENTIFIER_OR_KEYWORD | .XID_Start | .XID_Continue | .RAW_IDENTIFIER | .NON_KEYWORD_IDENTIFIER | .IDENTIFIER | .RESERVED_RAW_IDENTIFIER | .CHAR | .ASCII | .NUL | .EOF | .STRICT_KEYWORDS | .RESERVED_KEYWORDS | .WEAK_KEYWORDS | .SHEBANG | .SHEBANG_BLOCK_COMMENT | .SHEBANG_NESTED_BLOCK_COMMENT | .Token | .SUFFIX | .CHAR_LITERAL | .QUOTE_ESCAPE | .ASCII_ESCAPE | .UNICODE_ESCAPE | .STRING_LITERAL | .STRING_CONTINUE | .RAW_STRING_LITERAL | .RAW_STRING_CONTENT | .RAW_STRING_CONTENT_HASHED | .BYTE_LITERAL | .ASCII_FOR_CHAR | .BYTE_ESCAPE | .BYTE_STRING_LITERAL | .ASCII_FOR_STRING | .RAW_BYTE_STRING_LITERAL | .RAW_BYTE_STRING_CONTENT | .RAW_BYTE_STRING_CONTENT_HASHED | .ASCII_FOR_RAW | .C_STRING_LITERAL | .RAW_C_STRING_LITERAL | .RAW_C_STRING_CONTENT | .RAW_C_STRING_CONTENT_HASHED | .INTEGER_LITERAL | .DEC_LITERAL | .BIN_LITERAL | .OCT_LITERAL | .HEX_LITERAL | .BIN_DIGIT | .OCT_DIGIT | .DEC_DIGIT | .HEX_DIGIT | .RESERVED_FLOAT | .TUPLE_INDEX | .FLOAT_LITERAL | .FLOAT_EXPONENT | .LIFETIME_TOKEN | .LIFETIME_OR_LABEL | .RAW_LIFETIME | .RESERVED_RAW_LIFETIME | .PUNCTUATION | .RESERVED_TOKEN | .RESERVED_TOKEN_DOUBLE_QUOTE | .RESERVED_TOKEN_SINGLE_QUOTE | .RESERVED_TOKEN_POUND | .RESERVED_TOKEN_LIFETIME | .RESERVED_GUARDED_STRING_LITERAL | .RESERVED_POUNDS | .WHITESPACE | .TAB | .LF | .CR | .SP => "lexer"
  | .ConfigurationPredicate | .ConfigurationOption | .ConfigurationAll | .ConfigurationAny | .ConfigurationNot | .ConfigurationPredicateList | .CfgAttribute | .CfgAttrAttribute | .CfgAttrs | .CfgSelect | .CfgSelectArms | .CfgSelectConfigurationPredicate => "configuration"
  | .Crate | .Item | .VisItem | .MacroItem | .AssociatedItem | .ConstantItem | .Enumeration | .EnumVariants | .EnumVariant | .EnumVariantTuple | .EnumVariantStruct | .EnumVariantDiscriminant | .ExternCrate | .CrateRef | .AsClause | .ExternBlock | .ExternalItem | .Function | .FunctionQualifiers | .ItemSafety | .Abi | .FunctionParameters | .SelfParam | .ShorthandSelf | .TypedSelf | .FunctionParam | .FunctionParamPattern | .FunctionReturnType | .GenericParams | .GenericParam | .LifetimeParam | .TypeParam | .ConstParam | .WhereClause | .WhereClauseItem | .LifetimeWhereClauseItem | .TypeBoundWhereClauseItem | .Implementation | .InherentImpl | .TraitImpl | .Module | .StaticItem | .Struct | .StructStruct | .TupleStruct | .StructFields | .StructField | .TupleFields | .TupleField | .Trait | .TypeAlias | .Union | .UseDeclaration | .UseTree | .Visibility => "items"
  | .Expression | .ExpressionWithoutBlock | .ExpressionWithoutBlockNoAttrs | .ExpressionWithBlock | .ExpressionWithBlockNoAttrs | .ArrayExpression | .ArrayElements | .IndexExpression | .AwaitExpression | .BlockExpression | .BlockExpressionNoInnerAttributes | .Statements | .AsyncBlockExpression | .ConstBlockExpression | .UnsafeBlockExpression | .CallExpression | .CallParams | .ClosureExpression | .ClosureParameters | .ClosureParam | .FieldExpression | .GroupedExpression | .IfExpression | .Conditions | .LetChain | .LetChainCondition | .ExcludedConditions | .LiteralExpression | .LoopExpression | .InfiniteLoopExpression | .PredicateLoopExpression | .IteratorLoopExpression | .LoopLabel | .BreakExpression | .LabelBlockExpression | .ContinueExpression | .MatchExpression | .Scrutinee | .MatchArms | .MatchArm | .MatchArmGuard | .MatchConditions | .MatchGuardChain | .MatchGuardCondition | .MatchGuardScrutinee | .ExcludedMatchConditions | .MethodCallExpression | .OperatorExpression | .BorrowExpression | .DereferenceExpression | .TryPropagationExpression | .NegationExpression | .ArithmeticOrLogicalExpression | .ComparisonExpression | .LazyBooleanExpression | .TypeCastExpression | .AssignmentExpression | .CompoundAssignmentExpression | .PathExpression | .RangeExpression | .RangeExpr | .RangeFromExpr | .RangeToExpr | .RangeFullExpr | .RangeInclusiveExpr | .RangeToInclusiveExpr | .ReturnExpression | .StructExpression | .StructExprFields | .StructExprField | .StructBase | .TupleExpression | .TupleElements | .TupleIndexingExpression | .UnderscoreExpression => "expressions"
  | .AsmArgs | .FormatString | .AsmAttrFormatString | .AsmOperand | .AsmAttrOperand | .ClobberAbi | .AsmOptions | .AsmOption | .RegOperand | .ParamName | .DualDirSpecExpression | .RegSpec | .RegisterClass | .ExplicitRegister | .DirSpec | .DualDirSpec => "assembly"
  | .MacroRulesDefinition | .MacroRulesDef | .MacroRules | .MacroRule | .MacroMatcher | .MacroMatch | .MacroFragSpec | .MacroRepSep | .MacroRepOp | .MacroTranscriber | .MacroInvocation | .DelimTokenTree | .TokenTree | .MacroInvocationSemi => "macros"
  | .SimplePath | .SimplePathSegment | .PathInExpression | .PathExprSegment | .PathIdentSegment | .GenericArgs | .GenericArgList | .TypeList | .GenericArg | .GenericArgsConst | .GenericArgsBinding | .GenericArgsBounds | .QualifiedPathInExpression | .QualifiedPathType | .QualifiedPathInType | .TypePath | .TypePathSegment => "paths"
  | .Pattern | .PatternNoTopAlt | .PatternWithoutModernRange | .LiteralPattern | .IdentifierPattern | .WildcardPattern | .RestPattern | .ModernRangePattern | .RangeExclusivePattern | .RangeInclusivePattern | .RangeFromPattern | .RangeToExclusivePattern | .RangeToInclusivePattern | .ObsoleteRangePattern | .RangePatternBound | .ReferencePattern | .StructPattern | .StructPatternElements | .StructPatternFields | .StructPatternField | .StructPatternEtCetera | .TupleStructPattern | .TupleStructItems | .TuplePattern | .TuplePatternItems | .GroupedPattern | .SlicePattern | .SlicePatternItems | .PathPattern => "patterns"
  | .Statement | .LetStatement | .ExpressionStatement => "statements"
  | .Bounds | .Bound | .TraitBound | .LifetimeBounds | .Lifetime | .UseBound | .UseBoundGenericArgs | .UseBoundGenericArg | .ForLifetimes => "miscellaneous"
  | .«Type» | .TypeNoBounds | .ParenthesizedType | .ArrayType | .BareFunctionType | .FunctionTypeQualifiers | .BareFunctionReturnType | .FunctionParametersMaybeNamedVariadic | .MaybeNamedFunctionParameters | .MaybeNamedParam | .MaybeNamedFunctionParametersVariadic | .ImplTraitType | .ImplTraitTypeOneBound | .InferredType | .NeverType | .ReferenceType | .RawPointerType | .SliceType | .TraitObjectType | .TraitObjectTypeOneBound | .TupleType => "types"
  | .BoundConstness => "library"
  | .BuiltinSyntax => "library"
  | .Defaultness => "library"
  | .ImplRestriction => "library"
  | .MacroDefinition => "library"
  | .TraitAlias => "library"
  | .TryBlockExpression => "library"

/-- The rule or the section that a production stands in. -/
def unit : Name → String
  | .InnerAttribute => "attributes.syntax"
  | .OuterAttribute => "attributes.syntax"
  | .Attr => "attributes.syntax"
  | .AttrInput => "attributes.syntax"
  | .MetaItem => "attributes.meta.syntax"
  | .MetaSeq => "attributes.meta.syntax"
  | .MetaItemInner => "attributes.meta.syntax"
  | .MetaWord => "attributes.meta.builtin-syntax"
  | .MetaNameValueStr => "attributes.meta.builtin-syntax"
  | .MetaListPaths => "attributes.meta.builtin-syntax"
  | .MetaListIdents => "attributes.meta.builtin-syntax"
  | .MetaListNameValueStr => "attributes.meta.builtin-syntax"
  | .InlineAttribute => "attributes.codegen.inline.syntax"
  | .CollapseDebuginfoAttribute => "attributes.debugger.collapse_debuginfo.syntax"
  | .CollapseDebuginfoOption => "attributes.debugger.collapse_debuginfo.syntax"
  | .COMMENT => "comments.syntax"
  | .LINE_COMMENT => "comments.syntax"
  | .BLOCK_COMMENT => "comments.syntax"
  | .INNER_LINE_DOC => "comments.syntax"
  | .LINE_DOC_COMMENT_CONTENT => "comments.syntax"
  | .INNER_BLOCK_DOC => "comments.syntax"
  | .OUTER_LINE_DOC => "comments.syntax"
  | .OUTER_BLOCK_DOC => "comments.syntax"
  | .BLOCK_CHAR => "comments.syntax"
  | .DOC_BLOCK_CHAR => "comments.syntax"
  | .NESTED_BLOCK_DOC_COMMENT => "comments.syntax"
  | .ConfigurationPredicate => "cfg.syntax"
  | .ConfigurationOption => "cfg.syntax"
  | .ConfigurationAll => "cfg.syntax"
  | .ConfigurationAny => "cfg.syntax"
  | .ConfigurationNot => "cfg.syntax"
  | .ConfigurationPredicateList => "cfg.syntax"
  | .CfgAttribute => "cfg.attr.syntax"
  | .CfgAttrAttribute => "cfg.cfg_attr.syntax"
  | .CfgAttrs => "cfg.cfg_attr.syntax"
  | .CfgSelect => "cfg.cfg_select.syntax"
  | .CfgSelectArms => "cfg.cfg_select.syntax"
  | .CfgSelectConfigurationPredicate => "cfg.cfg_select.syntax"
  | .Crate => "crate.syntax"
  | .Expression => "expr.syntax"
  | .ExpressionWithoutBlock => "expr.syntax"
  | .ExpressionWithoutBlockNoAttrs => "expr.syntax"
  | .ExpressionWithBlock => "expr.syntax"
  | .ExpressionWithBlockNoAttrs => "expr.syntax"
  | .ArrayExpression => "expr.array.syntax"
  | .ArrayElements => "expr.array.syntax"
  | .IndexExpression => "expr.array.index.syntax"
  | .AwaitExpression => "expr.await.syntax"
  | .BlockExpression => "expr.block.syntax"
  | .BlockExpressionNoInnerAttributes => "expr.block.syntax"
  | .Statements => "expr.block.syntax"
  | .AsyncBlockExpression => "expr.block.async.syntax"
  | .ConstBlockExpression => "expr.block.const.syntax"
  | .UnsafeBlockExpression => "expr.block.unsafe.syntax"
  | .CallExpression => "expr.call.syntax"
  | .CallParams => "expr.call.syntax"
  | .ClosureExpression => "expr.closure.syntax"
  | .ClosureParameters => "expr.closure.syntax"
  | .ClosureParam => "expr.closure.syntax"
  | .FieldExpression => "expr.field.syntax"
  | .GroupedExpression => "expr.paren.syntax"
  | .IfExpression => "expr.if.syntax"
  | .Conditions => "expr.if.syntax"
  | .LetChain => "expr.if.syntax"
  | .LetChainCondition => "expr.if.syntax"
  | .ExcludedConditions => "expr.if.syntax"
  | .LiteralExpression => "expr.literal.syntax"
  | .LoopExpression => "expr.loop.syntax"
  | .InfiniteLoopExpression => "expr.loop.infinite.syntax"
  | .PredicateLoopExpression => "expr.loop.while.syntax"
  | .IteratorLoopExpression => "expr.loop.for.syntax"
  | .LoopLabel => "expr.loop.label.syntax"
  | .BreakExpression => "expr.loop.break.syntax"
  | .LabelBlockExpression => "expr.loop.block-labels.syntax"
  | .ContinueExpression => "expr.loop.continue.syntax"
  | .MatchExpression => "expr.match.syntax"
  | .Scrutinee => "expr.match.syntax"
  | .MatchArms => "expr.match.syntax"
  | .MatchArm => "expr.match.syntax"
  | .MatchArmGuard => "expr.match.syntax"
  | .MatchConditions => "expr.match.syntax"
  | .MatchGuardChain => "expr.match.syntax"
  | .MatchGuardCondition => "expr.match.syntax"
  | .MatchGuardScrutinee => "expr.match.syntax"
  | .ExcludedMatchConditions => "expr.match.syntax"
  | .MethodCallExpression => "expr.method.syntax"
  | .OperatorExpression => "expr.operator.syntax"
  | .BorrowExpression => "expr.operator.borrow.syntax"
  | .DereferenceExpression => "expr.deref.syntax"
  | .TryPropagationExpression => "expr.try.syntax"
  | .NegationExpression => "expr.negate.syntax"
  | .ArithmeticOrLogicalExpression => "expr.arith-logic.syntax"
  | .ComparisonExpression => "expr.cmp.syntax"
  | .LazyBooleanExpression => "expr.bool-logic.syntax"
  | .TypeCastExpression => "expr.as.syntax"
  | .AssignmentExpression => "expr.assign.syntax"
  | .CompoundAssignmentExpression => "expr.compound-assign.syntax"
  | .PathExpression => "expr.path.syntax"
  | .RangeExpression => "expr.range.syntax"
  | .RangeExpr => "expr.range.syntax"
  | .RangeFromExpr => "expr.range.syntax"
  | .RangeToExpr => "expr.range.syntax"
  | .RangeFullExpr => "expr.range.syntax"
  | .RangeInclusiveExpr => "expr.range.syntax"
  | .RangeToInclusiveExpr => "expr.range.syntax"
  | .ReturnExpression => "expr.return.syntax"
  | .StructExpression => "expr.struct.syntax"
  | .StructExprFields => "expr.struct.syntax"
  | .StructExprField => "expr.struct.syntax"
  | .StructBase => "expr.struct.syntax"
  | .TupleExpression => "expr.tuple.syntax"
  | .TupleElements => "expr.tuple.syntax"
  | .TupleIndexingExpression => "expr.tuple-index.syntax"
  | .UnderscoreExpression => "expr.placeholder.syntax"
  | .IDENTIFIER_OR_KEYWORD => "ident.syntax"
  | .XID_Start => "ident.syntax"
  | .XID_Continue => "ident.syntax"
  | .RAW_IDENTIFIER => "ident.syntax"
  | .NON_KEYWORD_IDENTIFIER => "ident.syntax"
  | .IDENTIFIER => "ident.syntax"
  | .RESERVED_RAW_IDENTIFIER => "ident.syntax"
  | .AsmArgs => "asm.syntax"
  | .FormatString => "asm.syntax"
  | .AsmAttrFormatString => "asm.syntax"
  | .AsmOperand => "asm.syntax"
  | .AsmAttrOperand => "asm.syntax"
  | .ClobberAbi => "asm.syntax"
  | .AsmOptions => "asm.syntax"
  | .AsmOption => "asm.syntax"
  | .RegOperand => "asm.syntax"
  | .ParamName => "asm.syntax"
  | .DualDirSpecExpression => "asm.syntax"
  | .RegSpec => "asm.syntax"
  | .RegisterClass => "asm.syntax"
  | .ExplicitRegister => "asm.syntax"
  | .DirSpec => "asm.syntax"
  | .DualDirSpec => "asm.syntax"
  | .CHAR => "input.syntax"
  | .ASCII => "input.syntax"
  | .NUL => "input.syntax"
  | .EOF => "input.syntax"
  | .Item => "items.syntax"
  | .VisItem => "items.syntax"
  | .MacroItem => "items.syntax"
  | .AssociatedItem => "items.associated.syntax"
  | .ConstantItem => "items.const.syntax"
  | .Enumeration => "items.enum.syntax"
  | .EnumVariants => "items.enum.syntax"
  | .EnumVariant => "items.enum.syntax"
  | .EnumVariantTuple => "items.enum.syntax"
  | .EnumVariantStruct => "items.enum.syntax"
  | .EnumVariantDiscriminant => "items.enum.syntax"
  | .ExternCrate => "items.extern-crate.syntax"
  | .CrateRef => "items.extern-crate.syntax"
  | .AsClause => "items.extern-crate.syntax"
  | .ExternBlock => "items.extern.syntax"
  | .ExternalItem => "items.extern.syntax"
  | .Function => "items.fn.syntax"
  | .FunctionQualifiers => "items.fn.syntax"
  | .ItemSafety => "items.fn.syntax"
  | .Abi => "items.fn.syntax"
  | .FunctionParameters => "items.fn.syntax"
  | .SelfParam => "items.fn.syntax"
  | .ShorthandSelf => "items.fn.syntax"
  | .TypedSelf => "items.fn.syntax"
  | .FunctionParam => "items.fn.syntax"
  | .FunctionParamPattern => "items.fn.syntax"
  | .FunctionReturnType => "items.fn.syntax"
  | .GenericParams => "items.generics.syntax"
  | .GenericParam => "items.generics.syntax"
  | .LifetimeParam => "items.generics.syntax"
  | .TypeParam => "items.generics.syntax"
  | .ConstParam => "items.generics.syntax"
  | .WhereClause => "items.generics.where.syntax"
  | .WhereClauseItem => "items.generics.where.syntax"
  | .LifetimeWhereClauseItem => "items.generics.where.syntax"
  | .TypeBoundWhereClauseItem => "items.generics.where.syntax"
  | .Implementation => "items.impl.syntax"
  | .InherentImpl => "items.impl.syntax"
  | .TraitImpl => "items.impl.syntax"
  | .Module => "items.mod.syntax"
  | .StaticItem => "items.static.syntax"
  | .Struct => "items.struct.syntax"
  | .StructStruct => "items.struct.syntax"
  | .TupleStruct => "items.struct.syntax"
  | .StructFields => "items.struct.syntax"
  | .StructField => "items.struct.syntax"
  | .TupleFields => "items.struct.syntax"
  | .TupleField => "items.struct.syntax"
  | .Trait => "items.traits.syntax"
  | .TypeAlias => "items.type.syntax"
  | .Union => "items.union.syntax"
  | .UseDeclaration => "items.use.syntax"
  | .UseTree => "items.use.syntax"
  | .STRICT_KEYWORDS => "lex.keywords.strict.syntax"
  | .RESERVED_KEYWORDS => "lex.keywords.reserved.syntax"
  | .WEAK_KEYWORDS => "lex.keywords.weak.syntax"
  | .MacroRulesDefinition => "macro.decl.syntax"
  | .MacroRulesDef => "macro.decl.syntax"
  | .MacroRules => "macro.decl.syntax"
  | .MacroRule => "macro.decl.syntax"
  | .MacroMatcher => "macro.decl.syntax"
  | .MacroMatch => "macro.decl.syntax"
  | .MacroFragSpec => "macro.decl.syntax"
  | .MacroRepSep => "macro.decl.syntax"
  | .MacroRepOp => "macro.decl.syntax"
  | .MacroTranscriber => "macro.decl.syntax"
  | .MacroInvocation => "macro.invocation.syntax"
  | .DelimTokenTree => "macro.invocation.syntax"
  | .TokenTree => "macro.invocation.syntax"
  | .MacroInvocationSemi => "macro.invocation.syntax"
  | .SimplePath => "paths.simple.syntax"
  | .SimplePathSegment => "paths.simple.syntax"
  | .PathInExpression => "paths.expr.syntax"
  | .PathExprSegment => "paths.expr.syntax"
  | .PathIdentSegment => "paths.expr.syntax"
  | .GenericArgs => "paths.expr.syntax"
  | .GenericArgList => "paths.expr.syntax"
  | .TypeList => "paths.expr.syntax"
  | .GenericArg => "paths.expr.syntax"
  | .GenericArgsConst => "paths.expr.syntax"
  | .GenericArgsBinding => "paths.expr.syntax"
  | .GenericArgsBounds => "paths.expr.syntax"
  | .QualifiedPathInExpression => "paths.qualified.syntax"
  | .QualifiedPathType => "paths.qualified.syntax"
  | .QualifiedPathInType => "paths.qualified.syntax"
  | .TypePath => "paths.type.syntax"
  | .TypePathSegment => "paths.type.syntax"
  | .Pattern => "patterns.syntax"
  | .PatternNoTopAlt => "patterns.syntax"
  | .PatternWithoutModernRange => "patterns.syntax"
  | .LiteralPattern => "patterns.literal.syntax"
  | .IdentifierPattern => "patterns.ident.syntax"
  | .WildcardPattern => "patterns.wildcard.syntax"
  | .RestPattern => "patterns.rest.syntax"
  | .ModernRangePattern => "patterns.range.syntax"
  | .RangeExclusivePattern => "patterns.range.syntax"
  | .RangeInclusivePattern => "patterns.range.syntax"
  | .RangeFromPattern => "patterns.range.syntax"
  | .RangeToExclusivePattern => "patterns.range.syntax"
  | .RangeToInclusivePattern => "patterns.range.syntax"
  | .ObsoleteRangePattern => "patterns.range.syntax"
  | .RangePatternBound => "patterns.range.syntax"
  | .ReferencePattern => "patterns.ref.syntax"
  | .StructPattern => "patterns.struct.syntax"
  | .StructPatternElements => "patterns.struct.syntax"
  | .StructPatternFields => "patterns.struct.syntax"
  | .StructPatternField => "patterns.struct.syntax"
  | .StructPatternEtCetera => "patterns.struct.syntax"
  | .TupleStructPattern => "patterns.tuple-struct.syntax"
  | .TupleStructItems => "patterns.tuple-struct.syntax"
  | .TuplePattern => "patterns.tuple.syntax"
  | .TuplePatternItems => "patterns.tuple.syntax"
  | .GroupedPattern => "patterns.paren.syntax"
  | .SlicePattern => "patterns.slice.syntax"
  | .SlicePatternItems => "patterns.slice.syntax"
  | .PathPattern => "patterns.path.syntax"
  | .ProcMacroDeriveAttribute => "macro.proc.derive.syntax"
  | .DeriveMacroName => "macro.proc.derive.syntax"
  | .DeriveMacroAttributes => "macro.proc.derive.syntax"
  | .SHEBANG => "shebang.syntax"
  | .SHEBANG_BLOCK_COMMENT => "shebang.syntax"
  | .SHEBANG_NESTED_BLOCK_COMMENT => "shebang.syntax"
  | .Statement => "statement.syntax"
  | .LetStatement => "statement.let.syntax"
  | .ExpressionStatement => "statement.expr.syntax"
  | .Token => "lex.token.syntax"
  | .SUFFIX => "lex.token.literal.suffix.syntax"
  | .CHAR_LITERAL => "lex.token.literal.char.syntax"
  | .QUOTE_ESCAPE => "lex.token.literal.char.syntax"
  | .ASCII_ESCAPE => "lex.token.literal.char.syntax"
  | .UNICODE_ESCAPE => "lex.token.literal.char.syntax"
  | .STRING_LITERAL => "lex.token.literal.str.syntax"
  | .STRING_CONTINUE => "lex.token.literal.str.syntax"
  | .RAW_STRING_LITERAL => "lex.token.literal.str-raw.syntax"
  | .RAW_STRING_CONTENT => "lex.token.literal.str-raw.syntax"
  | .RAW_STRING_CONTENT_HASHED => "lex.token.literal.str-raw.syntax"
  | .BYTE_LITERAL => "lex.token.byte.syntax"
  | .ASCII_FOR_CHAR => "lex.token.byte.syntax"
  | .BYTE_ESCAPE => "lex.token.byte.syntax"
  | .BYTE_STRING_LITERAL => "lex.token.str-byte.syntax"
  | .ASCII_FOR_STRING => "lex.token.str-byte.syntax"
  | .RAW_BYTE_STRING_LITERAL => "lex.token.str-byte-raw.syntax"
  | .RAW_BYTE_STRING_CONTENT => "lex.token.str-byte-raw.syntax"
  | .RAW_BYTE_STRING_CONTENT_HASHED => "lex.token.str-byte-raw.syntax"
  | .ASCII_FOR_RAW => "lex.token.str-byte-raw.syntax"
  | .C_STRING_LITERAL => "lex.token.str-c.syntax"
  | .RAW_C_STRING_LITERAL => "lex.token.str-c-raw.syntax"
  | .RAW_C_STRING_CONTENT => "lex.token.str-c-raw.syntax"
  | .RAW_C_STRING_CONTENT_HASHED => "lex.token.str-c-raw.syntax"
  | .INTEGER_LITERAL => "lex.token.literal.int.syntax"
  | .DEC_LITERAL => "lex.token.literal.int.syntax"
  | .BIN_LITERAL => "lex.token.literal.int.syntax"
  | .OCT_LITERAL => "lex.token.literal.int.syntax"
  | .HEX_LITERAL => "lex.token.literal.int.syntax"
  | .BIN_DIGIT => "lex.token.literal.int.syntax"
  | .OCT_DIGIT => "lex.token.literal.int.syntax"
  | .DEC_DIGIT => "lex.token.literal.int.syntax"
  | .HEX_DIGIT => "lex.token.literal.int.syntax"
  | .RESERVED_FLOAT => "lex.token.literal.int.syntax"
  | .TUPLE_INDEX => "lex.token.literal.int.tuple-field.syntax"
  | .FLOAT_LITERAL => "lex.token.literal.float.syntax"
  | .FLOAT_EXPONENT => "lex.token.literal.float.syntax"
  | .LIFETIME_TOKEN => "lex.token.life.syntax"
  | .LIFETIME_OR_LABEL => "lex.token.life.syntax"
  | .RAW_LIFETIME => "lex.token.life.syntax"
  | .RESERVED_RAW_LIFETIME => "lex.token.life.syntax"
  | .PUNCTUATION => "lex.token.punct.syntax"
  | .RESERVED_TOKEN => "lex.token.reserved.syntax"
  | .RESERVED_TOKEN_DOUBLE_QUOTE => "lex.token.reserved-prefix.syntax"
  | .RESERVED_TOKEN_SINGLE_QUOTE => "lex.token.reserved-prefix.syntax"
  | .RESERVED_TOKEN_POUND => "lex.token.reserved-prefix.syntax"
  | .RESERVED_TOKEN_LIFETIME => "lex.token.reserved-prefix.syntax"
  | .RESERVED_GUARDED_STRING_LITERAL => "lex.token.reserved-guards.syntax"
  | .RESERVED_POUNDS => "lex.token.reserved-guards.syntax"
  | .Bounds => "bound.syntax"
  | .Bound => "bound.syntax"
  | .TraitBound => "bound.syntax"
  | .LifetimeBounds => "bound.syntax"
  | .Lifetime => "bound.syntax"
  | .UseBound => "bound.syntax"
  | .UseBoundGenericArgs => "bound.syntax"
  | .UseBoundGenericArg => "bound.syntax"
  | .ForLifetimes => "bound.higher-ranked.syntax"
  | .«Type» => "type.name.syntax"
  | .TypeNoBounds => "type.name.syntax"
  | .ParenthesizedType => "type.name.parenthesized.syntax"
  | .ArrayType => "type.array.syntax"
  | .BareFunctionType => "type.fn-pointer.syntax"
  | .FunctionTypeQualifiers => "type.fn-pointer.syntax"
  | .BareFunctionReturnType => "type.fn-pointer.syntax"
  | .FunctionParametersMaybeNamedVariadic => "type.fn-pointer.syntax"
  | .MaybeNamedFunctionParameters => "type.fn-pointer.syntax"
  | .MaybeNamedParam => "type.fn-pointer.syntax"
  | .MaybeNamedFunctionParametersVariadic => "type.fn-pointer.syntax"
  | .ImplTraitType => "type.impl-trait.syntax"
  | .ImplTraitTypeOneBound => "type.impl-trait.syntax"
  | .InferredType => "type.inferred.syntax"
  | .NeverType => "type.never.syntax"
  | .ReferenceType => "type.pointer.reference.syntax"
  | .RawPointerType => "type.pointer.raw.syntax"
  | .SliceType => "type.slice.syntax"
  | .TraitObjectType => "type.trait-object.syntax"
  | .TraitObjectTypeOneBound => "type.trait-object.syntax"
  | .TupleType => "type.tuple.syntax"
  | .Visibility => "vis.syntax"
  | .WHITESPACE => "whitespace.syntax"
  | .TAB => "whitespace.syntax"
  | .LF => "whitespace.syntax"
  | .CR => "whitespace.syntax"
  | .SP => "whitespace.syntax"
  | .BoundConstness => ""
  | .BuiltinSyntax => ""
  | .Defaultness => ""
  | .ImplRestriction => ""
  | .MacroDefinition => ""
  | .TraitAlias => ""
  | .TryBlockExpression => ""

end Rust.Grammar.Reference
