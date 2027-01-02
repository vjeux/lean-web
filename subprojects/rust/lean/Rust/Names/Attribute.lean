import Rust.Macro.Transcribe
import Rust.Macro.Tokens
import Rust.Profile

/-!
# Attributes, and what is compiled only under a condition (attributes, cfg)

"An attribute is a general, free-form metadatum that is interpreted according to name, convention, language, and compiler version." (attributes.intro)
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax

/-- What stands behind the path of an attribute: "an optional delimited token tree whose interpretation is defined by the attribute", or "an equals sign (`=`) followed by an expression"
(attributes.input). -/
inductive Input where
  | none
  | list (words : List Word)
  | value (expression : Node)
  /-- The literal that a macro behind the equals sign has given, with its characters if it's a string: "expressions in meta items must macro-expand to literal expressions" (attributes.meta.literal-expr). -/
  | expanded (text : Option String)
  deriving Inhabited

structure Attribute where
  /-- "Inner attributes apply to the form that the attribute is declared within. Outer attributes apply to the form that follows the attribute." (attributes.inner, attributes.outer) -/
  isInner : Bool := false
  /-- "To assert these have been, the attribute is wrapped in `unsafe(..)`" (attributes.safety). -/
  isUnsafe : Bool := false
  path : List Ident
  input : Input := .none
  /-- Whether a list stands in `[…]` or `{…}`, which no built-in attribute has (attributes.meta.syntax). -/
  hasOtherBrackets : Bool := false
  /-- Whether it's a documentation comment, which is "equivalent to writing `#[doc="..."]`" (comments.doc.attributes), but on a parameter isn't (`docs/spec-issues/rust-attributes-of-parameters.md`). -/
  isComment : Bool := false
  /-- Whether the path begins with `::`. -/
  isGlobal : Bool := false
  /-- Whether the path was followed to the macro of the library whose name it has now: `derive`, `test` or `global_allocator`. -/
  isFound : Bool := false
  /-- Whether it's a helper attribute of a derive macro: "These attributes are inert." (macro.proc.derive.attributes.intro/2) "While their purpose is to be used by the macro that declared them, they can be seen by any
  macro" (macro.proc.derive.attributes.intro/3), for they stay with the item. Among the kinds of attributes these are "Derive macro helper attributes" (attributes.kind/4), and of names "Derive macro helpers"
  (names.namespaces.kinds/32). "Derive helper attributes are valid within an item without being explicitly imported." (names.implicit.derive-helpers/1) -/
  isHelper : Bool := false
  /-- Its `Attr`, which a procedural macro gets as it stands there. -/
  attr : Option Node := none
  offset : Nat := 0
  deriving Inhabited

/-- A path of names, and whether it begins with `::`. -/
structure Path where
  isGlobal : Bool := false
  names : List Ident
  deriving Inhabited, BEq

def Path.show (path : Path) : String := (if path.isGlobal then "::" else "") ++ "::".intercalate (path.names.map (·.name))

mutual
/-- The names of a path of any kind, without its generic arguments. What a macro has matched as a path or as a type stands there as a whole. -/
def namesOfPath : Node → List Ident
  | .leaf (.fragment _ tree) => namesOfPath tree
  | .leaf word => match word.ident? with
    | some name => [name]
    | none => []
  | .node .GenericArgs _ => []
  | .node _ parts => namesOfPaths parts

def namesOfPaths : List Node → List Ident
  | [] => []
  | part :: parts => namesOfPath part ++ namesOfPaths parts
end

/-- Whether a path begins with `::`. -/
def isGlobalPath (tree : Node) : Bool := (tree.leaves.head?).any fun word => match word with
  | .fragment _ inside => (inside.leaves.head?).any (·.hasText "::")
  | own => own.hasText "::"

def pathOf (tree : Node) : Path := { isGlobal := isGlobalPath tree, names := namesOfPath tree }

/-- The contents of an `Attr`. -/
def attrOf (isInner : Bool) (attr : Node) : Attribute :=
  let attr := match attr with
    | .node .Attr [.leaf (.fragment _ tree)] => tree
    | own => own
  let input := match part? .AttrInput attr with
    | some (.node _ [tokens]) => .list (insideBrackets tokens)
    | some (.node _ [_, expression]) => .value expression
    | _ => .none
  let path := ((part? .SimplePath attr).map pathOf).getD { names := [] }
  let hasOtherBrackets := match part? .AttrInput attr with
    | some (.node _ [tokens]) => !(tokens.leaves.head?).any (·.hasText "(")
    | _ => false
  /- All that stands for a comment has its place. -/
  let isComment := match part? .AttrInput attr with
    | some (.node _ [_, expression]) => (path.names.head?).any fun name => name.name == "doc" && name.offset == offsetOf expression
    | _ => false
  { isInner, isUnsafe := hasSign "unsafe" attr, path := path.names, input, hasOtherBrackets, isComment, isGlobal := path.isGlobal, attr := some attr, offset := offsetOf attr }

/-- An `InnerAttribute` or an `OuterAttribute`. -/
def attributeOf (tree : Node) : Attribute :=
  attrOf (isA .InnerAttribute tree) ((part? .Attr tree).getD tree)

/-- The name of an attribute that is called by a single one. -/
def Attribute.name? (own : Attribute) : Option String :=
  match own.path, own.isGlobal with
  | [name], false => some name.name
  | _, _ => none

def Attribute.is (own : Attribute) (name : String) : Bool := own.name? == some name

mutual
/-- The words of a tree with those of what macros have matched as a whole. -/
def flatten : Node → List Word
  | .leaf (.fragment _ tree) => flatten tree
  | .leaf word => [word]
  | .node _ parts => flattenAll parts

def flattenAll : List Node → List Word
  | [] => []
  | part :: parts => flatten part ++ flattenAll parts
end

/-- A word in an attribute, or the words of what a macro has matched as a whole there, which an attribute reads again: of a meta item, of a path, also as a type, and of a literal. Where `isPredicate` says that
it's in a configuration predicate, of any expression (`docs/spec-issues/rust-fragments-that-are-passed-on.md`). -/
def metaWords (isPredicate : Bool) (word : Word) : List Word :=
  match word with
  | .fragment is tree =>
    let isExpression := is == .Expression || is == .LiteralExpression
    if [Name.Attr, .SimplePath, .TypePath].contains is || (is == .«Type» && (below? .TypePath tree).isSome) || (isExpression && (isPredicate || isLiteral tree)) then flatten tree else [word]
  | own => [own]

/-- How many words stand in front of the first comma that is in no brackets. -/
def beforeComma : (most : Nat) → List Word → Nat
  | 0, _ | _, [] => 0
  | most + 1, word :: rest =>
    if word.hasText "," then 0
    else
      let length := Macro.treeLength 0 (word :: rest)
      length + beforeComma most ((word :: rest).drop length)

/-- The string behind the equals sign, as in `path = "a.rs"` (MetaNameValueStr). -/
def Attribute.text? (own : Attribute) : Option String :=
  match own.input with
  | .value tree => match flatten tree with
    | [.token token _ _] => match token.literal? with
      | .ok (some (.string text)) => some text
      | _ => none
    | _ => none
  | .expanded text => text
  | _ => none

/-- The attributes that stand in front of a form, or inside of it. -/
def attributesOf (tree : Node) : List Attribute := (partsOf tree).filterMap fun part =>
  if isA .OuterAttribute part || isA .InnerAttribute part then some (attributeOf part) else none

mutual
/-- The attributes of a tree and of all that is in it, but for what a macro is given. -/
def attributesBelow : Node → List Attribute
  | .leaf _ => []
  | .node n parts => if n == .OuterAttribute || n == .InnerAttribute then [attributeOf (.node n parts)] else attributesBelowAll parts

def attributesBelowAll : List Node → List Attribute
  | [] => []
  | part :: parts => attributesBelow part ++ attributesBelowAll parts
end

/-- "Each form of conditional compilation takes a configuration predicate that evaluates to true or false." (cfg.predicate) -/
inductive Predicate where
  | option (name : String) (value : Option String)
  | all (these : List Predicate)
  | any (these : List Predicate)
  | not (this : Predicate)
  | literal (value : Bool)
  deriving Inhabited, Repr

/-- The characters of a string literal. -/
def stringOf? (word : Word) : Option String :=
  match word with
  | .token token _ _ => match token.literal? with
    | .ok (some (.string text)) => if token.suffix.isEmpty then some text else none
    | _ => none
  | .fragment _ tree => match below? .LiteralExpression tree with
    | some (.node _ [.leaf (.token token _ _)]) => match token.literal? with
      | .ok (some (.string text)) => some text
      | _ => none
    | _ => none

mutual
/-- A `ConfigurationPredicate`. -/
def predicateOf : Node → List Predicate
  | .leaf word => if word.hasText "true" then [.literal true] else if word.hasText "false" then [.literal false] else []
  | .node .ConfigurationOption parts =>
    match ident? (.node .ConfigurationOption parts) with
    | some name => [.option name.name (parts.findSome? fun part => (wordOf? part).bind stringOf?)]
    | none => []
  | .node .ConfigurationAll parts => [.all (predicatesOf parts)]
  | .node .ConfigurationAny parts => [.any (predicatesOf parts)]
  | .node .ConfigurationNot parts => match predicatesOf parts with
    | [own] => [.not own]
    | _ => []
  | .node _ parts => predicatesOf parts

def predicatesOf : List Node → List Predicate
  | [] => []
  | part :: parts => predicateOf part ++ predicatesOf parts
end

mutual
/-- "The predicate is true if the option is set, and false if it is unset." "It is true if all of the given predicates are true, or if the list is empty." "It is true if at least one of the given
predicates is true. If there are no predicates, it is false." "It is true if its predicate is false and false if its predicate is true." (cfg.predicate-option, cfg.predicate-all,
cfg.predicate-any, cfg.predicate-not) -/
def Predicate.holds (options : List Option') : Predicate → Bool
  | .option name value => options.contains (name, value)
  | .all these => allHold options these
  | .any these => anyHolds options these
  | .not this => !this.holds options
  | .literal value => value

def allHold (options : List Option') : List Predicate → Bool
  | [] => true
  | one :: rest => one.holds options && allHold options rest

def anyHolds (options : List Option') : List Predicate → Bool
  | [] => false
  | one :: rest => one.holds options || anyHolds options rest
end

section
variable (grammar : Ready.Grammar) (options : List Option')

/-- The words of an attribute again, as its own production reads it: `cfg (unix)`. The first ones in its brackets can be a configuration predicate. -/
def Attribute.words (own : Attribute) (predicate : Nat := 0) : List Word :=
  let token (text : String) : Word := grammar.classes.word { is := if text.length == 1 then .PUNCTUATION else .IDENTIFIER_OR_KEYWORD, body := text, offset := own.offset }
  let name := (own.path.head?.map (·.name)).getD ""
  match own.input with
  | .list words => token name :: token "(" :: (words.take predicate).flatMap (metaWords true) ++ (words.drop predicate).flatMap (metaWords false) ++ [token ")"]
  | _ => [token name]

/-- The same without a comma behind the last thing in the list: one is taken everywhere (`docs/spec-issues/rust-inputs-of-attributes.md`). -/
def Attribute.withoutComma (own : Attribute) : Attribute :=
  match own.input with
  | .list words => if 1 < words.length && (words.getLast?).any (·.hasText ",") then { own with input := .list words.dropLast } else own
  | _ => own

/-- `cfg` and `cfg_attr` have parentheses (cfg.attr.syntax, cfg.cfg_attr.syntax), and neither is among those of which "the following attributes are unsafe" (attributes.safety). -/
def Attribute.wrongForm? (own : Attribute) (syntaxRule : String) : Option String :=
  if own.isUnsafe then some "attributes.safety" else if own.hasOtherBrackets then some syntaxRule else none

/-- Whether the predicate of a `cfg` holds. -/
def Attribute.cfg? (own : Attribute) : Checked Bool := do
  if let some rule := own.wrongForm? "cfg.attr.syntax" then .refuse rule ⟨0, own.offset⟩
  let length := match own.input with
    | .list words => words.length
    | _ => 0
  match read grammar .CfgAttribute (own.withoutComma.words grammar length).toArray with
  | .ok tree => match (part? .ConfigurationPredicate tree).map predicateOf with
    | some [predicate] => .ok (predicate.holds options)
    | _ => .refuse "cfg.attr.syntax" ⟨0, own.offset⟩
  | .error _ => .refuse "cfg.attr.syntax" ⟨0, own.offset⟩

/-- "When the configuration predicate is true, `cfg_attr` expands out to the attributes listed after the predicate." (cfg.cfg_attr.behavior) -/
def Attribute.expanded (own : Attribute) : Checked (List Attribute) := do
  if let some rule := own.wrongForm? "cfg.cfg_attr.syntax" then .refuse rule ⟨0, own.offset⟩
  let length := match own.input with
    | .list words => beforeComma words.length words
    | _ => 0
  match read grammar .CfgAttrAttribute (own.words grammar length).toArray with
  | .ok tree =>
    match (part? .ConfigurationPredicate tree).map predicateOf with
    | some [predicate] =>
      if !predicate.holds options then return []
      let inside := (((part? .CfgAttrs tree).map (partsNamed .Attr)).getD []).map (attrOf own.isInner)
      /- "The `crate_type` and `crate_name` attributes cannot be used with `cfg_attr`." (cfg.cfg_attr.attr-restriction) -/
      if inside.any fun one => one.is "crate_type" || one.is "crate_name" then .refuse "cfg.cfg_attr.attr-restriction" ⟨0, own.offset⟩
      return inside
    | _ => .refuse "cfg.cfg_attr.syntax" ⟨0, own.offset⟩
  | .error _ => .refuse "cfg.cfg_attr.syntax" ⟨0, own.offset⟩

/-- The words that an attribute has in a file, which a procedural macro gets with the item that it's on. -/
def Attribute.wordsInFile (own : Attribute) : List Word :=
  let sign (text : String) : Word := grammar.classes.word { is := .PUNCTUATION, body := text, offset := own.offset }
  match own.attr with
  | some attr => [sign "#"] ++ (if own.isInner then [sign "!"] else []) ++ [sign "["] ++ attr.leaves ++ [sign "]"]
  | none => []

/-- "The first `TokenStream` parameter is the delimited token tree following the attribute's name but not including the outer delimiters. If the applied attribute contains only the attribute name or the
attribute name followed by empty delimiters, the `TokenStream` is empty." (macro.proc.attribute.behavior) "The first function parameter of the macro implementation function captures the token stream produced from the
`DelimitedTokenTree` of the invoking attribute, excluding outer `Delimiters`. If no `DelimitedTokenTree` is provided, then the token stream is considered empty." (macros.fls_fku5beu3mr4c/1, 2; macros.fls_tjn92evtlflq/1, 2
and 3) -/
def Attribute.inputOfMacro (own : Attribute) : List Word :=
  match own.input with
  | .list words => words
  | _ => []

/-- The attributes of a form after `cfg_attr`, or nothing if a `cfg` is false: "If any predicate is false, the form is removed from the source code." (cfg.attr.effect) "If the predicates are
true, the form is rewritten to not have the `cfg` attributes on it." They are taken one after the other, so that nobody looks at what stands behind a `cfg` that is false, and "the `cfg_attr` can
expand to another `cfg_attr`" (cfg.cfg_attr.attribute-list). -/
def active (all : List Attribute) : Checked (Option (List Attribute)) := go (2 ^ 40) all []
where
  go : (most : Nat) → List Attribute → (kept : List Attribute) → Checked (Option (List Attribute))
    | 0, _, kept | _, [], kept => .ok (some kept.reverse)
    | most + 1, own :: rest, kept => do
      if own.is "cfg_attr" then go most ((← own.expanded grammar options) ++ rest) kept
      else if own.is "cfg" then
        if ← own.cfg? grammar options then go most rest kept else return none
      else go most rest (own :: kept)

/-- The heads of items: parameters, generic parameters and fields, which are gone before anybody looks at them when a `cfg` is false. The attributes of those that are left stay. -/
def isOfHead (tree : Node) : Bool := [Name.FunctionParam, .SelfParam, .GenericParam, .StructField, .TupleField, .EnumVariant].any (isA · tree)

mutual
/-- An item without the parts of its head that aren't compiled: "if any predicate is false, the form is removed from the source code" (cfg.attr.effect). The items and bodies in it are looked at on their
own. -/
def pruned : Node → Checked Node
  | .leaf word => .ok (.leaf word)
  | .node n parts => do return .node n (← prunedAll parts)

def prunedAll : List Node → Checked (List Node)
  | [] => .ok []
  | part :: parts => do
    let rest ← prunedAll parts
    if isOfHead part && !(attributesOf part).isEmpty && (← active grammar options (attributesOf part)).isNone then return rest
    if [Name.Item, .AssociatedItem, .ExternalItem, .BlockExpression, .OuterAttribute, .InnerAttribute].any (isA · part) then return part :: rest
    return (← pruned part) :: rest
end

mutual
/-- The words of a tree as far as it's compiled: "If the predicates are true, the form is rewritten to not have the `cfg` attributes on it" (cfg.attr.effect), and if not, it's gone. -/
def configured : Node → Checked (List Word)
  | .leaf word => .ok [word]
  | .node n parts => do
    let own := attributesOf (.node n parts)
    if !own.isEmpty && (← active grammar options own).isNone then return []
    configuredAll false parts

/-- `isGone` says that the part in front isn't compiled, and then the comma behind it isn't either. -/
def configuredAll (isGone : Bool) : List Node → Checked (List Word)
  | [] => .ok []
  | part :: parts => do
    if isGone && (wordOf? part).any (·.hasText ",") then return ← configuredAll false parts
    let own ← if isA .OuterAttribute part || isA .InnerAttribute part then
        return ((← active grammar options [attributeOf part]).getD []).flatMap (·.wordsInFile grammar) ++ (← configuredAll false parts)
      else configured part
    return own ++ (← configuredAll (own.isEmpty && !(attributesOf part).isEmpty) parts)
end

/-- The attributes of a crate, and whether its contents are compiled. "When a crate-level `cfg` has a false predicate, the crate itself still exists. Any crate attributes preceding the `cfg` are kept,
and any crate attributes following the `cfg` are removed as well as removing all of the following crate contents." (cfg.attr.crate-level-attrs) -/
def activeInCrate (all : List Attribute) : Checked (List Attribute × Bool) := go (2 ^ 40) all []
where
  go : (most : Nat) → List Attribute → (kept : List Attribute) → Checked (List Attribute × Bool)
    | 0, _, kept | _, [], kept => .ok (kept.reverse, true)
    | most + 1, own :: rest, kept => do
      if own.is "cfg_attr" then go most ((← own.expanded grammar options) ++ rest) kept
      else if own.is "cfg" then
        if ← own.cfg? grammar options then go most rest kept else return (kept.reverse, false)
      else go most rest (own :: kept)
end

end Rust.Names
