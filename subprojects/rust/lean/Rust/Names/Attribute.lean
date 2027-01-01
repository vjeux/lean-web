import Rust.Macro.Transcribe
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
  deriving Inhabited

structure Attribute where
  /-- "Inner attributes apply to the form that the attribute is declared within. Outer attributes apply to the form that follows the attribute." (attributes.inner, attributes.outer) -/
  isInner : Bool := false
  /-- "To assert these have been, the attribute is wrapped in `unsafe(..)`" (attributes.safety). -/
  isUnsafe : Bool := false
  path : List Ident
  input : Input := .none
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
  { isInner, isUnsafe := hasSign "unsafe" attr, path := path.names, input, offset := offsetOf attr }

/-- An `InnerAttribute` or an `OuterAttribute`. -/
def attributeOf (tree : Node) : Attribute :=
  attrOf (isA .InnerAttribute tree) ((part? .Attr tree).getD tree)

/-- The name of an attribute that is called by a single one. -/
def Attribute.name? (own : Attribute) : Option String :=
  match own.path with
  | [name] => some name.name
  | _ => none

def Attribute.is (own : Attribute) (name : String) : Bool := own.name? == some name

/-- The string behind the equals sign, as in `path = "a.rs"` (MetaNameValueStr). -/
def Attribute.text? (own : Attribute) : Option String :=
  match own.input with
  | .value tree => match below? .LiteralExpression tree with
    | some (.node _ [.leaf (.token token _ _)]) => match token.literal? with
      | .ok (some (.string text)) => some text
      | _ => none
    | _ => none
  | _ => none

/-- The attributes that stand in front of a form, or inside of it. -/
def attributesOf (tree : Node) : List Attribute := (partsOf tree).filterMap fun part =>
  if isA .OuterAttribute part || isA .InnerAttribute part then some (attributeOf part) else none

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

mutual
/-- The words of a tree with those of what macros have matched as a whole: an attribute reads them again, so that `cfg($x)` takes a `meta`, a `path` or an `expr`
(`docs/spec-issues/rust-fragments-that-are-passed-on.md`). -/
def flatten : Node → List Word
  | .leaf (.fragment _ tree) => flatten tree
  | .leaf word => [word]
  | .node _ parts => flattenAll parts

def flattenAll : List Node → List Word
  | [] => []
  | part :: parts => flatten part ++ flattenAll parts
end

section
variable (grammar : Ready.Grammar) (options : List Option')

/-- The words of an attribute again, as its own production reads it: `cfg (unix)`. -/
def Attribute.words (own : Attribute) : List Word :=
  let token (text : String) : Word := grammar.classes.word { is := if text.length == 1 then .PUNCTUATION else .IDENTIFIER_OR_KEYWORD, body := text, offset := own.offset }
  let name := (own.path.head?.map (·.name)).getD ""
  match own.input with
  | .list words => token name :: token "(" :: words.flatMap (fun word => flatten (.leaf word)) ++ [token ")"]
  | _ => [token name]

/-- Whether the predicate of a `cfg` holds. -/
def Attribute.cfg? (own : Attribute) : Checked Bool :=
  match read grammar .CfgAttribute (own.words grammar).toArray with
  | .ok tree => match (part? .ConfigurationPredicate tree).map predicateOf with
    | some [predicate] => .ok (predicate.holds options)
    | _ => .refuse "cfg.attr.syntax" ⟨0, own.offset⟩
  | .error _ => .refuse "cfg.attr.syntax" ⟨0, own.offset⟩

/-- "When the configuration predicate is true, `cfg_attr` expands out to the attributes listed after the predicate." "The `cfg_attr` can expand to another `cfg_attr`." (cfg.cfg_attr.behavior,
cfg.cfg_attr.attribute-list) -/
def Attribute.expanded : (most : Nat) → Attribute → Checked (List Attribute)
  | 0, own => .ok [own]
  | most + 1, own =>
    if own.is "cfg_attr" then
      match read grammar .CfgAttrAttribute (own.words grammar).toArray with
      | .ok tree =>
        match (part? .ConfigurationPredicate tree).map predicateOf with
        | some [predicate] =>
          if predicate.holds options then do
            let inside := ((part? .CfgAttrs tree).map (partsNamed .Attr)).getD []
            /- "The `crate_type` and `crate_name` attributes cannot be used with `cfg_attr`." (cfg.cfg_attr.attr-restriction) -/
            if inside.any fun attr => let one := attrOf own.isInner attr; one.is "crate_type" || one.is "crate_name" then .refuse "cfg.cfg_attr.attr-restriction" ⟨0, own.offset⟩
            let all ← inside.mapM fun attr => Attribute.expanded most (attrOf own.isInner attr)
            return all.flatten
          else .ok []
        | _ => .refuse "cfg.cfg_attr.syntax" ⟨0, own.offset⟩
      | .error _ => .refuse "cfg.cfg_attr.syntax" ⟨0, own.offset⟩
    else .ok [own]

/-- The attributes of a form after `cfg_attr`, or nothing if a `cfg` is false: "If any predicate is false, the form is removed from the source code." (cfg.attr.effect) "If the predicates are
true, the form is rewritten to not have the `cfg` attributes on it." -/
def active (all : List Attribute) : Checked (Option (List Attribute)) := do
  let all ← all.mapM fun own => Attribute.expanded grammar options 32 own
  let rec go : List Attribute → (kept : List Attribute) → Checked (Option (List Attribute))
    | [], kept => .ok (some kept.reverse)
    | own :: rest, kept =>
      if own.is "cfg" then do
        if ← own.cfg? grammar options then go rest kept else return none
      else go rest (own :: kept)
  go all.flatten []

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

/-- The attributes of a crate, and whether its contents are compiled. "When a crate-level `cfg` has a false predicate, the crate itself still exists. Any crate attributes preceding the `cfg` are kept,
and any crate attributes following the `cfg` are removed as well as removing all of the following crate contents." (cfg.attr.crate-level-attrs) -/
def activeInCrate (all : List Attribute) : Checked (List Attribute × Bool) := do
  let rec go : List Attribute → (kept : List Attribute) → Checked (List Attribute × Bool)
    | [], kept => .ok (kept.reverse, true)
    | own :: rest, kept => do
      let inside ← Attribute.expanded grammar options 32 own
      let conditions ← (inside.filter (·.is "cfg")).mapM fun one => one.cfg? grammar options
      if conditions.all id then go rest ((inside.filter fun one => !one.is "cfg").reverse ++ kept) else return (kept.reverse, false)
  go all []
end

end Rust.Names
