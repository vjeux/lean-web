import Rust.Syntax.View

/-!
# What the grammar lets through and a rule forbids

Some rules say of a tree that it's wrong by its form alone, before anything is known of its names. They are looked at once the macros that stand for whole items are expanded and what isn't compiled
is gone, since nothing is wrong with the rest.
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- A rule that is broken, and the place. -/
abbrev Wrong := String × Nat

/-- The place of each of these that was there before, by what it's called. -/
def repeatedNames (all : List Ident) : List Nat :=
  (all.foldl (fun (seen, out) own => if seen.contains (own.name, own.mark) then (seen, own.offset :: out) else ((own.name, own.mark) :: seen, out)) ([], [])).2.reverse

/-- The name of a lifetime, which its token has behind the quote. -/
def lifetimeOf? (tree : Node) : Option Ident :=
  (tree.leaves.head?).bind fun word => match word with
    | .token own _ mark => if own.is == .LIFETIME_TOKEN then some ⟨own.name, mark, own.offset, own.body.startsWith "'r#"⟩ else none
    | .fragment .. => none

/-- One parameter of a list: which of the three kinds it is, and its name. -/
inductive ParamKind where
  | lifetime
  | type
  | const
  deriving DecidableEq, Repr

def paramOf? (param : Node) : Option (ParamKind × Ident) :=
  (partsOf param).findSome? fun part => match part with
    | .node .LifetimeParam parts => (parts.head?.bind lifetimeOf?).map (.lifetime, ·)
    | .node .TypeParam _ => (ident? part).map (.type, ·)
    | .node .ConstParam _ => (ident? part).map (.const, ·)
    | _ => none

def paramsOf (params : Node) : List (ParamKind × Ident) := (partsNamed .GenericParam params).filterMap paramOf?

/-- What is wrong with a `GenericParams`. -/
def wrongInParams (tree : Node) : List Wrong :=
  let all := paramsOf tree
  let lifetimes := all.filter (·.1 == .lifetime) |>.map (·.2)
  let others := all.filter (·.1 != .lifetime) |>.map (·.2)
  /- "`'_` and `'static` are not valid lifetime parameter names." (items.generics.invalid-lifetimes) "`'static` is used for the static lifetime and cannot be used as a generic lifetime parameter"
  (lex.keywords.weak.lifetime-static) -/
  (lifetimes.filter fun own => own.name == "static" || own.name == "_").map (fun own => ("items.generics.invalid-lifetimes", own.offset))
  /- "The order of generic parameters is restricted to lifetime parameters and then type and const parameters intermixed." (items.generics.decl-order) -/
  ++ ((all.dropWhile (·.1 == .lifetime)).filter (·.1 == .lifetime)).map (fun (_, own) => ("items.generics.decl-order", own.offset))
  /- "The same parameter name may not be declared more than once in a GenericParams list." (items.generics.duplicate-params) -/
  ++ (repeatedNames lifetimes ++ repeatedNames others).map (("items.generics.duplicate-params", ·))

/-- The ABI strings that the target has: "the following ABI strings are supported on all platforms", and those "only available on x86_64 targets", or on "x86 and ARM targets" (items.extern.abi).
`rustc` takes `cdecl`, too, which the text has for other targets alone (`docs/spec-issues/rust-cdecl-on-other-targets.md`). -/
def abiStrings : List String :=
  ["Rust", "C", "system", "C-unwind", "system-unwind", "custom", "win64", "sysv64", "efiapi", "sysv64-unwind", "win64-unwind", "cdecl", "cdecl-unwind"]

/-- Those for other targets, each with the rule that says so. -/
def otherAbis : List (String × String) :=
  [("stdcall", "items.extern.abi.stdcall"), ("aapcs", "items.extern.abi.aapcs"), ("fastcall", "items.extern.abi.fastcall"), ("thiscall", "items.extern.abi.thiscall"),
   ("stdcall-unwind", "items.extern.abi.stdcall"), ("aapcs-unwind", "items.extern.abi.aapcs"), ("fastcall-unwind", "items.extern.abi.fastcall"),
   ("thiscall-unwind", "items.extern.abi.thiscall")]

/-- The rule by which an ABI string can't be used. -/
def wrongAbi? (abi : String) : Option String :=
  if abiStrings.contains abi then none else some ((otherAbis.lookup abi).getD "items.extern.abi.intro")

/-- "Variadic parameters can only be specified within `extern` blocks with the following ABI strings or their corresponding `-unwind` variants" (items.extern.variadic.conventions). -/
def variadicAbis : List String :=
  ["aapcs", "C", "cdecl", "efiapi", "system", "sysv64", "win64", "aapcs-unwind", "C-unwind", "cdecl-unwind", "system-unwind", "sysv64-unwind", "win64-unwind"]

/-- Whether the tree of an item has a `Visibility` with something in it: "an empty `vis` macro fragment specifier can be used" where none is allowed (items.traits.associated-visibility). -/
def isNonempty (visibility : Option Node) : Bool := visibility.any fun own => own.leaves.any fun word => match word with
  | .fragment _ inside => !inside.leaves.isEmpty
  | _ => true

/-- Whether an item has a form that no production has, and the rule of the production that lacks it. Such a form is read, for `rustc` takes it where nothing compiles it
(`docs/spec-issues/rust-what-is-not-compiled.md`). -/
def withoutProduction? (tree : Node) : Option Wrong :=
  let parts := partsOf tree
  let plain := (parts.find? (isA .VisItem)).getD tree
  let isDefault := (part? .Defaultness plain).isSome
  let has (n : Name) : Bool := (part? n plain).isSome
  if isA .ExternalItem tree && (isDefault || has .TypeAlias) then some ("items.extern.syntax", offsetOf tree)
  else if isA .AssociatedItem tree && isDefault then some ("items.associated.syntax", offsetOf tree)
  else if isDefault then some (if has .TraitImpl then "items.impl.syntax" else "items.syntax", offsetOf tree)
  else if has .TraitAlias || has .MacroDefinition then some ("items.syntax", offsetOf tree)
  else if ((part? .Trait plain).map (hasSign "auto")).getD false then some ("items.traits.syntax", offsetOf tree)
  else none

/-- What is wrong with a tree by its form, as far as its own production says. -/
def wrongAt (tree : Node) : List Wrong :=
  match tree with
  | .node .GenericParams _ => wrongInParams tree
  /- "The `unsafe` keyword is syntactically allowed to appear before the `mod` keyword, but it is rejected at a semantic level." (items.mod.unsafe) -/
  | .node .Module _ => if hasSign "unsafe" tree then [("items.mod.unsafe", offsetOf tree)] else []
  | .node .ExternCrate _ =>
    /- "In this case the `as` clause must be used to specify the name to bind it to." (items.extern-crate.self) -/
    if ((part? .CrateRef tree).map (hasSign "self")).getD false && (part? .AsClause tree).isNone then [("items.extern-crate.self", offsetOf tree)] else []
  /- "The name of a record struct field shall be unique within the related `RecordStructDeclaration`.", and the same of a union field: the Reference has no rule for it. -/
  | .node .StructFields parts =>
    (repeatedNames ((parts.filter (isA .StructField)).filterMap ident?)).map fun place => ("types-and-traits.fls_r885av95eivp", place)
  /- "SimplePathSegment -> IDENTIFIER | `super` | `self` | `crate` | `$crate`" (paths.simple.syntax): `Self` is read there, too, where nothing compiles it. -/
  | .node .SimplePathSegment _ => if hasSign "Self" tree then [("paths.simple.syntax", offsetOf tree)] else []
  | _ => []

mutual
/-- What is wrong in an item by its form, without the items and the bodies inside of it, which are looked at on their own. -/
def wrongIn : Node → List Wrong
  | .leaf (.fragment _ tree) => wrongIn tree
  | .leaf _ => []
  | .node n parts => wrongAt (.node n parts) ++ wrongInAll parts

def wrongInAll : List Node → List Wrong
  | [] => []
  | part :: parts =>
    let own := if [.Item, .AssociatedItem, .ExternalItem, .BlockExpression].any (isA · part) then [] else wrongIn part
    own ++ wrongInAll parts
end

/-- Whether a pattern is a name or `_`: "parameters in associated functions without a body only allow IDENTIFIER or `_` wild card patterns" (items.traits.params.patterns-no-body). -/
def isNameOnly (allowsMut : Bool) (pattern : Node) : Bool :=
  (below? .WildcardPattern pattern).isSome || match below? .IdentifierPattern pattern with
    | some own => !hasSign "ref" own && !(partsOf own).any (nameOf · |>.isSome) && (allowsMut || !hasSign "mut" own)
    | none => false

/-- "Prior to the 2018 edition, parameters in associated functions with a body are limited to the following kinds of patterns": a name, `mut` with one, `_`, and `&` or `&&` in front of one
(items.traits.params.restriction-patterns.edition2018). -/
def isOldPattern (pattern : Node) : Bool :=
  isNameOnly true pattern || (below? .ReferencePattern pattern).any fun own => !hasSign "mut" own && ((partsOf own).getLast?).any (isNameOnly false)

/-- The mark of the first word of a tree. -/
def markOf (tree : Node) : Nat := ((tree.leaves.head?).map Word.mark).getD 0

section
variable (editionAt : Nat → Edition)

/-- What is wrong as soon as something is read, whether it's compiled or not, and also if a macro drops it: what the grammar of an edition doesn't have yet or has less of
(`docs/spec-issues/rust-what-is-not-compiled.md`). `editionAt` has the edition that a word with a mark was written in. -/
def wrongAsReadAt? (isInTrait : Bool) (tree : Node) : Option Wrong :=
  let edition := editionAt (markOf tree)
  match tree with
  /- "Async functions are only available beginning with Rust 2018." (items.fn.async.edition2018) -/
  | .node .FunctionQualifiers _ => if hasSign "async" tree && !edition.isFrom .e2018 then some ("items.fn.async.edition2018", offsetOf tree) else none
  /- "Before the 2024 edition, let chains are not supported. That is, the LetChain grammar is not allowed in an `if` expression." (expr.if.edition2024) What has one condition is no chain. -/
  | .node .LetChain _ => if 1 < (partsNamed .LetChainCondition tree).length && !edition.isFrom .e2024 then some ("expr.if.edition2024", offsetOf tree) else none
  | .node .AssociatedItem _ =>
    if !isInTrait || edition.isFrom .e2018 then none
    else
      let params := (((part? .Function tree).bind (part? .FunctionParameters)).map (partsNamed .FunctionParam)).getD []
      let patterns := params.filterMap fun param => (part? .FunctionParamPattern param).bind fun own => (partsOf own).find? (nameOf · |>.isSome)
      let hasBody := ((part? .Function tree).map partsOf).any fun parts => parts.any (isA .BlockExpression)
      if patterns.all isOldPattern then none else some (if hasBody then "items.traits.params.restriction-patterns.edition2018" else "items.traits.params.patterns-no-body", offsetOf tree)
  /- "There must be at least one trait bound" (type.trait-object.bounds), so a lifetime alone is no type, and `rustc` asks that of one without `dyn` and without a `+` behind it as soon as it's read
  (`docs/spec-issues/rust-what-is-not-compiled.md`). -/
  | .node .TraitObjectType _ => match tree.leaves with
    | [.token own _ _] => if own.is == .LIFETIME_TOKEN then some ("type.trait-object.bounds", own.offset) else none
    | _ => none
  /- "An assignment expression moves a value into a specified place" that an assignee expression names (expr.assign.intro), and a range is none, unless it's in parentheses for the rules behind this. -/
  | .node .AssignmentExpression (one :: _) | .node .CompoundAssignmentExpression (one :: _) => if (below? .RangeExpression one).isSome then some ("expr.assign.assignee", offsetOf tree) else none
  | _ => none

mutual
def wrongAsRead? (isInTrait : Bool) : Node → Option Wrong
  /- What a macro has matched was asked when it was. -/
  | .leaf _ => none
  | .node n parts => (wrongAsReadAt? editionAt isInTrait (.node n parts)).or (wrongAsReadIn? (n == .Trait) parts)

def wrongAsReadIn? (isInTrait : Bool) : List Node → Option Wrong
  | [] => none
  | part :: parts => (wrongAsRead? isInTrait part).or (wrongAsReadIn? isInTrait parts)
end
end

end Rust.Syntax
