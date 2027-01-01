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

/-- What is wrong with a tree by its form, as far as its own production says. `isThere` says which of its parts are compiled. -/
def wrongAt (isThere : Node → Bool) (tree : Node) : List Wrong :=
  match tree with
  | .node .GenericParams _ => wrongInParams tree
  /- "The `unsafe` keyword is syntactically allowed to appear before the `mod` keyword, but it is rejected at a semantic level." (items.mod.unsafe) -/
  | .node .Module _ => if hasSign "unsafe" tree then [("items.mod.unsafe", offsetOf tree)] else []
  | .node .ExternCrate _ =>
    /- "In this case the `as` clause must be used to specify the name to bind it to." (items.extern-crate.self) -/
    if ((part? .CrateRef tree).map (hasSign "self")).getD false && (part? .AsClause tree).isNone then [("items.extern-crate.self", offsetOf tree)] else []
  /- "The name of a record struct field shall be unique within the related `RecordStructDeclaration`.", and the same of a union field: the Reference has no rule for it. -/
  | .node .StructFields parts =>
    (repeatedNames ((parts.filter fun part => isA .StructField part && isThere part).filterMap ident?)).map fun place => ("types-and-traits.fls_r885av95eivp", place)
  | _ => []

section
variable (isThere : Node → Bool)

mutual
/-- What is wrong in an item by its form, without the items and the bodies inside of it, which are looked at on their own. -/
def wrongIn : Node → List Wrong
  | .leaf (.fragment _ tree) => wrongIn tree
  | .leaf _ => []
  | .node n parts => wrongAt isThere (.node n parts) ++ wrongInAll parts

def wrongInAll : List Node → List Wrong
  | [] => []
  | part :: parts =>
    let own := if [.Item, .AssociatedItem, .ExternalItem, .BlockExpression].any (isA · part) || !isThere part then [] else wrongIn part
    own ++ wrongInAll parts
end
end

end Rust.Syntax
