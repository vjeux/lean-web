import Rust.Gen.Reference.Grammar

/-!
# What only the library's own source has (spec 073 FR18)

`core`, `alloc` and `std` are written in a Rust with features that are not stable, and the Reference "only serves as a reference to what is available in stable Rust" (introduction). Here are
the forms of these that the library uses, over the Reference's productions. A program of anybody else is read without them. What each feature means has its row in `docs/open-points.md`.
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Expr

/-- A production with the features of the library, where they change it. -/
def libraryRule : Name → Option (Expr Name)
  /- const_trait_impl: `T: [const] Clone`, `type UInt: const BitOr`, and `~const`, which is written in two places still. -/
  | .BoundConstness => Option.some (choice [seq [text "[", text "const", text "]"], text "const", seq [text "~", text "const"]])
  | .TraitBound =>
    let bound := seq [optional (choice [text "?", name .ForLifetimes]), optional (name .BoundConstness), name .TypePath]
    Option.some (choice [bound, seq [text "(", bound, text ")"]])
  /- … `const impl Clone for u8`, `const unsafe impl`. -/
  | .InherentImpl => Option.some (seq [optional (text "const"), rule .InherentImpl])
  | .TraitImpl => Option.some (seq [optional (text "const"), rule .TraitImpl])
  /- … and `pub const unsafe trait`, with impl_restriction (rust-lang/rfcs 3323): `pub impl(crate) trait`; and auto_traits: `pub unsafe auto trait Send`. -/
  | .ImplRestriction => Option.some (seq [text "impl", text "(", choice [text "crate", text "self", text "super", seq [text "in", name .SimplePath]], text ")"])
  | .Trait => Option.some (seq [optional (name .ImplRestriction), optional (text "const"), optional (text "unsafe"), optional (text "auto"), match rule .Trait with
    | .seq (_ :: rest) => .seq rest
    | other => other])
  /- trait_alias (rust-lang/rfcs 1733), `trait Thin = Pointee<Metadata = ()> + PointeeSized;`. -/
  | .TraitAlias => Option.some (seq [text "trait", name .IDENTIFIER, optional (name .GenericParams), text "=", optional (name .Bounds), optional (name .WhereClause), text ";"])
  /- min_specialization (rust-lang/rfcs 1210): `default fn`; final_associated_functions (rust-lang/rfcs 3678): `final fn`. -/
  | .Defaultness => Option.some (choice [text "default", text "final"])
  | .AssociatedItem =>
    Option.some (seq [any (name .OuterAttribute), choice [name .MacroInvocationSemi, seq [optional (name .Visibility), optional (name .Defaultness), choice [name .TypeAlias, name .ConstantItem, name .Function]]]])
  /- decl_macro (rust-lang/rfcs 1584): `pub macro matches($e:expr, $p:pat) { … }`, and with several rules `pub macro m { ($a:expr) => { … }, … }`. -/
  | .MacroDefinition =>
    let arm := seq [name .MacroMatcher, text "=>", name .MacroTranscriber]
    Option.some (seq [text "macro", name .IDENTIFIER, choice [
      seq [name .MacroMatcher, name .MacroTranscriber],
      seq [text "{", any (seq [arm, optional (choice [text ",", text ";"])]), text "}"]]])
  | .VisItem => Option.some (match rule .VisItem with
    | .seq [visibility, .choice kinds] => seq [visibility, .choice (kinds ++ [name .MacroDefinition, name .TraitAlias])]
    | other => other)
  /- try_blocks (rust-lang/rfcs 3721): `try { acc }`. -/
  | .TryBlockExpression => Option.some (seq [text "try", name .BlockExpression])
  | .ExpressionWithBlockNoAttrs => Option.some (match rule .ExpressionWithBlockNoAttrs with
    | .choice ways => .choice (ways ++ [name .TryBlockExpression])
    | other => other)
  /- forced_keywords: `k#offset_of(T, field)`, by which the library's macros reach what the compiler has inside. -/
  | .BuiltinSyntax => Option.some (seq [text "k", text "#", name .IDENTIFIER_OR_KEYWORD, name .DelimTokenTree])
  | .ExpressionWithoutBlockNoAttrs => Option.some (match rule .ExpressionWithoutBlockNoAttrs with
    | .choice ways => .choice (name .BuiltinSyntax :: ways)
    | other => other)
  | .PatternWithoutModernRange => Option.some (match rule .PatternWithoutModernRange with
    | .choice ways => .choice (name .BuiltinSyntax :: ways)
    | other => other)
  /- const_closures: `const |a, b| …`. -/
  | .ClosureExpression => Option.some (match rule .ClosureExpression with
    | .seq parts => .seq (optional (text "const") :: parts)
    | other => other)
  /- super_let: `super let x = …;`. -/
  | .LetStatement => Option.some (match rule .LetStatement with
    | .seq (attributes :: rest) => .seq (attributes :: optional (text "super") :: rest)
    | other => other)
  /- extern_types (rust-lang/rfcs 1861): `extern "C" { type Opaque; }`. -/
  | .ExternalItem => Option.some (seq [any (name .OuterAttribute), choice [name .MacroInvocationSemi, seq [optional (name .Visibility), name .StaticItem], seq [optional (name .Visibility), name .Function],
      seq [optional (name .Visibility), name .TypeAlias]]])
  | _ => none

/-- What stands in a one-bound type behind `dyn` and `impl`: `rustc` reads any bound there, also a lifetime. -/
def anyBound : Expr Name := choice [name .TraitBound, name .Lifetime, name .UseBound]

/-- No `+` comes behind such a type: `rustc` says there that it is ambiguous, also where only an operator could follow, as in `a as dyn T + 1`
(`docs/spec-issues/rust-plus-behind-one-bound.md`). -/
def noPlus : Expr Name := notNext (choice [text "+", text "+="])

/-- The forms of a program that no production of the Reference has and that `rustc` reads all the same. Where a `cfg` is false, or a macro has matched them and drops them, nothing more is asked of them;
where they are compiled they are refused, for the features that they belong to aren't stable (`withoutProduction?` in `Rust/Syntax/Check.lean`, `docs/spec-issues/rust-what-is-not-compiled.md`).
`isFrom2018` says whether `try` is a keyword. -/
def unstableRule (isFrom2018 : Bool) : Name → Option (Expr Name)
  | .Trait => Option.some (seq [optional (text "unsafe"), optional (text "auto"), match rule .Trait with
    | .seq (_ :: rest) => .seq rest
    | other => other])
  | .TraitAlias => libraryRule .TraitAlias
  | .Defaultness => Option.some (text "default")
  | .MacroDefinition => Option.some (seq [text "macro", name .IDENTIFIER, optional (seq [text "(", any (name .TokenTree), text ")"]), text "{", any (name .TokenTree), text "}"])
  | .VisItem => Option.some (match rule .VisItem with
    | .seq [visibility, .choice kinds] => seq [visibility, .choice (kinds ++ [name .MacroDefinition, name .TraitAlias,
        seq [name .Defaultness, choice [name .Function, name .ConstantItem, name .TypeAlias, name .TraitImpl]]])]
    | other => other)
  | .AssociatedItem => Option.some (seq [any (name .OuterAttribute), choice [name .MacroInvocationSemi,
      seq [optional (name .Visibility), optional (name .Defaultness), choice [name .TypeAlias, name .ConstantItem, name .Function]]]])
  | .ExternalItem => Option.some (seq [any (name .OuterAttribute), choice [name .MacroInvocationSemi, seq [optional (name .Visibility), name .StaticItem],
      seq [optional (name .Visibility), optional (name .Defaultness), choice [name .Function, name .TypeAlias]]]])
  /- As a statement no item begins with `default`, which is a name there. -/
  | .Statement => Option.some (match rule .Statement with
    | .choice ways => .choice (ways.map fun way => match way with
      | .name .Item => .seq [.notNext (.seq [.any (.name .OuterAttribute), .text "default", .notNext (.choice [.text "!", .text "::"])]), .name .Item]
      | other => other)
    | other => other)
  | .TryBlockExpression => if isFrom2018 then libraryRule .TryBlockExpression else none
  | .ExpressionWithBlockNoAttrs => if isFrom2018 then libraryRule .ExpressionWithBlockNoAttrs else none
  | .SimplePathSegment => Option.some (match rule .SimplePathSegment with
    | .choice ways => .choice (ways ++ [text "Self"])
    | other => other)
  | .ImplTraitTypeOneBound => Option.some (seq [text "impl", optional anyBound, noPlus])
  | .TraitObjectTypeOneBound => Option.some (choice [name .TraitBound, seq [text "dyn", optional anyBound, noPlus]])
  /- The type behind the `->` of a closure is read as that of a function, with all of its bounds. -/
  | .ClosureExpression => Option.some (match rule .ClosureExpression with
    | .seq parts => .seq (parts.map fun part => match part with
      | .choice [one, .seq [arrow, .name .TypeNoBounds, body]] => .choice [one, .seq [arrow, .name .«Type», body]]
      | other => other)
    | other => other)
  | _ => none

end Rust.Syntax
