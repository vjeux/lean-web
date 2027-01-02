import Rust.Written.Items

/-!
# Forms that a rule forbids (items)

"This allows items to be parsed with a unified syntax across different contexts where they are used" (items.traits.associated-visibility): the grammar reads more than a program may have, and
here is what is rejected by where an item stands. The signature of an item says the rest.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- Where an item stands. -/
inductive Around where
  | free
  | inTrait
  | inTraitImpl
  | inInherentImpl
  | inExternBlock
  deriving BEq, Repr

def aroundOf (world : World) (item : Names.Item) : Around :=
  if item.isForeign then .inExternBlock
  else match item.owner.map fun owner => world.items[owner]! with
    | some own => match own.kind with
      | .trait _ => .inTrait
      | .impl => if isA .TraitImpl own.tree then .inTraitImpl else .inInherentImpl
      | _ => .free
    | none => .free

def hasBody (tree : Node) : Bool := (inner tree).any fun part => match part with
  | .leaf (.fragment n _) => n == .BlockExpression
  | own => isA .BlockExpression own

/-- The ABI that a function has, by its qualifiers or by the block that it's in. -/
def abiOfFunction (item : Names.Item) (around : Around) : String :=
  if around == .inExternBlock then ((item.block.find? (·.is "abi")).bind fun own => match own.input with
    | .list words => (words.head?).bind stringOf?
    | _ => none).getD "C"
  else abiIn ((part? .FunctionQualifiers item.tree).getD item.tree)

section
variable (world : World) (item : Names.Item) (around : Around) (edition : Edition)

/-- What is wrong with a function by where it stands (items.fn, items.extern.fn, items.traits). -/
def wrongFunction : List (String × Nat) :=
  let tree := item.tree
  let place := offsetOf tree
  let qualifiers := (part? .FunctionQualifiers tree).getD tree
  let has (word : String) : Bool := hasSign word qualifiers
  let safety := part? .ItemSafety qualifiers
  let isUnsafe := safety.any (hasSign "unsafe")
  let isSafe := safety.any (hasSign "safe")
  let params := ((part? .FunctionParameters tree).map (partsNamed .FunctionParam)).getD []
  let patterns := params.filterMap fun param => (part? .FunctionParamPattern param).map innerOf
  let isBodied := hasBody tree
  let isNaked := hasAttribute "naked" item.attributes
  let abi := abiOfFunction item around
  let isVariadic (param : Node) : Bool := hasSign "..." param || (part? .FunctionParamPattern param).any (hasSign "...")
  let when (isWrong : Bool) (rule : String) : List (String × Nat) := if isWrong then [(rule, place)] else []
  /- "A function shall have a function body unless it is an associated trait function or an external block function." -/
  when (!isBodied && around != .inTrait && around != .inExternBlock) "items.fn.body.bodyless"
    ++ (if around == .inExternBlock then
        when isBodied "items.extern.fn.body"
          /- "The `safe` and `unsafe` function qualifiers are allowed, but other function qualifiers (e.g. `const`, `async`, `extern`) are not. The `safe` qualifier is rejected in `extern "custom"`
          blocks." (items.extern.fn.qualifiers) -/
          ++ when (has "const" || has "async" || has "extern" || (isSafe && abi == "custom")) "items.extern.fn.qualifiers"
          ++ when (patterns.any (!isNameOnly false ·)) "items.extern.fn.param-patterns"
          ++ when (safety.isSome && !item.block.any (·.is "unsafe block")) "items.extern.edition2024"
          ++ when (params.any isVariadic && !variadicAbis.contains abi) "items.extern.variadic.conventions"
          /- "An external block function shall not specify a `GenericParameterList` containing constant parameters or type parameters." -/
          ++ when ((((part? .GenericParams tree).map (partsNamed .GenericParam)).getD []).any fun param => (part? .LifetimeParam param).isNone) "ffi.fls_m7tu4w4lk8v"
      else
        /- "The `safe` function is semantically only allowed when used in an `extern` block." -/
        when isSafe "items.fn.safety-qualifiers"
          ++ (match wrongAbi? abi with
            | some rule => [(rule, place)]
            | none => [])
          ++ (if params.any isVariadic then
              /- "Except on naked functions, only `extern "C"` and `extern "C-unwind"` function definitions can accept a variable argument list." (items.fn.c-variadic.abi) -/
              when (!(abi == "C" || abi == "C-unwind" || (isNaked && variadicAbis.contains abi))) "items.fn.c-variadic.abi"
                ++ when (!isUnsafe) "items.fn.c-variadic.safety"
                ++ when (has "async") "items.fn.c-variadic.async"
                ++ when (has "const") "items.fn.c-variadic.const"
                /- "A parameter with the `...` token indicates a C-variadic function" and has a pattern in a definition (items.fn.params.varargs). -/
                ++ when (params.any (hasSign "...")) "items.fn.params.varargs"
            else [])
          /- "An `extern "custom"` function must: be `unsafe`; not have any parameters; return the unit type", and its definition "must be a naked function" (items.fn.extern.custom). -/
          ++ (if abi == "custom" then
              when (!isUnsafe || !params.isEmpty || (selfParam? tree).isSome || (part? .FunctionReturnType tree).any fun own => !((below? .TupleType (innerOf own)).any fun type => (inner type).isEmpty))
                "items.fn.extern.custom.signature"
                ++ when (isBodied && !isNaked) "items.fn.extern.custom.naked"
            else []))
    /- "The variadic parameter … may only be used as the last parameter." -/
    ++ when (params.dropLast.any isVariadic) "items.fn.params.varargs"
    /- "Trait functions are not allowed to be `const`", and neither are those of an implementation of one (items.traits.const-fn). -/
    ++ when (has "const" && (around == .inTrait || around == .inTraitImpl)) "items.traits.const-fn"
    /- "A function shall not be subject to both keyword `async` and keyword `const`." -/
    ++ when (has "const" && has "async") "functions.fls_nwywh1vjt6rr"
    /- "Async functions are only available beginning with Rust 2018." (items.fn.async.edition2018) -/
    ++ when (has "async" && !(world.editionOf (markOf qualifiers) item.parent).isFrom .e2018) "items.fn.async.edition2018"
    ++ (if around == .inTrait then
        if !isBodied then when (patterns.any (!isNameOnly true ·)) "items.traits.params.patterns-no-body"
        else when (!edition.isFrom .e2018 && patterns.any (!isOldPattern ·)) "items.traits.params.restriction-patterns.edition2018"
      else [])


/-- What is wrong with the attributes of an item by what it is beside them (attributes.codegen, abi, layout.repr). -/
def wrongByAttributes : List (String × Nat) :=
  let tree := item.tree
  let has (name : String) : Bool := hasAttribute name item.attributes
  let at' (name : String) : Nat := ((item.attributes.find? (·.is name)).map (·.offset)).getD (offsetOf tree)
  let when (isWrong : Bool) (rule name : String) : List (String × Nat) := if isWrong then [(rule, at' name)] else []
  /- "The `no_mangle` attribute may only be used on items with a name that contains only ASCII characters." (abi.no_mangle.ascii-only) "`no_mangle` attributed items" (ident.ascii-limitations, lexical-elements.fls_e2v58o233lvd) -/
  let ofName := when (has "no_mangle" && !isAscii item.name.name) "abi.no_mangle.ascii-only" "no_mangle"
  /- "Using this attribute with the `link_name` attribute will result in a compiler error." (items.extern.attributes.link_ordinal.exclusive) "This attribute is only used with the `raw-dylib` linking
  kind. Using any other kind will result in a compiler error." Without any `link` at the block, `rustc` takes it (`docs/spec-issues/rust-inputs-of-attributes.md`). -/
  let ofOrdinal := when (has "link_ordinal" && has "link_name") "items.extern.attributes.link_ordinal.exclusive" "link_ordinal"
    ++ when (has "link_ordinal" && item.block.any (·.is "link")) "items.extern.attributes.link_ordinal.allowed-kinds" "link_ordinal"
  let hasIn (name word : String) : Bool := item.attributes.any fun own => own.is name && match own.input with
    | .list words => words.any (·.hasText word)
    | _ => false
  ofName ++ ofOrdinal ++ match item.kind with
  | .function =>
    let abi := abiOfFunction item around
    let isUnsafe := ((part? .ItemSafety ((part? .FunctionQualifiers tree).getD tree))).any (hasSign "unsafe")
    let isNaked := has "naked"
    /- "The `track_caller` attribute may be applied to any function with `"Rust"` ABI", and "the `track_caller` attribute cannot be applied to a naked function". -/
    when (has "track_caller" && isNaked) "attributes.codegen.naked.track_caller" "track_caller"
      ++ when (has "track_caller" && !isNaked && abi != "Rust") "attributes.codegen.track_caller.allowed-positions" "track_caller"
      /- "The `#[target_feature]` attribute is not allowed on the following places: … a `panic_handler` function; safe trait methods; safe default functions in traits." And "the `main` function", which a
      crate has only as an executable. -/
      ++ when (has "target_feature" && ((!isUnsafe && (around == .inTrait || around == .inTraitImpl)) || has "panic_handler")) "attributes.codegen.target_feature.allowed-positions" "target_feature"
      ++ when (isNaked && has "target_feature") "attributes.codegen.naked.target_feature" "target_feature"
      ++ when (isNaked && has "inline") "attributes.codegen.naked.inline" "inline"
      ++ when (isNaked && abi == "Rust") "attributes.codegen.naked.abi" "naked"
      /- "The `cold` attribute may not be applied to an `extern "custom"` function." (attributes.codegen.cold.extern-custom) -/
      ++ when (has "cold" && abi == "custom") "attributes.codegen.cold.extern-custom" "cold"
      /- What `rustc` says of this one (`docs/spec-issues/rust-optimize.md`). -/
      ++ when (has "optimize" && (isNaked || (hasIn "optimize" "none" && has "inline" && !hasIn "inline" "never"))) "attributes.builtin" "optimize"
  | .enum _ =>
    let isC := hasIn "repr" "C"
    /- "The `transparent` representation can only be used on a `struct` or an `enum` with a single variant." -/
    when (hasIn "repr" "transparent" && 1 < item.children.size) "layout.repr.transparent.constraint-field" "repr" ++
    /- "It is an error for zero-variant enums to have a primitive representation", and for `C` the same; `rustc` refuses every `repr` there (`docs/spec-issues/rust-representations.md`). -/
    when (has "repr" && item.children.isEmpty) (if isC then "layout.repr.c.constraint" else "layout.repr.primitive.constraint") "repr"
  | _ => []

/-- What is wrong with an item by where it stands. -/
def wrongForm : List (String × Nat) :=
  let tree := item.tree
  let place := offsetOf tree
  let when (isWrong : Bool) (rule : String) : List (String × Nat) := if isWrong then [(rule, place)] else []
  match item.kind with
  | .function => wrongFunction world item around edition
  | .const =>
    /- "The constant expression may only be omitted in a trait definition." (items.const.expr-omission) -/
    when (!hasSign "=" tree && around != .inTrait) "items.const.expr-omission"
      /- "Unlike an associated constant, a free constant may be unnamed by using an underscore instead of the name." (items.const.unnamed.intro) -/
      ++ when (hasSign "_" tree && around != .free) "items.const.unnamed.intro"
  | .static =>
    let hasSafety := (part? .ItemSafety tree).isSome
    if around == .inExternBlock then
      when (hasSign "=" tree) "items.static.init-omission" ++ when (hasSafety && !item.block.any (·.is "unsafe block")) "items.extern.edition2024"
    /- "The initializer expression must be omitted in an external block, and must be provided for free static items." "The `safe` and `unsafe` qualifiers are semantically only allowed when used in an
    external block." -/
    else when (!hasSign "=" tree) "items.static.init-omission" ++ when hasSafety "items.static.safety-qualifiers"
  | .typeAlias =>
    let hasType := hasSign "=" tree
    let hasBounds := (part? .Bounds tree).isSome
    match around with
    /- "A type alias, when not used as an associated type, must include a Type and may not include Bounds." "… in a trait, must not include a Type specification but may include Bounds." "… in a trait
    impl, must include a Type specification and may not include Bounds." (items.type) "They cannot contain associated type aliases." (items.impl.inherent.type-alias) -/
    | .free => when (!hasType || hasBounds) "items.type.associated-type"
      /- A `where` clause behind the type is for associated types only (`docs/spec-issues/rust-where-clauses-of-type-aliases.md`). -/
      ++ when ((((partsOf tree).dropWhile fun part => !(wordOf? part).any (·.hasText "=")).any (isA .WhereClause))) "items.type.deprecated"
    | .inTrait => when hasType "items.type.associated-trait"
    | .inTraitImpl => when (!hasType || hasBounds) "items.type.associated-impl"
    | .inInherentImpl => when true "items.impl.inherent.type-alias"
    | .inExternBlock => when true "items.extern.allowed-kinds"
  /- "Unions without any fields are not accepted by the compiler" (items.union.fieldless). -/
  | .union => when (((part? .StructFields tree).map (partsNamed .StructField)).getD []).isEmpty "items.union.fieldless"
  | .enum _ =>
    let variants := item.children.toList.map fun child => world.items[child]!
    let isUnit (one : Names.Item) : Bool := (part? .EnumVariantTuple one.tree).isNone && (part? .EnumVariantStruct one.tree).isNone
    let hasDiscriminant (one : Names.Item) : Bool := (part? .EnumVariantDiscriminant one.tree).isSome
    let primitive := item.attributes.any fun own => own.is "repr" && match own.input with
      | .list words => words.any fun word => integerKinds.any (·.1 == word.text)
      | _ => false
    /- "In two circumstances, the discriminant of a variant may be explicitly set …: if the enumeration is "unit-only"; if a primitive representation is used." (items.enum.discriminant.explicit) -/
    when (variants.any hasDiscriminant && variants.any (!isUnit ·) && !primitive) "items.enum.discriminant.explicit.intro"
  | .variant =>
    let fields := (((part? .EnumVariantTuple tree).bind (part? .TupleFields)).map (partsNamed .TupleField)).getD []
      ++ (((part? .EnumVariantStruct tree).bind (part? .StructFields)).map (partsNamed .StructField)).getD []
    /- "Enum variants syntactically allow a Visibility annotation, but this is rejected when the enum is validated." (items.enum.variant-visibility) -/
    when (isNonempty (part? .Visibility tree) || fields.any fun field => isNonempty (part? .Visibility field)) "items.enum.variant-visibility"
  | _ => []
end

/-- What is wrong with an implementation by the trait that it's of: "unsafe traits require the trait implementation to begin with the `unsafe` keyword" (items.impl.trait.safety), and no other does. "There is
currently no stable way to specify additional negative implementations" (lang-types.auto-traits.negative). -/
def wrongImplementation (world : World) (item : Names.Item) (isNegative isUnsafe : Bool) (trait : Option Bound) : List (String × Nat) :=
  let place := offsetOf item.tree
  match trait with
  | some (.trait _ _ _ id _) =>
    if isNegative then [("lang-types.auto-traits.negative", place)]
    else if hasSign "unsafe" (world.items[id]!).tree != isUnsafe then [("items.impl.trait.safety", place)] else []
  | _ => []

/-- The names of the generic parameters that an item has in scope from around it. -/
def namesAround (env : Env) : List String := env.generics.map (·.1.name) ++ env.lifetimes.map (·.1)

/-- The types that a const parameter can have (items.generics.const.allowed-types). -/
def constParamTypes : List String :=
  ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "char", "bool"]

/-- What is wrong with the generic parameters of an item (items.generics). -/
def wrongGenerics (world : World) (item : Names.Item) (around : List String) (generics : Generics) : List (String × Nat) :=
  let params := generics.params.toList.filter (!·.isAnonymous)
  /- No text says where a parameter may have a default and which of them (`docs/spec-issues/rust-defaults-of-generic-parameters.md`). Only a lint refuses that of a type on a function or an
  implementation, where nothing uses it. -/
  let allowsDefault (param : GenericParam) : Bool := match item.kind with
    | .struct | .union | .enum _ | .trait _ | .traitAlias => true
    | .typeAlias => item.owner.isNone
    | .function | .impl => (param.is matches .type)
    | _ => false
  let isLife (param : GenericParam) : Bool := param.is matches .life
  let withoutLives := params.filter (!isLife ·)
  let behindDefault := withoutLives.dropWhile (·.default.isNone)
  (params.flatMap fun param =>
    /- "It is an error to shadow a generic parameter with the exception that items declared within functions are allowed to shadow generic parameter names from the function."
    (names.scopes.generic-parameters.shadow) -/
    (if around.contains param.name.name then [("names.scopes.generic-parameters.shadow", param.name.offset)] else [])
      ++ (if param.default.isSome && !allowsDefault param then [("items.generics.syntax", param.name.offset)] else [])
      ++ match param.is with
        | .const (.path (.resolved (.primitive name) _ [])) => if constParamTypes.contains name then [] else [("items.generics.const.allowed-types", param.name.offset)]
        /- An alias of one of them, which only types can tell. -/
        | .const (.path (.resolved (.item id) _ [])) => if (world.items[id]!).kind == .typeAlias then [] else [("items.generics.const.allowed-types", param.name.offset)]
        | .const _ => [("items.generics.const.allowed-types", param.name.offset)]
        | _ => [])
    ++ (match behindDefault.find? (·.default.isNone) with
      | some param => [("items.generics.syntax", param.name.offset)]
      | none => [])

end Rust.Written
