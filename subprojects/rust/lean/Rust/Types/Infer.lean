import Rust.Types.Coerce

/-!
# Which type each expression has (types-and-traits, "Type Inference")

"Recursively process all expressions and statements in the type inference root in program order" (types-and-traits.fls_XYY1U9h9HlAa). An expression can have an expected type, and breaks the rule that says so when it
has another one. Where a rule isn't written yet the type is `unknown`.
-/

namespace Rust.Types

open Names Written Syntax

/-- Run something, and name this rule if it fails. -/
def under {α : Type} (rule : String) (own : I α) : I α := fun state => match own state with
  | .error (_, place) => .error (rule, place)
  | found => found

/-- Say that what comes next isn't reached. -/
def diverge : I Unit := modify fun own => { own with isDiverging := true }

/-- Run something that may not be reached, and say whether it diverges. -/
def aside {α : Type} (own : I α) : I (α × Bool) := do
  let before := (← get).isDiverging
  let found ← own
  let after := (← get).isDiverging
  modify fun own => { own with isDiverging := before }
  return (found, after)

/-- "Like all primitives, the boolean type implements the traits `Clone`, `Copy`, `Sized`, `Send`, and `Sync`." (type.bool.traits) -/
def ofPrimitives (world : World) : List ItemId :=
  [["clone", "Clone"], ["marker", "Copy"], ["marker", "Sized"], ["marker", "Send"], ["marker", "Sync"]].filterMap (traitOfLibrary? world)

/-- Which operators a primitive type has, by the tables of the two sections: `Integer`, `bool`, `Floating Point` (expr.arith-logic.behavior). -/
def hasOperator (op : BinaryOp) : Typ → Bool
  | .int _ => true
  | .bool => op == .and || op == .or || op == .xor
  | .float _ => [BinaryOp.add, .sub, .mul, .div, .rem].contains op
  | _ => false

/-- The trait that an operator asks of the type of its left operand, by its sentence and its row of the table: "Determine the trait corresponding to the operator according to the following table"
(types-and-traits.fls_rT6zpG3cYhaF). That has `core::ops::Mod` for `%`, which the library calls `Rem` (`docs/spec-issues/rust-slips.md`). -/
def traitOf : BinaryOp → List String × String
  /- "The type of the left operand of an addition expression shall implement the `core::ops::Add` trait" (expressions.fls_8imzo7agyx0k) "`+` | `core::ops::Add`" (types-and-traits.fls_hPZmcfQiNasT) -/
  | .add => (["ops", "Add"], "expressions.fls_8imzo7agyx0k")
  /- "The type of the left operand of a subtraction expression shall implement the `core::ops::Sub` trait" (expressions.fls_fjcv1nm8tlgf) "`-` | `core::ops::Sub`" (types-and-traits.fls_rgC3Iea5p9Kr) -/
  | .sub => (["ops", "Sub"], "expressions.fls_fjcv1nm8tlgf")
  /- "The type of the left operand of a multiplication expression shall implement the `core::ops::Mul` trait" (expressions.fls_hrml95g2txcj) "`*` | `core::ops::Mul`" (types-and-traits.fls_5jDBPymVKzDv) -/
  | .mul => (["ops", "Mul"], "expressions.fls_hrml95g2txcj")
  /- "The type of the left operand of a division expression shall implement the `core::ops::Div` trait" (expressions.fls_f1puss9t4btz) "`/` | `core::ops::Div`" (types-and-traits.fls_f21GNntBOxaz) -/
  | .div => (["ops", "Div"], "expressions.fls_f1puss9t4btz")
  /- "The type of the left operand of a remainder expression shall implement the `core::ops::Rem` trait" (expressions.fls_8fbhreyynhid) -/
  | .rem => (["ops", "Rem"], "expressions.fls_8fbhreyynhid")
  /- "The type of the left operand of a bit and expression shall implement the `core::ops::BitAnd` trait" (expressions.fls_cmowpfrcelke) "`&` | `core::ops::BitAnd`" (types-and-traits.fls_56J8BlLOuvr4) -/
  | .and => (["ops", "BitAnd"], "expressions.fls_cmowpfrcelke")
  /- "The type of the left operand of a bit or expression shall implement the `core::ops::BitOr` trait" (expressions.fls_oo2ynd8e1ys6) "`|` | `core::ops::BitOr`" (types-and-traits.fls_jK2pIVxOmtJ8) -/
  | .or => (["ops", "BitOr"], "expressions.fls_oo2ynd8e1ys6")
  /- "The type of the left operand of a bit xor expression shall implement the `core::ops::BitXor` trait" (expressions.fls_fnywefl9nty2) "`^` | `core::ops::BitXor`" (types-and-traits.fls_fjV22WcosNnt) -/
  | .xor => (["ops", "BitXor"], "expressions.fls_fnywefl9nty2")
  /- "The type of the left operand of a shift left expression shall implement the `core::ops::Shl` trait" (expressions.fls_1f4pc612f2a8) "`<<` | `core::ops::Shl`" (types-and-traits.fls_h3OVuCdsKPhV) -/
  | .shl => (["ops", "Shl"], "expressions.fls_1f4pc612f2a8")
  /- "The type of the left operand of a shift right expression shall implement the `core::ops::Shr` trait" (expressions.fls_onutb0b9p9zj) "`>>` | `core::ops::Shr`" (types-and-traits.fls_be2djziKJw3I) -/
  | .shr => (["ops", "Shr"], "expressions.fls_onutb0b9p9zj")
  /- "The type of the left operand of an equals expression shall implement the `core::cmp::PartialEq` trait" (expressions.fls_8echqk9po1cf) -/
  | .eq => (["cmp", "PartialEq"], "expressions.fls_8echqk9po1cf")
  /- "The type of the left operand of a not-equals expression shall implement the `core::cmp::PartialEq` trait" (expressions.fls_qzo1torhv5i3) -/
  | .ne => (["cmp", "PartialEq"], "expressions.fls_qzo1torhv5i3")
  /- "The type of the left operand of a less-than expression shall implement the `core::cmp::PartialOrd` trait" (expressions.fls_ynibdcke3etb) -/
  | .lt => (["cmp", "PartialOrd"], "expressions.fls_ynibdcke3etb")
  /- "The type of the left operand of a less-than-or-equals expression shall implement the `core::cmp::PartialOrd` trait" (expressions.fls_6dgfieyxdan0) -/
  | .le => (["cmp", "PartialOrd"], "expressions.fls_6dgfieyxdan0")
  /- "The type of the left operand of a greater-than expression shall implement the `core::cmp::PartialOrd` trait" (expressions.fls_x2s6ydvj5zyd) -/
  | .gt => (["cmp", "PartialOrd"], "expressions.fls_x2s6ydvj5zyd")
  /- "The type of the left operand of a greater-than-or-equals expression shall implement the `core::cmp::PartialOrd` trait" (expressions.fls_hholzcbp5u3n) -/
  | .ge => (["cmp", "PartialOrd"], "expressions.fls_hholzcbp5u3n")

/-- The same of the operators that also assign (types-and-traits.fls_QDWVv2nTufX7). "Introduce an obligation `L: $Trait<R>`, where `L` is the type of the assigned operand, `Trait` is the operator trait determined from the
table above, and `R` is the type of the modifying operand." (types-and-traits.fls_CVfHkJq1PixR) -/
def traitOfAssigning? : BinaryOp → Option (List String × String)
  /- "The type of the assigned operand of an addition assignment shall implement the `core::ops::AddAssign` trait" (expressions.fls_657knnsobdyu) "`+=` | `core::ops::AddAssign`" (types-and-traits.fls_b96Zca6oFn82) -/
  | .add => some (["ops", "AddAssign"], "expressions.fls_657knnsobdyu")
  /- "The type of the assigned operand of a subtraction assignment shall implement the `core::ops::SubAssign` trait" (expressions.fls_fjaz4m90cagr) "`-=` | `core::ops::SubAssign`" (types-and-traits.fls_07AIc06bGnZt) -/
  | .sub => some (["ops", "SubAssign"], "expressions.fls_fjaz4m90cagr")
  /- "The type of the assigned operand of a multiplication assignment shall implement the `core::ops::MulAssign` trait" (expressions.fls_8tbxq95x06yt) "`*=` | `core::ops::MulAssign`" (types-and-traits.fls_A36NBOl1FTCb) -/
  | .mul => some (["ops", "MulAssign"], "expressions.fls_8tbxq95x06yt")
  /- "The type of the assigned operand of a division assignment shall implement the `core::ops::DivAssign` trait" (expressions.fls_fbgwb3pdfgz) "`/=` | `core::ops::DivAssign`" (types-and-traits.fls_h3mmmIBR72kV) -/
  | .div => some (["ops", "DivAssign"], "expressions.fls_fbgwb3pdfgz")
  /- "The type of the assigned operand of a remainder assignment shall implement the `core::ops::RemAssign` trait" (expressions.fls_9oy9zo3x3fy3) -/
  | .rem => some (["ops", "RemAssign"], "expressions.fls_9oy9zo3x3fy3")
  /- "The type of the assigned operand of a bit and assignment shall implement the `core::ops::BitAndAssign` trait" (expressions.fls_m942dwwmr2cl) "`&=` | `core::ops::BitAndAssign`" (types-and-traits.fls_lUg26vFuSePP) -/
  | .and => some (["ops", "BitAndAssign"], "expressions.fls_m942dwwmr2cl")
  /- "The type of the assigned operand of a bit or assignment shall implement the `core::ops::BitOrAssign` trait" (expressions.fls_np33oqrz33mp) "`|=` | `core::ops::BitOrAssign`" (types-and-traits.fls_21ay7EUUUmhx) -/
  | .or => some (["ops", "BitOrAssign"], "expressions.fls_np33oqrz33mp")
  /- "The type of the assigned operand of a bit xor assignment shall implement the `core::ops::BitXorAssign` trait" (expressions.fls_atdpr8be2o2r) "`^=` | `core::ops::BitXorAssign`" (types-and-traits.fls_8VgAhOgDOk0y) -/
  | .xor => some (["ops", "BitXorAssign"], "expressions.fls_atdpr8be2o2r")
  /- "The type of the assigned operand of a shift left assignment shall implement the `core::ops::ShlAssign` trait" (expressions.fls_pdgj2xekdead) "`<<=` | `core::ops::ShlAssign`" (types-and-traits.fls_OVVY9CE0pGtJ) -/
  | .shl => some (["ops", "ShlAssign"], "expressions.fls_pdgj2xekdead")
  /- "The type of the assigned operand of a shift right assignment shall implement the `core::ops::ShrAssign` trait" (expressions.fls_4uoi6k8r7mvc) "`>>=` | `core::ops::ShrAssign`" (types-and-traits.fls_FojOvB6l3lAh) -/
  | .shr => some (["ops", "ShrAssign"], "expressions.fls_4uoi6k8r7mvc")
  | _ => none

/-- Ask of a type that it implements a trait of the library, by the rule that says so. -/
def needs (place : Nat) (type : Typ) (trait : List String) (rule : String) (args : List Typ := []) : I Unit := do
  match traitOfLibrary? (← get).world trait with
  | some trait => modify fun own => { own with obligations := { type, trait, place, rule, args } :: own.obligations }
  | none => leaveOpen rule

/-- A type of a literal (expr.literal). -/
def typeOfLiteral (type : LiteralType) : I Typ := do
  match type with
  /- "Values of this type may be created using a literal expression using the keywords `true` and `false` corresponding to the value of the same name." (type.bool.literal) -/
  | .bool => return .bool
  | .char => return .char
  /- "If the token has a suffix, the suffix must be the name of one of the primitive integer types … and the expression has that type." (expr.literal.int.suffix) -/
  | .int kind => return .int kind
  | .float width => return .float width
  | .str => return .reference false .str
  | .bytes count => return .reference false (.array (.int ⟨8, false⟩) count)
  /- "If the token has no suffix, the expression's type is determined by type inference" (expr.literal.int.infer). -/
  | .someInt => fresh .integer
  | .someFloat => fresh .float
  | .cStr => unwritten "expr.literal.c-string.type"

/-- How a variable of a pattern is bound that doesn't say it (patterns.ident.binding.default-mode). -/
inductive Mode where
  /-- "The default binding mode starts in "move" mode which uses move semantics." (patterns.ident.binding.move) -/
  | move
  | ref (isMut : Bool)

/-- "References will set the default binding mode to `ref`" (patterns.ident.binding.ref), and "Mutable references will set the mode to `ref mut` unless the mode is already `ref` in which case it remains `ref`"
(patterns.ident.binding.ref-mut). -/
def Mode.behind (isMut : Bool) : Mode → Mode
  | .ref false => .ref false
  | _ => .ref isMut

/-- "The expected type of a pattern is the type the pattern is being matched against." (patterns.fls_cma5t8waon0x) Gives the type of each variable. "When matching a pattern, the compiler starts from the outside of the
pattern and works inwards." (patterns.ident.binding.top-down) -/
def pattern : (most : Nat) → Pat → Typ → (mode : Mode := .move) → I Unit
  | 0, _, _, _ => leaveOpen "patterns.intro"
  | most + 1, own, type, mode => do
    let keep (id : LocalId) (type : Typ) : I Unit := modify fun own => { own with locals := own.locals.set! id type }
    match own.is, ← head type with
    | .wildcard, _ | .rest, _ => return
    | .variable id reference isMut inner, type =>
      match mode, reference with
      | .move, none => keep id type
      | .move, some isMut => keep id (.reference isMut type)
      | .ref isMutable, none => if isMut then leaveOpen "patterns.ident.binding.mode-limitations-binding-edition2024" else keep id (.reference isMutable type)
      | .ref _, some _ => leaveOpen "patterns.ident.binding.mode-limitations-binding-edition2024"
      if let some inner := inner then pattern most inner type mode
    | .literal _ _ .str, .reference _ .str => return
    | .literal _ _ (.bytes _), _ => leaveOpen "patterns.literal.literal-pattern"
    | .any these, type => for one in these do pattern most one type mode
    | .literal .., .reference isMut to | .tuple _, .reference isMut to =>
      /- "Each time a reference is matched using a non-reference pattern, it will automatically dereference the value and update the default binding mode." (patterns.ident.binding.auto-deref) "If the automatically
      dereferenced value is still a reference, it is dereferenced and this process repeats." (patterns.ident.binding.nested-references) -/
      pattern most own to (mode.behind isMut)
    | .literal _ _ kind, type => unify deep own.offset (← typeOfLiteral kind) type
    | .tuple parts, type =>
      if parts.any (·.is matches .rest) then leaveOpen "patterns.tuple.rest-syntax"
      else
        let types ← match type with
          | .tuple types => if types.length == parts.length then pure types else parts.mapM fun _ => fresh
          | _ => parts.mapM fun _ => fresh
        unify deep own.offset (.tuple types) type
        for (one, type) in parts.zip types do pattern most one type mode
    | _, _ => leaveOpen "patterns.intro"

/-- "These expressions are paths which refer to local variables, static variables, dereferences (`*expr`), array indexing expressions (`expr[expr]`), field references (`expr.f`) and parenthesized place expressions."
(expr.place-value.place-expr-kinds) -/
def isPlace (own : Expr) : I Bool := do
  match own.is with
  | .local _ | .dereference _ | .index .. | .field .. => return true
  | .path (.resolved (.item id) _ []) => return ((← kindOfItem id) matches .static)
  | _ => return false

/-- What needs an unsafe context, by the rule that says so: "An unsafe context is either an unsafe block or an unsafe function." (glossary.unsafe-context) -/
def needsUnsafe (rule : String) (place : Nat) : I Unit := do
  if !(← get).isUnsafe then refuse rule place

/-- The item that a path of values leads to, with the types that its last segment gives. -/
def valueAt (place : Nat) (ref : Ref) (own : List Segment) : I TExpr := do
  match ref with
  | .item id => match ← kindOfItem id, ← declaredOf id with
    | .const, some (.const _ type) => return .mk place (← typeOf deep type) (.const id)
    | .static, some (.static type isMut) =>
      /- "A path expression that resolves to a mutable static shall require unsafe context." (expressions.fls_gz67ju6l7uhn) -/
      if isMut then needsUnsafe "expressions.fls_gz67ju6l7uhn" place
      return .mk place (← typeOf deep type) (.static id)
    | .function, some (.function generics _) =>
      let args ← argumentsFor generics (← givenTypes deep own)
      oblige place generics args
      return .mk place (.function id args) .isOpen
    | _, _ => opened "expr.path.intro" place
  | .ctor id => match ← declaredOf id with
    | some (.data generics #[one]) =>
      let args ← argumentsFor generics (← givenTypes deep own)
      oblige place generics args
      if (← kindOfItem id) matches .struct then
        return .mk place (if one.shape == .unit then .data id args else .function id args) (if one.shape == .unit then .data id [] else .isOpen)
      opened "expr.path.intro" place
    | _ => opened "expr.path.intro" place
  | _ => opened "expr.path.intro" place

/-- What an associated item of a type is, by its name: "Inherent implementations associate the contained items to the implementing type", and the path to one "is any path to the implementing type, followed by
the associated item's identifier as the final path component" (items.impl.inherent.associated-items/1, items.impl.inherent.associated-item-path/1). "For each inherent implementation in the set of inherent
implementations of the trait or type where the implementing type unifies with the trait or type", "Try to locate a visible constant or a visible function in the inherent implementation whose name matches"
(entities-and-resolution.fls_bcqe13q696zg/1, entities-and-resolution.fls_3sceutaqpqha/1). "Associated items are not scoped and can only be referred to by using a path leading from the type or trait they are
associated with" (names.scopes.associated-items.scope/1), and a name that none of them has refers to nothing: "constructors are not associated to the type (e.g. `bool::true`)"
(type.bool.use-in-lazy-operator/3). Those of traits aren't written yet, nor those of an implementation with parameters. -/
def associatedOf (place : Nat) (type : Typ) (name : Ident) (own : List Segment) : I TExpr := do
  if !(type.isScalar || type matches .data ..) then return ← opened "names.resolution.type-relative" place
  let world := (← get).world
  /- "Variant constructors are similar to struct definitions, and can be referenced by a path from the enumeration name" (items.enum.constructor-names/1), by `Self` too. Values of enums aren't written yet. -/
  if let .data id _ := type then
    if (world.items[id]!).children.any fun child => (world.items[child]!).kind == .variant && (world.items[child]!).name.name == name.name then return ← opened "items.enum.constructor-names" place
  let mut mayBeElsewhere := false
  let mut hidden := false
  for (item, id) in world.items.zipIdx do
    if item.name.name == name.name then
      if let some owner := item.owner then
        match (world.items[owner]!).kind with
        | .impl => match ← declaredOf owner with
          | some (.impl generics _ _ _ none of) =>
            let of ← typeOf deep of
            if !(← mayBe of type) then continue
            if !generics.params.isEmpty || !(← same of type) then mayBeElsewhere := true
            else if !(world.isVisible item.vis (← get).module) then hidden := true
            else return ← valueAt place (.item id) own
          | _ => mayBeElsewhere := true
        | .trait _ | .traitAlias => mayBeElsewhere := true
        | _ => pure ()
  if mayBeElsewhere then return ← opened "names.resolution.type-relative" place
  /- "An item is private … may be accessed by the current module and its descendants." (vis.access) -/
  if hidden then refuse "vis.access" place
  refuse "names.scopes.associated-items.scope" place

/-- Read something in an unsafe context, if that is one. -/
def inside {α : Type} (isUnsafe : Bool) (own : I α) : I α := do
  let before := (← get).isUnsafe
  modify fun own => { own with isUnsafe := before || isUnsafe }
  let found ← own
  modify fun own => { own with isUnsafe := before }
  return found

/-- "A field expression is a place expression that evaluates to the location of a field of a struct or union." (expr.field.intro) -/
def fieldIn (place : Nat) (of : TExpr) (name : Ident) (isWritten : Bool) : I TExpr := do
  match ← head of.type with
  | .tuple types => match (name.name.toNat?).bind fun i => (types[i]?).map (·, i) with
    | some (type, i) => return .mk place type (.field of i)
    | none => opened "expr.tuple-index.result" place
  | .data item args => match ((← fieldsOf item args).getD []).zipIdx.find? (·.1.1 == name.name) with
    | some ((_, type), i) =>
      /- "Consequently, all reads of union fields have to be placed in `unsafe` blocks" (items.union.fields.read-safety). -/
      if !isWritten && (← kindOfItem item) matches .union then needsUnsafe "items.union.fields.read-safety" place
      return .mk place type (.field of i)
    | none => opened "expr.field.intro" place
  | _ => opened "expr.field.intro" place

/-- What an operator asks of its operands that gives a value and assigns it. -/
def assigning (place : Nat) (op : BinaryOp) (to value : Typ) : I Unit := do
  match ← head to, ← head value with
  | .var _, _ | .unknown, _ => leaveOpen "expr.compound-assign.behavior"
  | to, value =>
    if !to.isScalar then
      if let some (trait, rule) := traitOfAssigning? op then needs place to trait rule [value]
    else if !hasOperator op to then refuse "expr.arith-logic.behavior" place

mutual
/-- "Type inference of expressions may incorporate an expected type, derived from the context the expression appears in." (types-and-traits.fls_J6ydUCCJp1Sn/1) "If the expression is a coercion site or a coercion-propagating expression, the type derived via type inference may be coerced to the
expected type. If no type coercion to the expected type is possible, or the expression is not a coercion site or a coercion-propagating expression, the inferred expression type is unified with the expected type."
(types-and-traits.fls_J6ydUCCJp1Sn/2, types-and-traits.fls_J6ydUCCJp1Sn/3) -/
def expr : (most : Nat) → Expr → Option Typ → I TExpr
  | 0, own, _ => opened "expr.intro" own.offset
  | most + 1, own, expected => do
    /- Nothing is expected as long as nobody knows what. -/
    let isKnown ← match expected with
      | some wanted => pure (!((← head wanted) matches .var _))
      | none => pure false
    let found ← plain most own (if isKnown then expected else none)
    /- "Any expression of type `!` is a diverging expression." (divergence.never) -/
    if (← head found.type) matches .never then diverge
    if let some wanted := expected then
      if ← coerce own.offset found.type wanted then return .mk own.offset wanted (.coerced found)
    return found
termination_by structural most => most

def exprs : (most : Nat) → List Expr → I (List TExpr)
  | most + 1, one :: rest => return (← expr most one none) :: (← exprs most rest)
  | _, _ => return []
termination_by structural most => most

/-- An operand that has to have this type by the rule that says so. -/
def operand : (most : Nat) → (rule : String) → Expr → Typ → I TExpr
  | 0, _, own, _ => opened "expr.intro" own.offset
  | most + 1, rule, own, wanted => do
    let found ← expr most own none
    if ← under rule (coerce own.offset found.type wanted) then return .mk own.offset wanted (.coerced found)
    return found
termination_by structural most => most

/-- The values that go to parameters or fields of these types: "Arguments for function calls" (coerce.site.argument/1) and "Instantiations of struct, union, or enum variant fields" (coerce.site.constructor/1) are coercion
sites. "The value being coerced is the actual parameter, and it is coerced to the type of the formal parameter." (coerce.site.argument) -/
def valuesFor : (most : Nat) → List Expr → List Typ → I (List TExpr)
  | most + 1, one :: rest, type :: types => return (← expr most one (some type)) :: (← valuesFor most rest types)
  | most + 1, one :: rest, [] => return (← expr most one none) :: (← valuesFor most rest [])
  | _, _, _ => return []
termination_by structural most => most

def plain : (most : Nat) → Expr → Option Typ → I TExpr
  | 0, own, _ => opened "expr.intro" own.offset
  | most + 1, own, expected => do
    let place := own.offset
    modify fun own => { own with here := place }
    let node (type : Typ) (is : TIs) : I TExpr := return .mk place type is
    match own.is with
    | .literal value type =>
      node (← typeOfLiteral type) (match value with
        | .bool value => .bool value
        | .char value => .char value
        | .int value => .int value
        | .float .. => .float
        | _ => .isOpen)
    | .local id => node (((← get).locals[id]?).getD .unknown) (.local id)
    | .path (.resolved (.primitive name) _ [one]) => match primitive? name with
      | some type => associatedOf place type one.name [one]
      | none => opened "names.resolution.type-relative" place
    | .path (.resolved (.item id) own [one]) => match ← kindOfItem id with
      | .struct | .union | .enum _ => associatedOf place (← typeOf deep (.path (.resolved (.item id) own []))) one.name [one]
      | _ => opened "names.resolution.type-relative" place
    | .path (.resolved (.selfOf id) own [one]) => associatedOf place (← typeOf deep (.path (.resolved (.selfOf id) own []))) one.name [one]
    | .path (.resolved ref segments []) => valueAt place ref segments
    /- "`!` | Bitwise NOT | Logical NOT" and "`-` | Negation* | | Negation", where "Only for signed integer types" (expr.negate.results). -/
    | .not of =>
      let of ← expr most of none
      let type ← head of.type
      match type with
      | .bool | .int _ => node type (.not of)
      | .var id => if (← kindOf id) == .integer then node type (.not of) else opened "expr.negate.results" place
      | _ =>
        if type.isScalar then refuse "expr.negate.results" place
        /- "The type of the operand of a negation expression with a `BitwiseNegationOperator` shall implement the `core::ops::Not` trait." (expressions.fls_plcut8vzdwox) "`!` | `core::ops::Not`" (types-and-traits.fls_zRdxowO4eDMN) -/
        needs place type ["ops", "Not"] "expressions.fls_plcut8vzdwox"
        opened "expr.negate.results" place
    | .negate of =>
      let isLiteral := of.is matches .literal ..
      let of ← expr most of none
      let type ← head of.type
      match type with
      | .int ⟨_, true⟩ | .float _ => node type (.negate isLiteral of)
      | .var id =>
        if ![VarKind.integer, .float].contains (← kindOf id) then return ← opened "expr.negate.results" place
        modify fun own => { own with negated := (place, type) :: own.negated }
        node type (.negate isLiteral of)
      | _ =>
        if type.isScalar then refuse "expr.negate.results" place
        /- "The type of the operand of a negation expression with a `SignNegationOperator` shall implement the `core::ops::Neg` trait." (expressions.fls_3m4mgqnzqhri) "`-` | `core::ops::Neg`" (types-and-traits.fls_IoceMi7HfqsK) -/
        needs place type ["ops", "Neg"] "expressions.fls_3m4mgqnzqhri"
        opened "expr.negate.results" place
    /- "The operators `||` and `&&` may be applied to operands of boolean type" (expr.bool-logic.intro), which is that of "the operands in lazy boolean operator expressions" (type.bool.use-in-lazy-operator/1). The right one is only evaluated if the left one doesn't decide (expr.bool-logic.conditional-evaluation). -/
    | .lazy isAnd left right =>
      let left ← operand most "expr.bool-logic.intro" left .bool
      let (right, _) ← aside (operand most "expr.bool-logic.intro" right .bool)
      node .bool (.lazy isAnd left right)
    | .binary op left right => binary most place op left right
    | .if condition consequent alternative _ =>
      /- "Condition operands must be either an Expression with a boolean type or a conditional `let` match" (expr.if.condition), so that is the type of "the condition operand in if expressions and while expressions"
      (type.bool.use-in-condition/1). -/
      let condition ← operand most "expr.if.condition" condition .bool
      branches most place condition consequent alternative expected
    | .let own scrutinee =>
      let scrutinee ← expr most scrutinee none
      pattern deep own scrutinee.type
      node .bool .isOpen
    | .block label own => block most place label own expected
    /- "A const block" is a const context (const-eval.const-context.block). -/
    | .constant own =>
      let before := (← get).isConst
      modify fun own => { own with isConst := true }
      let found ← block most place none own expected
      modify fun own => { own with isConst := before }
      return found
    | .loop id body => loop most place id body expected
    | .match scrutinee arms =>
      let scrutinee ← expr most scrutinee none
      /- "The patterns of all match arms without a match arm guard taken together shall exhaustively match the subject expression's type." (expressions.fls_e02um1gb89d0) -/
      modify fun own => { own with matchings := { place, type := scrutinee.type, arms := arms.map fun | .mk own condition _ => (own, condition.isSome) } :: own.matchings }
      let before := (← get).isDiverging
      let (type, isDiverging) ← armsOf most place scrutinee.type arms expected .never true
      modify fun own => { own with isDiverging := before || isDiverging }
      node type .isOpen
    /- "A `return` expression is diverging and has a type of `!`." (expr.return.diverging) -/
    | .return value =>
      let wanted := (← get).result
      match value with
      | some value => discard (expr most value (some wanted))
      | none => unify deep place .unit wanted
      diverge
      node .never .isOpen
    /- "A `break` expression is diverging and has a type of `!`." (expr.loop.break.diverging) "A `break` without an expression is equivalent to `break ()`." (expr.loop.break-value.implicit-value) -/
    | .break id value =>
      let (wanted, sofar) := ((← get).breaks.lookup id).getD (none, .unknown)
      let type ← match value with
        | some value => TExpr.type <$> expr most value wanted
        | none =>
          if let some wanted := wanted then unify deep place .unit wanted
          pure Typ.unit
      /- "To find the common type for an `loop` expression with break expressions among the break operands" (coerce.least-upper-bound.intro/8), and "for a labeled block expression among the break operands and the final
      block operand" (coerce.least-upper-bound.intro/7). -/
      let type ← match wanted with
        | some wanted => pure wanted
        | none => join place sofar type
      modify fun own => { own with breaks := own.breaks.map fun one => if one.1 == id then (id, wanted, type) else one }
      modify fun own => { own with broken := id :: own.broken }
      diverge
      node .never .isOpen
    | .continue _ =>
      diverge
      node .never .isOpen
    | .tuple items =>
      let wanted ← match expected with
        | some wanted => match ← head wanted with
          | .tuple types => pure types
          | _ => pure []
        | none => pure []
      /- "Each sub-expression is a coercion site to the respective type" (coerce.site.tuple), and has that type then. -/
      let isWanted := wanted.length == items.length
      let items ← valuesFor most items (if isWanted then wanted else [])
      node (.tuple (if isWanted then wanted else items.map (·.type))) (.tuple items)
    | .array items =>
      let wanted ← match expected with
        | some wanted => match ← head wanted with
          | .array of _ => pure (some of)
          | _ => pure none
        | none => pure none
      match wanted with
      | some of =>
        let items ← valuesFor most items (items.map fun _ => of)
        node (.array of items.length) (.array items)
      /- "An array expression using an array element constructor is inferred by attempting a least upper bound coercion from each element type to the expected type. If no such type coercion is possible, all element types are unified instead." (types-and-traits.fls_0eATa6RtDNtA) "To find the common
      type for array elements" (coerce.least-upper-bound.intro/6). -/
      | none =>
        let items ← exprs most items
        let first ← fresh
        let of ← items.foldlM (fun sofar one => join place sofar one.type) (match items with
          | one :: _ => one.type
          | [] => first)
        node (.array of items.length) (.array (← items.mapM fun one => return if ← same one.type of then one else .mk place of (.coerced one)))
    | .index of by' =>
      let of ← expr most of none
      let by' ← expr most by' none
      match ← head of.type, ← head by'.type with
      /- "Array and slice-typed values can be indexed by writing a square-bracket-enclosed expression of type `usize` (the index) after them." (expr.array.index.array) -/
      | .array type _, .int _ | .array type _, .var _ | .slice type, .int _ | .slice type, .var _ =>
        under "expr.array.index.array" (unify deep place by'.type (.int ⟨0, false⟩))
        node type (.index of by')
      /- "For other types an index expression `a[b]` is equivalent to `*std::ops::Index::index(&a, b)`" (expr.array.index.trait), and no primitive type has that. -/
      | type, _ => if type.isScalar then refuse "expr.array.index.trait" place else opened "expr.array.index.trait" place
    | .field of name => fieldIn place (← expr most of none) name false
    | .struct (.resolved (.item id) segments []) fields .none =>
      let some (.data generics _) ← declaredOf id | opened "expr.struct.intro" place
      let args ← argumentsFor generics (← givenTypes deep segments)
      oblige place generics args
      let some types ← fieldsOf id args | opened "expr.struct.intro" place
      let values ← valuesFor most (fields.map fun | .mk _ value => value) (fields.map fun | .mk name _ => (types.lookup name.name).getD .unknown)
      let numbers := fields.filterMap fun | .mk name _ => types.findIdx? (·.1 == name.name)
      node (.data id args) (if numbers.length == fields.length then .data id (numbers.zip values) else .isOpen)
    | .call function arguments => call most place function arguments
    /- "An assignment expression is inferred by unifying the type of its assignee operand with the type of its value operand" (types-and-traits.fls_SZmiJjI43fQL), and its type is `()` (expr.assign.evaluation). -/
    | .assign to value =>
      let to ← assignee most to
      discard (expr most value (some to.type))
      node .unit .isOpen
    | .assignWith op to value =>
      let to ← assignee most to
      let value ← expr most value none
      assigning place op to.type value.type
      node .unit .isOpen
    | .cast of to =>
      discard (expr most of none)
      node (← typeOf deep to) .isOpen
    | .borrow isMut of =>
      let of ← expr most of none
      node (.reference isMut of.type) .isOpen
    /- "`[a; b]` creates an array containing `b` copies of the value of `a`" (expr.array.repeat-behavior), and "the repeated sub-expression is a coercion site for coercion to type `U`" (coerce.site.repeat). -/
    | .repeated item (.literal (.int length) _ false) =>
      let wanted ← match expected with
        | some wanted => match ← head wanted with
          | .array of _ => pure (some of)
          | _ => pure none
        | none => pure none
      let item ← expr most item wanted
      node (.array item.type length) (.repeated item length)
    /- "When applied to a pointer or `Box`, it denotes the pointed-to location." (expr.deref.result) -/
    | .dereference of =>
      let of ← expr most of none
      match ← head of.type with
      | .reference _ to => node to .isOpen
      | .pointer _ to =>
        /- "Dereferencing a raw pointer requires `unsafe`." (expr.deref.safety) -/
        needsUnsafe "expr.deref.safety" place
        node to .isOpen
      | type => if type.isScalar then refuse "expr.deref.traits" place else opened "expr.deref.traits" place
    | .method receiver _ arguments =>
      discard (exprs most (receiver :: arguments))
      opened "expr.method.intro" place
    | _ => opened "expr.intro" place
termination_by structural most => most

/-- The left side of an assignment: "writes to union fields are safe, since they just overwrite arbitrary data" (items.union.fields.write-safety). -/
def assignee : (most : Nat) → Expr → I TExpr
  | 0, own => opened "expr.assign.behavior" own.offset
  | most + 1, own => match own.is with
    | .field of name => do fieldIn own.offset (← assignee most of) name true
    | _ => expr most own none
termination_by structural most => most

/-- Operators with two operands, which evaluate both. -/
def binary : (most : Nat) → (place : Nat) → BinaryOp → Expr → Expr → I TExpr
  | 0, place, _, _, _ => opened "expr.arith-logic.intro" place
  | most + 1, place, op, left, right => do
    let left ← expr most left none
    let right ← expr most right none
    let isPrimitive (type : Typ) : I Bool := do
      match type with
      | .var id => return [VarKind.integer, .float].contains (← kindOf id)
      | type => return type.isScalar
    let (one, other) := (← head left.type, ← head right.type)
    let areBoth := (← isPrimitive one) && (← isPrimitive other)
    let isKnown := match one with
      | .var _ | .unknown | .param _ => false
      | _ => true
    /- "A comparison expression is inferred by introducing an obligation `L: PartialEq<R>`, where `L` is the type of the left operand, and `R` is the type of the right operand. The type of the expression is `bool`."
    (types-and-traits.fls_YppNCEPMYqWJ) For `<`, `<=`, `>` and `>=` the trait is `PartialOrd`, as the sentences about these have it. -/
    if op.isComparison then
      if areBoth then
        under "expr.cmp.behavior" (unify deep place other one)
        return .mk place .bool (.binary op left right)
      if isKnown && !one.isScalar then needs place one (traitOf op).1 (traitOf op).2 [other]
      return .mk place .bool .isOpen
    if !areBoth then
      if isKnown && !one.isScalar then needs place one (traitOf op).1 (traitOf op).2 [other]
      return ← opened "expr.arith-logic.behavior" place
    /- The two operands of a shift can be of two integer types. -/
    if op == .shl || op == .shr then
      let isInteger (type : Typ) : I Bool := do
        match type with
        | .var id => return (← kindOf id) == .integer
        | type => return type matches .int _
      if !(← isInteger one) || !(← isInteger other) then refuse "expr.arith-logic.behavior" place
      return .mk place one (.binary op left right)
    /- Each line of the table is about two operands of one type. -/
    under "expr.arith-logic.behavior" (unify deep place other one)
    let type ← head one
    if !(type matches .var _) && !hasOperator op type then refuse "expr.arith-logic.behavior" place
    return .mk place type (.binary op left right)
termination_by structural most => most

/-- "An if expression is inferred by inferring its subject expression with an expected type of `bool`, then inferring its block expression with the expected type of the if expression. Then, if the if expression has an else
expression, apply the inference rules below to it." (types-and-traits.fls_0HHC1iOk5dwz) "If the else expression has a block expression, infer the block expression with the expected type of the if expression or if let
expression." (types-and-traits.fls_KRQxdSav1KBA) "An `if` expression must have the same type in all situations" (expr.if.type), and has `()` "if no block is evaluated" (expr.if.result). "An `if` expression diverges if either the condition expression diverges or
if all arms diverge." (expr.if.diverging) -/
def branches : (most : Nat) → (place : Nat) → TExpr → Expr → Option Expr → Option Typ → I TExpr
  | 0, place, _, _, _, _ => opened "expr.if.intro" place
  | most + 1, place, condition, consequent, alternative, expected => do
    match alternative with
    | none =>
      let (consequent, _) ← aside (operand most "expr.if.type" consequent .unit)
      return .mk place .unit (.if condition consequent none)
    | some alternative =>
      let (consequent, one) ← aside (expr most consequent expected)
      let (alternative, other) ← aside (expr most alternative expected)
      if one && other then diverge
      let type ← under "expr.if.type" (join place consequent.type alternative.type)
      return .mk place type (.if condition consequent (some alternative))
termination_by structural most => most

/-- The type of all arms, "the least upper bound of the individual match arms" (expr.match.type), and whether all diverge: "If either the scrutinee expression or all of the match arms diverge, then the entire `match` expression also diverges" (expr.match.diverging), and "If
there are no match arms, then the `match` expression is diverging and the type is `!`" (expr.match.empty). -/
def armsOf : (most : Nat) → (place : Nat) → (scrutinee : Typ) → List Arm → Option Typ → (sofar : Typ) → (isDiverging : Bool) → I (Typ × Bool)
  | most + 1, place, scrutinee, .mk own condition body :: rest, expected, sofar, isDiverging => do
    /- "The scrutinee expression and the patterns must have the same type." (expr.match.scrutinee-constraint) -/
    under "expr.match.scrutinee-constraint" (pattern deep own scrutinee)
    /- "Pattern guards appear after the pattern following the `if` keyword and consist of an Expression with a boolean type or a conditional `let` match." (expr.match.guard.condition) "Infer each match arm guard operand and each match arm guard condition operand with expected type `bool`." (types-and-traits.fls_st9onPgDrc8y) -/
    if let some condition := condition then discard (aside (operand most "expr.match.guard.condition" condition .bool))
    /- "Infer the match arm body of every match arm with the expected type of the match expression." (types-and-traits.fls_F999gqcBfff9) -/
    let (body, one) ← aside (expr most body expected)
    let type ← under "expr.match.type" (join place sofar body.type)
    armsOf most place scrutinee rest expected type (isDiverging && one)
  | _, _, _, _, _, sofar, isDiverging => return (sofar, isDiverging)
termination_by structural most => most

/-- "A `loop` expression without an associated `break` expression is diverging and has type `!`" (expr.loop.infinite.diverging), and with one it "must have type compatible with the value of the `break` expression(s)"
(expr.loop.infinite.break). `while c { … }` is written as `loop { if c { … } else break }`. -/
def loop : (most : Nat) → (place : Nat) → LabelId → Block → Option Typ → I TExpr
  | 0, place, _, _, _ => opened "expr.loop.intro" place
  | most + 1, place, id, body, expected => do
    modify fun own => { own with breaks := (id, expected, .never) :: own.breaks }
    let (_, _) ← aside (match body with
      | .mk false [] (some (.mk _ (.if condition inside (some (.mk _ (.break _ none))) _))) _ _ _ => do
        /- "Condition operands must be either an Expression with a boolean type or a conditional `let` match." (expr.loop.while.condition) -/
        discard (operand most "expr.loop.while.condition" condition .bool)
        discard (operand most "expr.loop.while.eval" inside .unit)
        modify fun own => { own with broken := id :: own.broken, breaks := own.breaks.map fun one => if one.1 == id then (id, none, .unit) else one }
      | own => discard (block most place none own (some .unit)))
    let own ← get
    if own.broken.contains id then return .mk place (((own.breaks.lookup id).map (·.2)).getD .unknown) .isOpen
    diverge
    return .mk place .never .isOpen
termination_by structural most => most

/-- "When a block contains a final operand, the block has the type and value of that final operand." (expr.block.value-trailing-expr) Without one it "has unit type and unit value" (expr.block.value-no-trailing-expr),
and "When a block does not contain a final operand and the block diverges, the block has the never type and has no final value" (expr.block.value-diverges-no-trailing-expr). -/
def block : (most : Nat) → (place : Nat) → Option LabelId → Block → Option Typ → I TExpr
  | 0, place, _, _, _ => opened "expr.block.intro" place
  | most + 1, place, label, .mk isUnsafe statements result _ _ _, expected => inside isUnsafe do
    if let some id := label then modify fun own => { own with breaks := (id, expected, .never) :: own.breaks }
    let statements ← statementsOf most statements
    let found : TExpr ← match result with
      | some own =>
        let own ← expr most own expected
        pure (TExpr.mk place own.type (.block statements (some own)))
      | none =>
        let own ← get
        let type := if own.isDiverging then Typ.never else if own.mayDiverge then .unknown else .unit
        if let some wanted := expected then discard (under "expr.block.value-no-trailing-expr" (coerce place type wanted))
        pure (TExpr.mk place type (.block statements none))
    match label with
    | some id =>
      if (← get).broken.contains id then
        let sofar := (((← get).breaks.lookup id).map (·.2)).getD .unknown
        let type ← join place sofar found.type
        modify fun own => { own with isDiverging := false }
        return .mk place type .isOpen
      return found
    | none => return found
termination_by structural most => most

def statementsOf : (most : Nat) → List Stmt → I (List TStmt)
  | most + 1, one :: rest => do
    let own ← match one with
      | .let own type initializer otherwise _ =>
        /- "If the let statement has a type ascription, unify that type with the type of the pattern." (types-and-traits.fls_Kv0dzoMODtdy) -/
        let type ← match type with
          | some type => some <$> typeOf deep type
          | none => pure none
        /- "If the let statement has a let initializer, apply the expression inference rules … to the contained expression, with the expected type set to the type of the pattern." (types-and-traits.fls_5v6TR7oqOwFM) -/
        let type ← match type with
          | some type => pure type
          | none => fresh
        let before := (← get).isDiverging
        let value ← initializer.mapM fun value => expr most value (some type)
        /- "… unless that expression is a place expression that is not read from" (expr.block.diverging): "Assignment to `_` means the place is not read." -/
        let isRead ← match own.is, initializer with
          | .wildcard, some own => pure !(← isPlace own)
          | _, _ => pure true
        if !isRead then modify fun own => { own with isDiverging := before }
        pattern deep own type
        /- "If the let statement has a let initializer with a block expression, apply the expression inference rules … to the contained block expression, with the expected type set to the never type." (types-and-traits.fls_Gwx0Kfx68DXL) -/
        if let some otherwise := otherwise then discard (aside (block most own.offset none otherwise (some .never)))
        pure (match own.is with
          | .variable id none _ none => TStmt.let (some id) value
          | .wildcard => TStmt.let none value
          | _ => TStmt.expr (.mk own.offset .unknown .isOpen))
      | .expr own true => TStmt.expr <$> expr most own none
      /- "Expression statements apply the expression inference rules outlined below to the related expression, with the expected type set to the unit type if the expression statement lacks the character 0x3B (semicolon)"
      (types-and-traits.fls_97Fxlv2KN6QF). "The type of ExpressionWithBlock expressions when used as statements must be the unit type." (statement.expr.constraint-block/1) "When the trailing semicolon is omitted, the result must be type `()`."
      (statement.expr.constraint-block/3) -/
      | .expr own false => TStmt.expr <$> operand most "statement.expr.constraint-block" own .unit
    return own :: (← statementsOf most rest)
  | _, _ => return []
termination_by structural most => most

/-- "The number of argument operands shall be equal to the number of fields or function parameters of the callee type." (expressions.fls_jTMQa6AJSMpE) -/
def call : (most : Nat) → (place : Nat) → Expr → List Expr → I TExpr
  | 0, place, _, _ => opened "expr.call.intro" place
  | most + 1, place, function, arguments => do
    let function ← expr most function none
    let other : I TExpr := do
      discard (exprs most arguments)
      opened "expr.call.trait" place
    match ← head function.type with
    | .function id args =>
      let (params, result, isVariadic, isCalled) ← match ← declaredOf id with
        | some (.function generics own) =>
          /- "Such a function … can only be called from inside an `unsafe` block" (unsafe.fn.safety), and what stands in an external block without `safe` is one (expressions.fls_8ljrgdept7s8). -/
          if own.isUnsafe || (((← get).world.items[id]!).isForeign && !own.isSafe) then needsUnsafe "expressions.fls_8ljrgdept7s8" place
          /- "Calls of const functions and const methods" are constant expressions (const-eval.const-expr.const-fn), and "Expressions in a const context must be constant expressions" (const-eval.const-expr.const-context). -/
          if (← get).isConst && !own.isConst then refuse "const-eval.const-expr.const-fn" place
          if own.isAsync || generics.before != 0 || own.selfParam.isSome then return ← other
          pure (← own.params.mapM (typeOf deep), ← typeOf deep own.result, own.isVariadic, true)
        | some (.data _ #[_]) => match ← fieldsOf id args with
          | some fields => pure (fields.map (·.2), Typ.data id args, false, false)
          | none => return ← other
        | _ => return ← other
      let isRight := arguments.length == params.length || (isVariadic && params.length ≤ arguments.length)
      if !isRight then refuse "expressions.fls_jTMQa6AJSMpE" place
      let arguments ← valuesFor most arguments (params.map (·.with args))
      if isCalled then
        if params.isEmpty then modify fun own => { own with leftOpen := (place, "items.fn.generics.explicit-arguments", args) :: own.leftOpen }
        let result := result.with args
        return .mk place result (.call id args arguments)
      return .mk place result (.data id (arguments.zipIdx.map fun (own, i) => (i, own)))
    | _ => other
termination_by structural most => most

end

end Rust.Types
