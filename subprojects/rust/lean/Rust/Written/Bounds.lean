import Rust.Written.Scope

/-!
# Which bounds can stand where (bound, type.impl-trait.bounds, type.trait-object.bounds)

The grammar has one form of bounds for all places, and what each place doesn't take is refused by what is in the list.
-/

namespace Rust.Written

open Syntax Names

/-- Where a list of bounds stands. -/
inductive BoundsOf where
  /-- Behind a generic parameter or an associated type, or in a `where` clause on a parameter of the same item. -/
  | parameter
  /-- In a `where` clause on any other type. -/
  | other
  | supertraits
  /-- Of an `impl Trait` behind `->`. -/
  | result
  /-- Of an `impl Trait` in the type of a parameter. -/
  | argument
  | object
  deriving BEq

def Bound.isTrait : Bound → Bool
  | .trait .. => true
  | _ => false

/-- Whether it's an "opt-out bound", with a `?` in front. -/
def Bound.isRelaxed : Bound → Bool
  | .trait _ isRelaxed .. => isRelaxed
  | _ => false

/-- The rule that a list of bounds breaks by what is in it. -/
def wrongBounds? (world : World) (place : BoundsOf) (bounds : List Bound) : Option String :=
  let count (wanted : Bound → Bool) : Nat := (bounds.filter wanted).length
  let uses := count (· matches .use _)
  let sized := (libraryPath? world .type ["marker", "Sized"]).map (·.1)
  let isSized : Bound → Bool
    | .trait _ _ _ id _ => sized == some (.item id)
    | _ => false
  let isAuto : Bound → Bool
    | .trait _ _ _ id _ => hasSign "auto" (world.items[id]!).tree
    | _ => false
  let hasRelaxed := bounds.any Bound.isRelaxed
  /- "`?` is only used to relax the implicit `Sized` trait bound for type parameters or associated types. `?Sized` may not be used as a bound for other types." (bound.sized) -/
  if bounds.any (fun own => own.isRelaxed && !isSized own) || (hasRelaxed && (place == .other || place == .supertraits)) then some "bound.sized"
  else match place with
    /- "There must be at least one trait bound, no more than one `use<..>` bound, and no more than one opt-out bound (e.g., `?Sized`)." (type.impl-trait.bounds) -/
    | .result | .argument =>
      if !bounds.any Bound.isTrait || 1 < uses || 1 < count Bound.isRelaxed then some "type.impl-trait.bounds"
      /- "Certain bounds lists may include a `use<..>` bound to control which generic parameters are captured by the `impl Trait` abstract return type." (bound.use) -/
      else if place == .argument && 0 < uses then some "bound.use" else none
    /- "There must be at least one trait bound, there may not be more than one non-auto trait, no more than one lifetime, and opt-out bounds (e.g., `?Sized`) and `use<..>` bounds are not allowed."
    (type.trait-object.bounds) -/
    | .object =>
      if !bounds.any Bound.isTrait || 1 < count (fun own => own.isTrait && !isAuto own) || 1 < count (· matches .life _) || hasRelaxed || 0 < uses then some "type.trait-object.bounds" else none
    /- Two of them on one parameter are refused, too, and no text says it (`docs/spec-issues/rust-relaxed-bounds.md`). -/
    | _ => if 0 < uses then some "bound.use" else if 1 < count Bound.isRelaxed then some "bound.sized" else none

def checkBounds (env : Env) (at' : Nat) (place : BoundsOf) (bounds : List Bound) : L Unit := do
  if !(← crateAt env).isLibrary then
    if let some rule := wrongBounds? (← getThe World) place bounds then wrong rule at'

/-- The lifetimes that a tree names, as they are in scope around it. -/
def livesIn (env : Env) (tree : Node) : List Life :=
  (flatten tree).filterMap fun word =>
    if word.text.startsWith "'" then (word.ident?.map (·.name)).bind (lifetime? env) else none

/-- The generic parameters that `use<…>` names (type.impl-trait.generic-capture.precise), and the rule that they break. `lives` are the lifetimes in the other bounds, and `hasAnonymous` says
whether a parameter of the function has an `impl Trait` as its type. -/
def wrongUse? (env : Env) (hasAnonymous : Bool) (lives : List Life) (these : List Arg) : Option String :=
  let isLife : Arg → Bool
    | .life _ => true
    | _ => false
  let named : Arg → Option (Nat ⊕ Life)
    | .life .static => none
    | .life own => some (.inr own)
    | .type (.path (.resolved (.typeParam index _) _ [])) | .const (.path (.resolved (.constParam index _) _ [])) => some (.inl index)
    | _ => none
  let all := these.map named
  let ofTrait := match env.self? with
    | some (.typeParam index _) => [index]
    | _ => []
  let inScope := ofTrait ++ env.generics.filterMap fun (_, ref) => match ref with
    | .typeParam index _ | .constParam index _ => some index
    | _ => none
  let missing := inScope.filter fun index => !all.any fun own => own matches some (.inl _) && own.any fun own => match own with
    | .inl other => other == index
    | _ => false
  let isTwice := (List.range all.length).any fun i => (all.take i).any fun own => match own, all[i]? with
    | some (.inl a), some (some (.inl b)) => a == b
    | some (.inr a), some (some (.inr b)) => a == b
    | _, _ => false
  /- "The set of generic parameters captured by a return-position `impl Trait` abstract type may be explicitly controlled with a `use<..>` bound": by naming each once. -/
  if all.any Option.isNone || isTwice then some "type.impl-trait.generic-capture.precise.use"
  /- "Within the `use<..>` bound, any lifetime parameters present must appear before all type and const generic parameters." -/
  else if (these.dropWhile isLife).any isLife then some "type.impl-trait.generic-capture.precise.constraint-lifetime"
  /- "Because all in-scope type parameters must be included by name, a `use<..>` bound may not be used in the signature of items that use argument-position `impl Trait`, as those items have
  anonymous type parameters in scope." -/
  else if hasAnonymous then some "type.impl-trait.generic-capture.precise.constraint-param-impl-trait"
  /- "Any `use<..>` bound that is present in an associated function in a trait definition must include all generic parameters of the trait, including the implicit `Self` generic type parameter of the
  trait." -/
  else if !ofTrait.isEmpty && missing.any (· < env.before) then some "type.impl-trait.generic-capture.precise.constraint-in-trait"
  /- "All in-scope type and const generic parameters must be included, and all lifetime parameters that appear in other bounds of the abstract type must be included." -/
  else if !missing.isEmpty || lives.any (fun life => life matches .param .. && !these.any fun own => match own with
    | .life other => other == life
    | _ => false) then some "type.impl-trait.generic-capture.precise.constraint-single"
  else none

/-- The rule by which the segments of a path that have led to `ref` can't have the generic arguments that they have: `has` says which have some. A module has no parameters, and neither has a
parameter or a primitive type. A trait and what is in it can both have some, and of an enum and its variant only one. -/
def wrongArgs? (world : World) (ref : Ref) (has : List Bool) : Option String :=
  let isWrong := match ref with
    | .item id | .ctor id =>
      let own := world.items[id]!
      if own.kind == .variant then has.dropLast.dropLast.any (·) || (has.drop (has.length - 2)) == [true, true]
      else if own.owner.isSome then has.dropLast.dropLast.any (·) else has.dropLast.any (·)
    | _ => has.any (·)
  if !isWrong then none else match ref with
    /- "The `Self` path cannot include generic arguments (as in `Self::<i32>`)." (paths.qualifiers.type-self.no-generics) -/
    | .selfOf _ | .selfCtor _ | .typeParam _ "Self" => some "paths.qualifiers.type-self.no-generics"
    /- "Generic arguments shall be conformant." -/
    | _ => some "generics.fls_mg45zcguxxg5"

end Rust.Written
