import Rust.Types.Tree

/-!
# Coercions (type-coercions)

"Type coercions are implicit operations that change the type of a value." (coerce.intro) Only what the list of `coerce.types` has is one, and "If no type coercion to the expected type is possible, … the inferred
expression type is unified with the expected type" (types-and-traits.fls_J6ydUCCJp1Sn).
-/

namespace Rust.Types

open Names Written Syntax

/-- The traits that the language knows by name, among those of the library. -/
def traitOfLibrary? (world : World) (names : List String) : Option ItemId :=
  match libraryPath? world .type names with
  | some (.item id, _) => some id
  | _ => none

/-- Whether an implementation for one type can be one for another, by how the two begin. -/
def mayBe (of type : Typ) : I Bool := do
  match ← head of, ← head type with
  | .param _, _ | .unknown, _ | .var _, _ | _, .unknown | _, .var _ | _, .param _ => return true
  | .data a _, .data b _ => return a == b
  | .reference a _, .reference b _ | .pointer a _, .pointer b _ => return a == b
  | .tuple a, .tuple b => return a.length == b.length
  | .array .., .array .. | .slice _, .slice _ => return true
  | .int a, .int b => return a == b
  | .float a, .float b => return a == b
  | .bool, .bool | .char, .char | .str, .str | .never, .never => return true
  | _, _ => return false

/-- The implementations of a trait that can be for a type. -/
def implementationsFor (trait : ItemId) (type : Typ) : I (List ItemId) := do
  let mut found := []
  for id in (← get).world.implementations do
    if let some (.impl _ false _ _ (some (.trait _ _ _ own _)) of) ← declaredOf id then
      if own == trait && (← mayBe (← typeOf deep of) type) then found := found ++ [id]
  return found

/-- Say that a rule isn't written yet. -/
def leaveOpen (rule : String) : I Unit := modify fun own => { own with opens := rule :: own.opens }

/-- What a pointer that is coerced points to: the same type, or a slice for an array ("`[T; n]` to `[T]`", coerce.unsize.slice), or what `Deref` gives: "`&T` or `&mut T` to `&U` if `T` implements
`Deref<Target = U>`" (coerce.types.deref), which a reference does. -/
def pointee : (most : Nat) → (place : Nat) → (isMut wantsMut isReference : Bool) → (own wanted : Typ) → (from' to : Typ) → I Unit
  | 0, _, _, _, _, _, _, _, _ => leaveOpen "coerce.types.deref"
  | most + 1, place, isMut, wantsMut, isReference, own, wanted, from', to => do
    /- "`&mut T` to `&T`" (coerce.types.mut-reborrow), "`*mut T` to `*const T`" (coerce.types.mut-pointer), "`&T` to `*const T`" (coerce.types.ref-to-pointer) and "`&mut T` to `*mut T`"
    (coerce.types.mut-to-pointer): none gives a pointer that can change what it points to, if it wasn't one. -/
    if wantsMut && !isMut then refuse (ruleOf own wanted) place
    match ← head from', ← head to with
    | .array of _, .slice to => unify deep place of to
    | from', to =>
      if ← unifies place from' to then return
      match from' with
      | .reference isOther inner => if isReference then pointee most place (isMut && isOther) wantsMut isReference own wanted inner to else unify deep place from' to
      | .data .. | .param _ =>
        let .some trait := traitOfLibrary? (← get).world ["ops", "Deref"] | unify deep place from' to
        if isReference && !(← implementationsFor trait from').isEmpty then leaveOpen "coerce.types.deref" else unify deep place from' to
      | _ => unify deep place from' to

/-- Coerce a value to a type, or unify both. Gives whether its type has changed by that. "`!` to any `T`" (coerce.types.never). -/
def coerce (place : Nat) (own wanted : Typ) : I Bool := do
  match ← head own, ← head wanted with
  | .never, .never => return false
  | .never, wanted =>
    meetsNever wanted
    return true
  | .reference isMut from', .reference wantsMut to =>
    pointee deep place isMut wantsMut true own wanted from' to
    return true
  | .reference isMut from', .pointer wantsMut to | .pointer isMut from', .pointer wantsMut to =>
    pointee deep place isMut wantsMut false own wanted from' to
    return true
  /- "Additionally, a type `Foo<T>` can implement `CoerceUnsized<Foo<U>>`" (coerce.unsized.pointer), which isn't written yet. -/
  | .data a args, .data b others =>
    if a == b && (args.zip others).any (fun (one, other) => one matches .array .. && other matches .slice _) then
      leaveOpen "coerce.unsized.pointer"
      return true
    unify deep place own wanted
    return false
  | _, _ =>
    unify deep place own wanted
    return false

/-- Whether a type can be coerced to another, with what that finds out if it can. -/
def coerces (place : Nat) (own wanted : Typ) : I Bool := fun state => match coerce place own wanted state with
  | .ok (_, state) => .ok (true, state)
  | .error _ => .ok (false, state)

/-- "To find the common type for a series of if branches" (coerce.least-upper-bound.intro/4) and "for a series of match arms" (coerce.least-upper-bound.intro/5). "Computing the LUB coercion is done iteratively" (coerce.least-upper-bound.computation/1): "The target type `T_t` begins as the type `T0`" (coerce.least-upper-bound.computation/2), for nothing stands in front of it but
`!`. "If `Ti` can be coerced to the current target type `T_t`, then no change is made"
(coerce.least-upper-bound.computation-identity), and "Otherwise, check whether `T_t` can be coerced to `Ti`; if so, the `T_t` is changed to `Ti`" (coerce.least-upper-bound.computation-replace). -/
def join (place : Nat) (target next : Typ) : I Typ := do
  match ← head target, ← head next with
  | .never, next =>
    meetsNever next
    return next
  | target, .never =>
    meetsNever target
    return target
  /- "… also when different function item types with the same signature meet in different arms of the same `if` or `match`" (type.fn-item.coercion) the common type is a function pointer's. -/
  | .function a own, .function b others =>
    if a == b && (← unifies place (.function a own) (.function b others)) then return .function a own
    unwritten "type.fn-item.coercion"
  | target, next =>
    if ← coerces place next target then return target
    if ← coerces place target next then return next
    unify deep place next target
    return target

end Rust.Types
