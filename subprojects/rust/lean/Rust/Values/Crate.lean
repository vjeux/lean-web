import Rust.Values.Constant

/-!
# The types and the constants of a crate

Once all items are read, the types of each body are found, and then each constant is evaluated. What breaks a rule is told in the order of the items.
-/

namespace Rust.Values

open Names Written Types

/-- The types in an item that has no body, which have to keep the bounds of what they name, too, and the fields of a struct or a union. -/
def typesIn (id : ItemId) : I Unit := do
  let item := (← get).world.items[id]!
  modify fun state => { state with here := item.name.offset, vars := #[], obligations := [], matchings := [], leftOpen := [], negated := [], opens := [] }
  match ← declaredOf id with
  | some (.data ..) => discard (fieldsOf id [])
  | some (.function _ own) => for one in own.result :: own.params do discard (typeOf Types.deep one)
  | some (.const _ type) | some (.static type _) => discard (typeOf Types.deep type)
  | some (.impl _ _ _ _ trait type) =>
    let of ← typeOf Types.deep type
    /- "An implementing type must be defined within the same crate as the original type definition." (items.impl.inherent.coherence/2) "Inherent implementations of the same implementing type shall be defined
    within the same crate." (implementations.fls_797etpdk5dyb/1) Only structs, enums and unions have such a definition here; what stays unknown or is a parameter is left open, trait objects among them. -/
    let world := (← get).world
    let isOfOther := match of with
      | .data own _ => (world.modules[(world.items[own]!).parent]!).crate != (world.modules[item.parent]!).crate
      | .unknown | .var _ | .param _ => false
      | _ => true
    if trait.isNone && isOfOther && !(world.crateAt item.parent).isLibrary then refuse "items.impl.inherent.coherence" item.name.offset
  | _ => return
  finish

/-- The bodies of a crate's own items from this number on, each with its types, and the rules that they break. -/
def typedFrom (world : World) (known : Known) (first : ItemId) : Infer × Std.HashMap ItemId Typed × List Trouble :=
  let items := (List.range (world.items.size - first)).map (· + first)
  let (state, troubles) := items.foldl (fun (state, troubles) id => match (typesIn id).run state with
    | .ok (_, state) => (state, troubles)
    | .error (rule, place) => (state, troubles ++ [Trouble.refused rule place])) (({ world, known } : Infer), ([] : List Trouble))
  items.foldl (fun (state, typed, troubles) id =>
    match known[id]? with
    | some (_, some body) => match (bodyTyped id body).run state with
      | .ok (some own, state) => (state, typed.insert id own, troubles)
      | .ok (none, state) => (state, typed, troubles)
      | .error (rule, place) => (state, typed, troubles ++ [.refused rule place])
    | _ => (state, typed, troubles)) (state, {}, troubles)

/-- What is wrong with the types of a crate, and with its constants if its types are right. "Free constants are always evaluated at compile-time to surface panics" (items.const.eval/1), and "This happens even within an
unused function" (items.const.eval/2). "The static initializer is a constant expression evaluated at compile time." (items.static.init/1) -/
def wrongTypes (world : World) (known : Known) (first : ItemId) : List Trouble :=
  let (state, typed, troubles) := typedFrom world known first
  if !troubles.isEmpty then troubles
  else
    let machine : Machine := { world := state.world, known := state.known, shapes := state.shapes, bodies := typed }
    ((List.range (world.items.size - first)).map (· + first)).filterMap fun id =>
      let own := world.items[id]!
      let isFree := match known[id]? with
        | some (.const generics _, _) => own.owner.isNone && generics.params.isEmpty
        | some (.static .., _) => true
        | _ => false
      if isFree then (wrongConstant? machine id).map fun rule => .refused rule own.name.offset else none

end Rust.Values
