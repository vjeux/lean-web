import Rust.Values.Constant

/-!
# The types and the constants of a crate

Once all items are read, the types of each body are found, and then each constant is evaluated. What breaks a rule is told in the order of the items.
-/

namespace Rust.Values

open Names Written Types

/-- The bodies of a crate's own items from this number on, each with its types, and the rules that they break. -/
def typedFrom (world : World) (known : Known) (first : ItemId) : Infer × Std.HashMap ItemId Typed × List Trouble :=
  ((List.range (world.items.size - first)).map (· + first)).foldl (fun (state, typed, troubles) id =>
    match known[id]? with
    | some (_, some body) => match (bodyTyped id body).run state with
      | .ok (some own, state) => (state, typed.insert id own, troubles)
      | .ok (none, state) => (state, typed, troubles)
      | .error (rule, place) => (state, typed, troubles ++ [.refused rule place])
    | _ => (state, typed, troubles)) ({ world, known }, {}, [])

/-- What is wrong with the types of a crate, and with its constants if its types are right. "Free constants are always evaluated at compile-time to surface panics" (items.const.eval), and so are the initializers of
statics (items.static.init). -/
def wrongTypes (world : World) (known : Known) (first : ItemId) : List Trouble :=
  let (state, typed, troubles) := typedFrom world known first
  if !troubles.isEmpty then troubles
  else
    let machine : Machine := { world := state.world, known := state.known, bodies := typed }
    ((List.range (world.items.size - first)).map (· + first)).filterMap fun id =>
      let own := world.items[id]!
      let isFree := match known[id]? with
        | some (.const generics _, _) => own.owner.isNone && generics.params.isEmpty
        | some (.static .., _) => true
        | _ => false
      if isFree then (wrongConstant? machine id).map fun rule => .refused rule own.name.offset else none

end Rust.Values
