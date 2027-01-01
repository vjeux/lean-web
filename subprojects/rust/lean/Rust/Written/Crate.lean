import Rust.Written.Forms

/-!
# All items of a crate
-/

namespace Rust.Written

open Names

/-- What was wrong with an item that was read. -/
inductive Trouble where
  | refused (rule : String) (offset : Nat)
  | unsupported (rule : String) (offset : Nat)
  deriving Inhabited, Repr

def troubleOf {α : Type} : Checked α → Option Trouble
  | .ok _ => none
  | .refused why => some (.refused why.rule why.place.offset)
  | .unsupported rule place => some (.unsupported rule place.offset)
  | .undecided _ place => some (.unsupported "undecided" place.offset)

/-- What is wrong with the form of an item, and with its generic parameters. -/
def formsOf (id : ItemId) (own : Declared) : M (List (String × Nat)) := do
  let world ← get
  let item := world.items[id]!
  let (env, _) ← (fun (own : L (Env × Nat)) => return (← own.run {}).1 : L (Env × Nat) → M (Env × Nat)) (match item.owner with
    | some owner => envOf 8 owner
    | none => return ({ module := item.parent, base := item.parent, scope := item.scope }, 0))
  let generics : Option Generics := match own with
    | .function generics _ | .data generics _ | .const generics _ | .alias generics _ _ | .trait generics _ _ _ | .impl generics _ _ _ _ _ => some generics
    | _ => none
  let edition := (world.crateAt item.parent).edition
  let ofImpl := match own with
    | .impl _ isNegative isUnsafe _ trait _ => wrongImplementation world item isNegative isUnsafe trait
    | _ => []
  return wrongForm world item (aroundOf world item) edition ++ ofImpl ++ (generics.map (wrongGenerics world item (namesAround env))).getD []

/-- Read the signature and the body of an item. What they have in them (the items of blocks, and the expressions that types need) comes behind all others. -/
def readItem (world : World) (id : ItemId) : World × List Trouble :=
  let (signature, world) := readDeclared id world
  let isLibrary := (world.crateAt (world.items[id]!).parent).isLibrary
  let (forms, world) := match signature with
    | .ok own => if isLibrary then ([], world) else
      let (forms, world) := formsOf id own world
      (match forms with
        | .ok all => all.map fun (rule, offset) => Trouble.refused rule offset
        | other => (troubleOf other).toList, world)
    | _ => ([], world)
  let (body, world) := readBody id world
  (world, forms ++ (troubleOf signature).toList ++ (troubleOf body).toList)

/-- Read all items from one on, with what comes to them by that. -/
def readFrom (world : World) (id : ItemId) (troubles : Array (ItemId × Trouble)) : (most : Nat) → World × Array (ItemId × Trouble)
  | 0 => (world, troubles)
  | most + 1 =>
    if world.items.size ≤ id then (world, troubles)
    else
      let (world, own) := readItem world id
      readFrom world (id + 1) (own.foldl (fun all one => all.push (id, one)) troubles) most

end Rust.Written
