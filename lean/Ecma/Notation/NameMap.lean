import Ecma.Notation.Name

/-!
# Tables keyed by names

A search tree over names. The generated tables are written out balanced, so a lookup in a table of
2000 entries is about 11 comparisons of numbers, in compiled code and in the kernel alike (spec 011
FR14).
-/

namespace Ecma.Notation

/-- A finite map from names. In a node, the keys on the left are smaller and those on the right
larger than its key. -/
inductive NameMap (α : Type) where
  | leaf
  | node (key : Name) (value : α) (left right : NameMap α)
deriving Repr, Inhabited

namespace NameMap

variable {α β : Type}

/-- The value at a name. -/
def find? : NameMap α → Name → Option α
  | leaf, _ => none
  | node k v l r, x => match Nat.beq x k with
    | true => some v
    | false => match Nat.ble x k with
      | true => l.find? x
      | false => r.find? x

/-- Whether a name has a value. -/
def contains (m : NameMap α) (x : Name) : Bool :=
  (m.find? x).isSome

/-- The entries in increasing order of names, in front of `rest`. -/
def entries : NameMap α → (rest : List (Name × α)) → List (Name × α)
  | leaf, rest => rest
  | node k v l r, rest => l.entries ((k, v) :: r.entries rest)

/-- The entries in increasing order of names. -/
def toList (m : NameMap α) : List (Name × α) :=
  m.entries []

/-- The map with the value at `x` changed by `f`, when there is one. -/
def modify (f : α → α) : NameMap α → Name → NameMap α
  | leaf, _ => leaf
  | node k v l r, x => match Nat.beq x k with
    | true => node k (f v) l r
    | false => match Nat.ble x k with
      | true => node k v (l.modify f x) r
      | false => node k v l (r.modify f x)

/-- A balanced map of the first `n` of the entries, given in increasing order, and the entries left
over. `fuel` bounds `n`. -/
def build : (fuel n : Nat) → List (Name × α) → NameMap α × List (Name × α)
  | 0, _, rest => (leaf, rest)
  | _ + 1, 0, rest => (leaf, rest)
  | fuel + 1, n + 1, rest =>
    match build fuel (n / 2) rest with
    | (l, []) => (l, [])
    | (l, (k, v) :: rest) => match build fuel (n - n / 2) rest with
      | (r, rest) => (node k v l r, rest)

/-- The balanced map with these entries, given in increasing order of names. -/
def ofSorted (entries : List (Name × α)) : NameMap α :=
  (build entries.length entries.length entries).1

/-- The entries of two lists in increasing order, as one. A name that both have gets what `both` makes of its values, and where that is nothing, the name is what comes out. `fuel`
bounds the sum of their lengths. -/
def mergeWith (both : α → α → Option α) : (fuel : Nat) → List (Name × α) → List (Name × α) → Except Name (List (Name × α))
  | 0, xs, ys => .ok (xs ++ ys)
  | _ + 1, [], ys => .ok ys
  | _ + 1, xs, [] => .ok xs
  | fuel + 1, (j, v) :: xs, (k, w) :: ys => match Nat.beq j k with
    | true => match both v w with
      | some one => (mergeWith both fuel xs ys).map ((j, one) :: ·)
      | none => .error j
    | false => match Nat.ble j k with
      | true => (mergeWith both fuel xs ((k, w) :: ys)).map ((j, v) :: ·)
      | false => (mergeWith both fuel ((j, v) :: xs) ys).map ((k, w) :: ·)

/-- The map with the entries of two, or a name that both have and `both` makes nothing of. -/
def unionWith (both : α → α → Option α) (m₁ m₂ : NameMap α) : Except Name (NameMap α) :=
  match m₁, m₂ with
  | leaf, m => .ok m
  | m, leaf => .ok m
  | m₁, m₂ =>
    let xs := m₁.toList
    let ys := m₂.toList
    (mergeWith both (xs.length + ys.length) xs ys).map ofSorted

/-- The map with the entries of both, or a name that both have. -/
def unionDisjoint (m₁ m₂ : NameMap α) : Except Name (NameMap α) :=
  unionWith (fun _ _ => none) m₁ m₂

/-- Whether every key is on its side of the keys above it: `lo < key < hi`. -/
def orderedWithin : NameMap α → (lo hi : Option Name) → Bool
  | leaf, _, _ => true
  | node k _ l r, lo, hi =>
    (match lo with | none => true | some a => Nat.blt a k) &&
    (match hi with | none => true | some b => Nat.blt k b) &&
    l.orderedWithin lo (some k) && r.orderedWithin (some k) hi

/-- Whether the map is a search tree, so that `find?` finds every entry. The generated tables are
checked once by this. -/
def ordered (m : NameMap α) : Bool :=
  m.orderedWithin none none

end NameMap

end Ecma.Notation
