import Pdf.Check
import Pdf.Fault
import Std.Data.TreeSet

/-!
# What one object leads to (ISO 32000-2, 7.3.10)

Objects lead to others by references, and in a file that somebody has written wrongly, or to do harm, these can go in a circle, or lead to one
object in so many ways that nobody comes to an end. These are the walks for all that is no tree of pages, names or numbers (`Pdf.Tree`):

- `Place.chain`: things in a row, each of which names the next one, such as the bookmarks of one level or the beads of an article. It has no
  limit.
- `Place.nested`: things in each other, such as the elements of a structure or the folders of a collection. They can be as deep as whoever
  asks allows, and as many, and more of them end it by a name (`Stop.limit`): the standard has no such limits (C.1, 0xa9177df5).
- `Place.visit`: all that some objects lead to by the entries that somebody asks for, each once. It has no limit.

Nothing is left out without a word: what is in itself ends the walk with the number of the object.
-/

namespace Pdf

/-- What is wrong with an object that is not what it has to be where it stands, or that is in itself. -/
def noNode (identifier : Option (Nat × Nat)) : Fault := ⟨0, identifier.elim .node fun (number, _) => .inObject number .node⟩

/-! ## Things in a row -/

theorem Place.size_lt_of_next {place : Place} {entries : Dictionary} {key : Option String} {next : Object}
    (is : key.bind (place.find? entries) = some next) : next.size < (Object.dictionary entries).size := by
  obtain ⟨own, _, is⟩ := Option.bind_eq_some_iff.mp is
  have := Object.size_of_lookup (Option.filter_eq_some_iff.mp is).1
  rw [Object.size]
  omega

/-- The dictionaries of a row from one on. `key` says by which entry one of them names the next one, and nothing for the last one. `isRing` is
for a row whose last one names the first one again. One that comes twice elsewhere is wrong, and so is one that is no dictionary. An entry
can have the next one itself instead of a reference to it: that is a part of the one before it then, and no circle. -/
def Place.chain (place : Place) (key : Dictionary → Option String) (first : Option Object) (isRing : Bool := false)
    : Except Fault (List Object) :=
  match first with
  | none => .ok []
  | some object => go (if isRing then place.identifier? object else none) place.objects object []
where
  go (ring : Option (Nat × Nat)) (left : Objects) (object : Object) (before : List Object) : Except Fault (List Object) :=
    match place.identifier? object with
    | some identifier =>
      if is : left.contains identifier then
        have := size_erase_lt is
        match place.follow object with
        | .dictionary entries =>
          match (key entries).bind (place.find? entries) with
          | some next =>
            if ring.isSome && place.identifier? next = ring then .ok (object :: before).reverse
            else go ring (left.erase identifier) next (object :: before)
          | none => .ok (object :: before).reverse
        | _ => .error (noNode (some identifier))
      else .error (noNode (some identifier))
    | none =>
      match object with
      | .dictionary entries =>
        match found : (key entries).bind (place.find? entries) with
        | some next =>
          have := Place.size_lt_of_next found
          go ring left next (.dictionary entries :: before)
        | none => .ok (.dictionary entries :: before).reverse
      | _ => .error (noNode none)
  termination_by (left.size, object.size)

/-! ## Things in each other -/

/-- What one thing is that others can be in. `σ` is what these get from what is around them. -/
inductive Step (σ α : Type) where
  /-- None of those that are looked for. -/
  | nothing
  /-- One that has none in it. -/
  | single (own : α)
  /-- One with the objects in it, and what comes of it with what comes of them. -/
  | around (below : List (σ × Object)) (made : List α → α)

/-- What it means when an object with others in it comes again. -/
inductive Again where
  /-- It stands at two places, and comes out twice. Only one that is in itself is wrong. -/
  | copied
  /-- It says nothing new, so it is passed over. -/
  | known
deriving DecidableEq

/-- What comes of some objects with all that is in them, and in these, by what `step` says of each. `what` names them for whoever allows
fewer of them, or not so deep ones. -/
def Place.nested {σ α : Type} (place : Place) (limits : Limits) (what : String) (again : Again)
    (step : σ → Object → Except Stop (Step σ α)) (objects : List (σ × Object)) : Except Stop (List α) := do
  return (← go limits.depth {} (limits.parts + place.objects.size) objects).1
where
  /-- `seen` has what is around these objects, or all with others in it that was there before them. -/
  go : (depth : Nat) → (seen : Std.TreeSet (Nat × Nat) (compareLex (compareOn Prod.fst) (compareOn Prod.snd))) → (count : Nat) →
      List (σ × Object) →
      Except Stop (List α × Std.TreeSet (Nat × Nat) (compareLex (compareOn Prod.fst) (compareOn Prod.snd)) × Nat)
    | 0, seen, count, objects => if objects.isEmpty then .ok ([], seen, count) else .error (.limit s!"{what} in each other")
    | depth + 1, seen, count, objects => do
      let (all, now, count) ← objects.foldlM (init := ([], seen, count)) fun (all, now, count) (above, object) => do
        let identifier := place.identifier? object
        if identifier.any now.contains then
          if again = .known then return (all, now, count) else throw (.wrong (noNode identifier))
        match ← step above object with
        | .nothing => return (all, now, count)
        | .single own => return (own :: all, now, count)
        | .around below made =>
          if count ≤ below.length then throw (.limit what)
          let (own, found, count) ← go depth (identifier.elim now now.insert) (count - below.length - 1) below
          return (made own :: all, if again = .known then found else now, count)
      return (all.reverse, now, count)

/-! ## All that some objects lead to -/

/-- What stands in an object itself and is gone on with: all items of an array, and of a dictionary or a stream the values of the entries that `onward` names,
each as what it is there. -/
def Object.onward {σ : Type} (onward : σ → Dictionary → String → Option σ) (kind : σ) : Object → List (σ × Object)
  | .array items => items.map (kind, ·)
  | object => object.entries.flatMap fun entry => ((onward kind object.entries entry.1).map (·, entry.2)).toList

theorem Object.size_of_named {σ : Type} (named : String → Option σ) (entries : Dictionary) :
    sizeOfItems ((entries.flatMap fun entry => ((named entry.1).map (·, entry.2)).toList).map (·.2)) ≤ sizeOfEntries entries := by
  induction entries with
  | nil => simp [sizeOfItems, sizeOfEntries]
  | cons one rest again =>
    obtain ⟨key, value⟩ := one
    rw [List.flatMap_cons, List.map_append, sizeOfItems_append, sizeOfEntries]
    refine Nat.add_le_add ?_ again
    cases named key <;> simp [sizeOfItems]

theorem Object.size_of_onward {σ : Type} (onward : σ → Dictionary → String → Option σ) (kind : σ) (object : Object) :
    sizeOfItems ((object.onward onward kind).map (·.2)) < object.size := by
  have named := size_of_named (onward kind object.entries) object.entries
  cases object with
  | array items =>
    have : (items.map (kind, ·)).map (·.2) = items := by simp [Function.comp_def]
    simp only [Object.onward, this, size]; omega
  | dictionary entries => simp only [Object.onward, size, Object.entries] at named ⊢; omega
  | stream entries data => simp only [Object.onward, size, Object.entries] at named ⊢; omega
  | _ => simp [Object.onward, Object.entries, size, sizeOfItems]

/-- All objects that some lead to, as they stand there and each once, one before what is in it: an array leads to its items, and a dictionary or a stream to the
values of the entries that `onward` names. That gets what the object is, its entries and a key, and gives what the value is. -/
def Place.visit {σ : Type} (place : Place) (onward : σ → Dictionary → String → Option σ) (objects : List (σ × Object)) : List (σ × Object) :=
  go place.objects objects []
where
  go (left : Objects) (waiting before : List (σ × Object)) : List (σ × Object) :=
    match waiting with
    | [] => before.reverse
    | (kind, object) :: rest => match object.reference? with
      | some key =>
        if is : left.contains key then
          have := size_erase_lt is
          go (left.erase key) ((place.follow object).onward onward kind ++ rest) ((kind, object) :: before)
        else go left rest before
      | none => go left (object.onward onward kind ++ rest) ((kind, object) :: before)
  termination_by (left.size, Object.sizeOfItems (waiting.map (·.2)))
  decreasing_by
    · exact Prod.Lex.left _ _ this
    · apply Prod.Lex.right; have := object.size_of_parts; simp only [List.map_cons, Object.sizeOfItems]; omega
    · apply Prod.Lex.right
      have := object.size_of_onward onward kind
      simp only [List.map_cons, List.map_append, Object.sizeOfItems, Object.sizeOfItems_append]; omega

/-! ## Resources (7.8.3) -/

/-- What stands on the way from a page or a form to its resources. -/
inductive ResourcePart where
  | resources
  | category (name : String)
  | one (category : String)

/-- All resources that a dictionary of them has, each with its category, and those that the forms, patterns and fonts among them have themselves (7.8.3), each once. -/
def Place.allResources (place : Place) (resources : Object) : List (String × Object) :=
  let onward (part : ResourcePart) (_ : Dictionary) (key : String) : Option ResourcePart := match part with
    | .resources => some (.category key)
    | .category name => some (.one name)
    | .one _ => if key == "Resources" then some .resources else none
  (place.visit onward [(.resources, resources)]).filterMap fun
    | (.one category, object) => some (category, object)
    | _ => none

end Pdf
