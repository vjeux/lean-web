import IsoC.Text

/-!
# What the text leaves open, and how something stops

The text keeps four things apart, and so does every definition here (spec 072 FR4): what is implementation-defined is a field of the profile (`IsoC.Implementation`), what is unspecified is a question whose
answer comes from outside (`ask`), what is undefined stops with its paragraph, and so does a program that breaks a rule which has to be diagnosed. What nobody has written yet stops as unsupported, and says
nothing about the program.
-/

namespace IsoC

/-- Why something doesn't go on. -/
inductive Stop where
  /-- The program, or its run, has come to something for which the text asks for nothing (C23 3.5.3p1/2, 4p2/1 to 4p2/3): a `shall` outside of a constraint is broken, the text says that the behavior is undefined, or it says nothing at all.
  This is no value, and nothing goes on behind it. `isCritical` is for the few places where the paragraph alone doesn't say what Annex L makes of it. -/
  | undefined (place : Place) (isCritical : Option Bool := none)
  /-- A rule of syntax or a constraint is broken, for which a diagnostic has to be given (C23 3.11p1/2, 5.2.1.3p1/1). Whether what follows is translated all the same is up to an implementation (C23 5.2.1.3p3/3), and
  here it isn't. -/
  | refused (place : Place)
  /-- Nobody has written yet what the text says there. -/
  | unsupported (place : Place)
  /-- An answer to a question was no possible one, so that this is no run of the program at all. -/
  | impossible (place : Place)
deriving DecidableEq, Repr, Inhabited

instance : ToString Stop where
  toString
    | .undefined place _ => s!"undefined: {place}"
    | .refused place => s!"refused: {place}"
    | .unsupported place => s!"unsupported: {place}"
    | .impossible place => s!"impossible: {place}"

/-- With Annex L only what its list names can lead to a store outside of an object. All else that is undefined stays bounded, and can give any value or a trap (C23 3.29p1/2, 3.30p1/2, 3.31p1/2, L.2p2/1). Nothing runs on behind it here, so
that there is no trap either for which a handler could be called (C23 L.2p1/1, L.2p1/2). -/
def Place.isCritical (place : Place) : Bool :=
  let isIn (clause : String) : Bool := place.clause = clause || place.clause.startsWith (clause ++ ".")
  let own := (place.clause, place.paragraph)
  -- C23 L.2p2/2, L.2p2/3
  [("6.2.4", 2), ("6.2.7", 2)].contains own
    -- C23 L.2p2/4, L.2p2/5, L.2p2/6, L.2p2/7
    || [("6.3.3.3", 8), ("6.5.3.3", 7), ("6.3.3.1", 1), ("6.4.6", 7), ("6.5.4.3", 4)].contains own
    -- C23 L.2p2/8, L.2p2/9: a use of a pointer behind an array. Who only computes one that is further away stays bounded, and says so.
    || [("6.5.7", 9), ("6.7.4.1", 7)].contains own
    -- C23 L.2p2/10: a value of an argument that no function can have, which some clauses say of their own ones, too.
    || [("7.1.4", 1), ("7.4.1", 1), ("7.23.5.3", 3), ("7.23.6.2", 8), ("7.23.6.2", 9), ("7.23.6.3", 10), ("7.23.6.3", 12), ("7.23.6.3", 13), ("7.31.2.2", 8), ("7.31.2.2", 9), ("7.31.2.3", 10), ("7.31.2.3", 12), ("7.31.2.3", 13)].contains own
    -- C23 L.2p2/11, L.2p2/12, L.2p2/13
    || own = ("7.13.3.1", 2) || isIn "7.24.4" || place.clause = "7.26.1" || isIn "7.31.4"

/-- Something that the text leaves unspecified (C23 3.5.4p1/2): where it does, and how many possibilities there are, which count from 0 on. -/
structure Question where
  place : Place
  answers : Nat
deriving DecidableEq, Repr, Inhabited

/-- The answers to all questions of a translation or a run, and the questions that were asked, the last one first. -/
structure Choices where
  /-- The answer to the question with this number. It is taken modulo the number of possibilities. -/
  answer : Nat → Nat := fun _ => 0
  /-- How many questions there have been, and these, as far as somebody wants them. -/
  count : Nat := 0
  isKept : Bool := true
  asked : List Question := []

/-- Something that can ask, and can stop. -/
abbrev Open := StateT Choices (Except Stop)

/-- The behavior is undefined by this paragraph (C23 3.5.3). -/
def undefined {m : Type → Type} [MonadExceptOf Stop m] {α : Type} (clause : String) (paragraph : Nat) : m α :=
  throw (Stop.undefined ⟨clause, paragraph⟩)

/-- The program breaks a constraint or a rule of syntax (C23 5.2.1.3p1). -/
def refuse {m : Type → Type} [MonadExceptOf Stop m] {α : Type} (clause : String) (paragraph : Nat) : m α :=
  throw (Stop.refused ⟨clause, paragraph⟩)

/-- Nobody has written this. -/
def unsupported {m : Type → Type} [MonadExceptOf Stop m] {α : Type} (clause : String) (paragraph : Nat) : m α :=
  throw (Stop.unsupported ⟨clause, paragraph⟩)

/-- This guess was none: there is no such run. -/
def impossible {m : Type → Type} [MonadExceptOf Stop m] {α : Type} (clause : String) (paragraph : Nat) : m α :=
  throw (Stop.impossible ⟨clause, paragraph⟩)

/-- The answer to a question. Where there is only one possibility, nobody is asked. -/
def Open.ask (clause : String) (paragraph : Nat) (answers : Nat) : Open Nat := fun choices =>
  if answers ≤ 1 then .ok (0, choices)
  else .ok (choices.answer choices.count % answers, { choices with count := choices.count + 1, asked := if choices.isKept then ⟨⟨clause, paragraph⟩, answers⟩ :: choices.asked else choices.asked })

/-- What can ask, whatever else it does. -/
class Asks (m : Type → Type) where
  ask (clause : String) (paragraph : Nat) (answers : Nat) : m Nat

export Asks (ask)

instance : Asks Open := ⟨Open.ask⟩

instance {ρ : Type} {m : Type → Type} [Asks m] : Asks (ReaderT ρ m) :=
  ⟨fun clause paragraph answers _ => Asks.ask clause paragraph answers⟩

instance {σ : Type} {m : Type → Type} [Monad m] [Asks m] : Asks (StateT σ m) :=
  ⟨fun clause paragraph answers state => do return (← Asks.ask clause paragraph answers, state)⟩

end IsoC
