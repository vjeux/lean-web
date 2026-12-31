import Fonts.Layout.Registry

/-!
# Clusters

The pages about scripts say in a notation of their own which sequences of characters belong together: `< C | GB > [VS] (VPre)*`. Here such a
notation is read as it is written, and the longest sequence that fits is one cluster. Names are those of the classes on the page.
-/

namespace Fonts.Script

/-- What a sequence of characters can be. -/
inductive Pattern where
  | nothing
  /-- One character of a class. -/
  | one (class_ : String)
  | both (first then_ : Pattern)
  | either (this that : Pattern)
  /-- As many times as there are characters, or none. -/
  | many (p : Pattern)
  /-- At most so many times. -/
  | atMost (count : Nat) (p : Pattern)
deriving Repr, DecidableEq, Inhabited

namespace Pattern

/-- The same with any number of characters of a class behind each one. -/
def followedBy (class_ : String) : Pattern → Pattern
  | nothing => nothing
  | one c => both (one c) (many (one class_))
  | both a b => both (a.followedBy class_) (b.followedBy class_)
  | either a b => either (a.followedBy class_) (b.followedBy class_)
  | many p => many (p.followedBy class_)
  | atMost count p => atMost count (p.followedBy class_)

def union (a b : List Nat) : List Nat := a ++ b.filter (!a.contains ·)

/-- Everything that is reached by steps from some places. -/
def reach (step : Nat → List Nat) : (steps : Nat) → (now found : List Nat) → List Nat
  | 0, _, found => found
  | steps + 1, now, found =>
    let next := (now.flatMap step).eraseDups.filter (!found.contains ·)
    if next.isEmpty then found else reach step steps next (found ++ next)

/-- Where a sequence that fits can end, if it begins at a place. `is` says whether the character there is of a class. -/
def ends (is : Nat → String → Bool) (size : Nat) : Pattern → (k : Nat) → List Nat
  | nothing, k => [k]
  | one class_, k => if k < size && is k class_ then [k + 1] else []
  | both a b, k => ((a.ends is size k).flatMap (b.ends is size)).eraseDups
  | either a b, k => union (a.ends is size k) (b.ends is size k)
  | many p, k => reach (p.ends is size) (size - k) [k] [k]
  | atMost count p, k => reach (p.ends is size) count [k] [k]

/-- The end of the longest sequence. -/
def longest? (p : Pattern) (is : Nat → String → Bool) (size k : Nat) : Option Nat := (p.ends is size k).max?

/-! ## The notation

`X` is a character of a class, `[ ]` what can be there or not, `< | >` one of several, and `*` behind something that it can be there any
number of times. What `( )` and `{ }` say differs from page to page. `+` and spaces only stand between parts. -/

/-- How often something in braces, or in parentheses, can be there: once, at most so often, or any number of times. -/
inductive Often where
  | once
  /-- Once, or up to so many times. -/
  | upTo (count : Nat)
  /-- Not at all, or up to so many times. -/
  | orNot (count : Nat)
  | any
deriving Repr, DecidableEq

def Often.of (o : Often) (p : Pattern) : Pattern := match o with
  | .once => p
  | .upTo count => both p (atMost (count - 1) p)
  | .orNot count => atMost count p
  | .any => many p

structure Notation where
  braces : Often := .any
  parentheses : Often := .once

mutual
/-- Parts one after the other, and what stands between `|`, up to a closing mark. -/
def readAll (n : Notation) : (fuel : Nat) → List Char → Option (Pattern × List Char)
  | 0, _ => none
  | fuel + 1, text => do
    let (p, rest) ← readRow n fuel text
    match rest with
    | '|' :: rest => do
      let (q, rest) ← readAll n fuel rest
      return (either p q, rest)
    | rest => return (p, rest)

def readRow (n : Notation) : (fuel : Nat) → List Char → Option (Pattern × List Char)
  | 0, _ => none
  | fuel + 1, text => match text with
    | ' ' :: rest | '+' :: rest | '\n' :: rest => readRow n fuel rest
    | [] | '|' :: _ | ']' :: _ | '>' :: _ | ')' :: _ | '}' :: _ => some (nothing, text)
    | c :: rest => do
      let (p, rest) ← match c with
        | '[' => inside n fuel ']' (either nothing) rest
        | '<' => inside n fuel '>' id rest
        | '(' => inside n fuel ')' n.parentheses.of rest
        | '{' => inside n fuel '}' n.braces.of rest
        | _ =>
          let name := text.takeWhile Char.isAlphanum
          if name.isEmpty then none else some (one (String.ofList name), text.drop name.length)
      let (p, rest) := match rest with
        | '*' :: rest => (many p, rest)
        | rest => (p, rest)
      let (q, rest) ← readRow n fuel rest
      return (if q = nothing then p else both p q, rest)

def inside (n : Notation) (fuel : Nat) (close : Char) (of : Pattern → Pattern) (text : List Char) : Option (Pattern × List Char) := match fuel with
  | 0 => none
  | fuel + 1 => do
    let (p, rest) ← readAll n fuel text
    match rest with
    | c :: rest => if c = close then some (of p, rest) else none
    | [] => none
end

/-- What a notation says, or nothing for one that is not well formed. -/
def read? (text : String) (n : Notation := {}) : Option Pattern := match readAll n (4 * text.length + 4) text.toList with
  | some (p, []) => some p
  | _ => none

/-- A pattern that fits nothing. -/
def never : Pattern := one ""

end Pattern

/-- What a notation says. A test of every page's notations says that they are well formed. -/
def pattern (text : String) (n : Pattern.Notation := {}) : Pattern := (Pattern.read? text n).getD Pattern.never

/-- The cluster at the start of a text of so many characters: the longest one that begins there, and among those of the same length the kind that is named first. `is` says whether a character is of a
class. `most` cuts a cluster that is longer. -/
def clusterOf? (kinds : List (String × Pattern)) (is : Nat → String → Bool) (size : Nat) (most : Nat := size) : Option (Nat × String) :=
  let found := kinds.filterMap fun (name, p) => (p.longest? is (min size most) 0).map (·, name)
  found.foldl (init := none) fun best (stop, name) => match best with
    | some (other, _) => if stop > other then some (stop, name) else best
    | none => if stop > 0 then some (stop, name) else none

end Fonts.Script
