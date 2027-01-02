/-!
# Matching of language tags

RFC 4647: whether a tag such as `de-Latn-DE` is one that somebody asked for by a range such as `de-*-DE`. `:lang()` of CSS filters by it (Selectors 4, the language pseudo-class), through the operation
`MatchesByExtendedFiltering` of a page's host. The rest of the RFC is said by other texts here: the lookup by ECMA-402, in steps of its own (`LookupMatchingLocaleByPrefix`), and basic filtering is for
servers, which read ranges in `Accept-Language`.

A tag and a range are texts by their code units, and here they are lists of subtags. Case has no meaning in either.
-/

namespace Intl.Matching

/-- A language tag, or a language range, by its subtags. [RFC 4647: 2/8; 2.2/2] -/
abbrev Subtags := List (List Nat)

/-- The subtags between hyphens (§3.3.2, step 1). [RFC 4647: 3.3.2/6] -/
def subtags : List Nat → Subtags
  | [] => [[]]
  | c :: rest => if c == 0x2D then [] :: subtags rest else match subtags rest with
    | [] => [[c]]
    | first :: others => (c :: first) :: others

/-- A letter of ASCII in lowercase. -/
def lower (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 0x20 else c

/-- §2: case means nothing in a tag or in a range. [RFC 4647: 2/12, 13; 3.2/8; 3.3.2/7] -/
def sameSubtag (a b : List Nat) : Bool := a.map lower == b.map lower

/-- What is behind the first subtag of a tag that is this one. One that is not asked for is passed over unless it is a single character, behind which is another part of the tag (§3.3.2, step 3). [RFC 4647: 3.3.2/15] -/
def behind (wanted : List Nat) : Subtags → Option Subtags
  | [] => none
  -- [RFC 4647: 3.3.2/16 to 18, 23]
  | t :: tag => if sameSubtag wanted t then some tag else if t.length == 1 then none else behind wanted tag

/-- §3.3.2, step 3: what is left of the range is found in what is left of the tag, in its order, and `*` says nothing. [RFC 4647: 3.3.2/13] -/
def matchesRest : (range tag : Subtags) → Bool
  -- [RFC 4647: 3.3/3, 4; 3.3.2/20 to 22]
  | [], _ => true
  -- [RFC 4647: 2/10; 2.2/7 to 9; 3.3.2/14]
  | r :: range, tag => if r == [0x2A] then matchesRest range tag else match behind r tag with
    -- [RFC 4647: 3.3/5, 6]
    | some tag => matchesRest range tag
    | none => false

/-- §3.3.2: an extended range matches a tag whose first subtag is its first one, or any when that is `*`, and that has the others in their order. [RFC 4647: 3.3.2/1, 3, 24 to 35] -/
def matchesExtended (range tag : Subtags) : Bool := match range, tag with
  -- [RFC 4647: 2/10; 2.2/7; 3.3.2/9 to 11, 40]
  | r :: range, t :: tag => (r == [0x2A] || sameSubtag r t) && matchesRest range tag
  | _, _ => false

end Intl.Matching
