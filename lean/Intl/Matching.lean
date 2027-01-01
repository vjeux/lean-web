/-!
# Matching of language tags

RFC 4647: whether a tag such as `de-Latn-DE` is one that somebody asked for by a range such as `de-*-DE`. `:lang()` of CSS filters by it (Selectors 4, the language pseudo-class). The rest of the RFC is said by
other texts here: the lookup by ECMA-402, in steps of its own (`LookupMatchingLocaleByPrefix`), and basic filtering is for servers, which read ranges in `Accept-Language`.

Subtags are strings of ASCII here, and a tag or a range is the list of them. Case has no meaning in either.
-/

namespace Intl.Matching

/-- A language tag, or a language range, by its subtags. -/
abbrev Subtags := List String

/-- The subtags between hyphens (§3.3.2, step 1). -/
def subtags (s : String) : Subtags := s.splitOn "-"

/-- §2: case means nothing in a tag or in a range. -/
def sameSubtag (a b : String) : Bool := a.toLower == b.toLower

/-- §3.3.2, step 3: what is left of the range is found in what is left of the tag, in its order. A subtag of the tag that is not asked for is passed over unless it is a single character, behind which is another
part of the tag. -/
def matchesRest : (range tag : Subtags) → Bool
  | [], _ => true
  | r :: range, tag =>
    if r == "*" then matchesRest range tag
    else match tag with
      | [] => false
      | t :: tag => if sameSubtag r t then matchesRest range tag else if t.length == 1 then false else matchesRest (r :: range) tag
termination_by range tag => (range.length, tag.length)

/-- §3.3.2: an extended range matches a tag whose first subtag is its first one, or any when that is `*`, and that has the others in their order. -/
def matchesExtended (range tag : Subtags) : Bool := match range, tag with
  | r :: range, t :: tag => (r == "*" || sameSubtag r t) && matchesRest range tag
  | _, _ => false

end Intl.Matching
