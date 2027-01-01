import Intl.Matching

/-!
# Tests of the matching of language tags

The examples of RFC 4647, by their sections.
-/

namespace Intl.Matching

/-- The tags of a list that a range matches. -/
def found (range : String) (tags : List String) : List String :=
  let of (text : String) := subtags (text.toList.map Char.toNat)
  tags.filter fun tag => matchesExtended (of range) (of tag)

/-- spec 017 FR10 (RFC 4647 §3.3.2): the tags that `de-*-DE` matches and those that it does not, and the same for `de-DE`. -/
def extendedFiltering : Bool :=
  let yes := ["de-DE", "de-de", "de-Latn-DE", "de-Latf-DE", "de-DE-x-goethe", "de-Latn-DE-1996", "de-Deva-DE"]
  ["de-*-DE", "de-DE"].all (fun range => found range (yes ++ ["de", "de-x-DE", "de-Deva"]) == yes) && found "*-CH" ["de-CH", "fr-Latn-CH", "ch", "it"] == ["de-CH", "fr-Latn-CH"]

/-- spec 017 FR10 (RFC 4647 §2, §2.2, §3.3): `*` alone matches every tag, one behind the first place says nothing, and a range matches longer tags and no shorter ones. -/
def wildcards : Bool :=
  let tags := ["de", "de-CH", "de-CH-1996", "de-Latn-CH", "fr-CH"]
  found "*" ["de", "i-default", "x-any"] == ["de", "i-default", "x-any"] &&
    ["de-CH", "de-*-CH", "de-CH-*", "DE-ch"].all fun range => found range tags == ["de-CH", "de-CH-1996", "de-Latn-CH"]

#guard extendedFiltering
#guard wildcards

end Intl.Matching
