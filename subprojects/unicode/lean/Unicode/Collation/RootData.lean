import Unicode.Table

/-!
# What a root collation is made of

The root collation of Unicode's locale data is the default table with a few differences (UTS #35 Part 5, `#Root_Collation`).
`cargo xtask gen` writes these for each release, and `Unicode.Collation.Root` makes a table of them.
-/

namespace Unicode.Collation

/-- What a release has otherwise than the default table of its version of Unicode. [grouping_classes_of_characters/prose-1/1, 2; reordering-groups-for-allkeystxt/prose-1/1, 2] -/
structure RootData where
  release : String
  unicode : String
  /-- The highest first weight of a variable element. All from the lowest one up to it are variable. -/
  lastVariable : Nat
  /-- The lowest and the highest second weight of an element without a first one that stands by itself. -/
  marks : Nat × Nat
  /-- From which second weight on an element without a first one tells a variant of a letter from it, as `æ` from `ae`. In `FractionalUCA.txt` it is a part of this letter then, but in the strings of `apart`. -/
  variants : Nat
  apart : List (List Nat)
  /-- Each group of characters that can be moved, by one character of it, with the lowest first weight that it has. -/
  groups : List (Nat × Nat)
  /-- The entries that the default table does not have, or has with other weights, each element as the number that the tables
  of the library have for it. -/
  own : List (List Nat × List Nat)
  /-- The entries that count only behind certain characters, each with these, its string and its elements. They say what contractions of the default table say that begin with these characters, and a text without them is read faster. -/
  prefixes : List (List Nat × List Nat × List Nat) := []
  /-- Where each ideograph stands in the order by radical and stroke, from 1 on. -/
  ideographs : Table
  /-- The codes of scripts that the release has and no Character Database here, in small letters: those of `validity/script.xml` that are in use, special ones or given up, and none that are reserved or private. -/
  scripts : List String
  /-- The scripts of a newer Character Database, which the release has no code for. -/
  withoutScripts : List String := []

end Unicode.Collation
