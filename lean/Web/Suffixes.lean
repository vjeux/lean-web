import Ecma.Utf16
import Web.Domains
import Web.Gen.Url.R202608.Suffixes

/-!
# The algorithm of the Public Suffix List

What the URL Standard's “public suffix” and “registrable domain” ask for (URL §3.2): “the public suffix determined by running the Public Suffix List algorithm with _host_ as domain”. The algorithm is the
list's own (`docs/format.md` of its repository, “Formal algorithm”, “Definitions”, “Algorithm” and its notes), and the rules are the pinned file, made into Lean by `cargo xtask gen`
(`Web.Gen.Url.R202608.Suffixes`).

“The domain, as well as all rules from the Public Suffix List, must be canonicalized in the normal way for hostnames - lowercase, Punycode (RFC 3492) - prior to being compared.” A domain that comes here is a
host of the URL Standard, which its host parser has made lowercase and ASCII already; the rules, which the file writes in Unicode, are made so once, by UTS #46's ToASCII without checks, as browsers do with
the list.
-/

namespace Web.Suffixes

open Unicode.Idna (Flags)

/-- A label of a rule as a host has it: lowercase and Punycode. -/
def canonical (label : List Nat) : List Nat :=
  let flags : Flags := { checkHyphens := false, checkBidi := false, checkJoiners := false, useStd3AsciiRules := false, verifyDnsLength := false }
  (Domains.toAscii flags label).getD label

/-- A rule: its labels from right to left, canonical, and whether it is an exception rule (“Definitions”: “If it does, it is labelled as an "exception rule" and then treated as if the exclamation
mark is not present”). -/
structure Rule where
  labels : List (List Nat)
  isException : Bool

/-- The rules of the list. -/
def rules : List Rule := Gen.Url.R202608.Suffixes.rules.map fun (labels, isException) =>
  { labels := (labels.map fun label => canonical label.units).reverse, isException }

/-- The wildcard, `*`. -/
def wildcard : List Nat := [0x2A]

/-- “A domain is said to match a rule if and only if”: it has as many labels as the rule or more, and, from the right, each label of the rule is the domain's or `*`. Both are from right to left. -/
def isMatchedBy : (domain rule : List (List Nat)) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | d :: ds, r :: rs => (r == wildcard || r == d) && isMatchedBy ds rs

/-- The labels of a domain from right to left, and whether it ends with a dot: “A domain or rule can be split into a list of labels using the separator "." (dot)”, and a trailing dot is kept apart
(Note 3). -/
def labelsOf (domain : List Nat) : List (List Nat) × Bool :=
  let isDotted := domain.getLast? == some 0x2E
  let body := if isDotted then domain.dropLast else domain
  ((body.splitOn 0x2E).reverse, isDotted)

/-- “The prevailing rule”: an exception rule that matches, else the matching rule with the most labels, else `*` (“If no rules match, the prevailing rule is "*"”). Of an exception rule its leftmost
label is removed. Of two that match with as many labels the first counts; the file has no two such. -/
def prevailing (domain : List (List Nat)) : List (List Nat) :=
  let matching := rules.filter fun rule => isMatchedBy domain rule.labels
  match matching.find? (·.isException) with
  | some rule => rule.labels.dropLast
  | none => (matching.foldl (fun best rule => if best.length < rule.labels.length then rule.labels else best) [wildcard])

/-- The labels of a domain that the prevailing rule takes, from the right: “The public suffix is the set of labels from the domain which match the labels of the prevailing rule”. -/
def publicSuffixLabels (domain : List (List Nat)) : List (List Nat) := domain.take (prevailing domain).length

/-- A domain of these labels, from right to left, with a dot behind it if `isDotted`. -/
def written (labels : List (List Nat)) (isDotted : Bool) : List Nat :=
  [0x2E].intercalate labels.reverse ++ (if isDotted then [0x2E] else [])

/-- The public suffix of a domain: “A trailing dot shall be added if the domain included one.” -/
def publicSuffix (domain : List Nat) : List Nat :=
  let (labels, isDotted) := labelsOf domain
  written (publicSuffixLabels labels) isDotted

/-- The registrable domain: “the public suffix plus one additional label”. None when the domain has no label in front of its public suffix. -/
def registrableDomain (domain : List Nat) : Option (List Nat) :=
  let (labels, isDotted) := labelsOf domain
  let suffix := publicSuffixLabels labels
  if suffix.length < labels.length then some (written (labels.take (suffix.length + 1)) isDotted) else none

end Web.Suffixes
