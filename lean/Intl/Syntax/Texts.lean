import Intl.Data.Gen.Syntax.V48
import Intl.Data.Gen.Syntax.V49

/-!
# The grammars of UTS #35

The productions of the text, by the version of it: what an identifier is (Part 1), a set of characters and a plural rule (Part 3). They are generated from the pages, so each one is the text's
own; `spec-data/uts35/<version>/grammars.txt` has the few that are otherwise, and why. That of identifiers of units is not here: ECMA-402 has a list of units, and an algorithm for quotients of two (§6.6).
-/

namespace Intl.Syntax

/-- The grammars of a version of UTS #35. -/
structure Texts where
  /-- Identifiers of languages and locales, with their keys and values (Part 1, `#Unicode_locale_identifier`). -/
  core : Grammar
  /-- Sets of characters (Part 1, `#UnicodeSet_syntax`). -/
  sets : Grammar
  /-- Plural rules with their samples (Part 3, `#Plural_rules_syntax`). -/
  numbers : Grammar

open Intl.Data.Gen.Syntax in
/-- The grammars of version 49, the latest one. [RFC 6497: 2.1/5, 24, 26; 2.2/1 to 6, 8 to 10, 17; 2.5/11] -/
def latest : Texts := { core := V49.core, sets := V49.sets, numbers := V49.numbers }

open Intl.Data.Gen.Syntax in
/-- The grammars of version 48, whose data Node's ICU has. -/
def before : Texts := { core := V48.core, sets := V48.sets, numbers := V48.numbers }

end Intl.Syntax
