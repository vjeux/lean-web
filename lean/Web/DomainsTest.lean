import Unicode.Idna.Laws
import Web.Domains

/-!
# Tests of ToASCII and ToUnicode on Strings

`suite unicode/idna` has the operations themselves. Here is what the URL Standard gives them: Strings, whose characters beyond U+FFFF are two code units, and the flags of its two callers.
-/

namespace Web.DomainsTest

open Domains Unicode.Idna

/-- The code units of a text. -/
def units (s : String) : List Nat := unitsOf (s.toList.map (·.toNat))

/-- The flags of “domain parser ToASCII” with _beStrict_ (URL §3.3). -/
def ofParser (beStrict : Bool) : Flags := { checkHyphens := beStrict, useStd3AsciiRules := beStrict, verifyDnsLength := beStrict }

theorem codePointsOf_ascii : ∀ {domain : List Nat}, domain.all isAscii = true → Ecma.Machine.Prim.codePointsOf domain = domain
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hu : Nat.beq (Nat.div u 1024) 54 = false := by
      have : u < 0x80 := by have := h.1; unfold isAscii at this; rwa [Nat.blt_eq] at this
      have hz : Nat.div u 1024 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hz]; rfl
    have ih := codePointsOf_ascii (domain := v :: vs) (by simp [h.2.1, h.2.2])
    unfold Ecma.Machine.Prim.codePointsOf
    simp only [hu, Bool.false_and, ih]

theorem unitsOf_ascii {text : List Nat} (h : text.all isAscii = true) : unitsOf text = text := by
  induction text with
  | nil => rfl
  | cons c text ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have hc : c < 0x80 := by have := h.1; unfold isAscii at this; rwa [Nat.blt_eq] at this
    unfold unitsOf at ih ⊢
    rw [List.flatMap_cons, ih h.2, Ecma.Utf16.unitsOfCodePoint, ite_eq_left (by omega)]
    rfl

/-- spec 020 FR10 (URL §3.3, domain parser, step 5): “When _beStrict_ is false and _domain_ is an ASCII string, the algorithm returns _domain_ lowercased regardless of Unicode ToASCII's outcome.” That
step doesn't ask ToASCII, and for every domain without a label in Punycode it would be the same: ToASCII gives it in small letters, and refuses none. -/
theorem toAscii_of_ascii {flags : Flags} {domain : List Nat} (ha : domain.all isAscii = true) (hp : ∀ l ∈ labels (domain.map small), behindPrefix? l = none)
    (hh : flags.checkHyphens = false) (hs : flags.useStd3AsciiRules = false) (hv : flags.verifyDnsLength = false) : Domains.toAscii flags domain = some (domain.map small) := by
  have hr : Unicode.reference ∈ Unicode.editions := by simp [Unicode.editions, Unicode.reference]
  rw [Domains.toAscii, codePointsOf_ascii ha, Unicode.Idna.toAscii_ascii hr ha hp hh hs hv]
  exact congrArg some (unitsOf_ascii (isAscii_map_small hr ha))

/-- spec 020 FR10: a domain with characters beyond ASCII and beyond U+FFFF becomes one in ASCII, and back. -/
theorem domains_are_strings :
    toAscii (ofParser false) (units "K\u00F6ln.😀.de") = some (units "xn--kln-sna.xn--e28h.de") ∧
      toUnicode (ofParser false) (units "xn--kln-sna.xn--e28h.de") = some (units "k\u00F6ln.😀.de") ∧ (units "😀").length = 2 ∧
      -- A lone surrogate is no text, so there is no domain.
      toAscii (ofParser false) [0xD83D] = none := by
  decide +kernel

/-- spec 020 FR10: what a page can write as a host is taken with the lenient flags, and refused with the strict ones, which only give a validation error (URL §3.3, domain parser, steps 1 to 3). -/
theorem strict_and_lenient_domains :
    ["a_b.c", "ab--c", "r3---sn-apo3", "-a.b-", "a..b", "a."].all (fun s =>
      toAscii (ofParser false) (units s) == some (units s) && toAscii (ofParser true) (units s) == none) = true := by
  decide +kernel

/-- spec 020 FR4: the types by which HTML finds the direction of a text (§3.2.6.4): letters of Latin, Hebrew and Arabic, a digit of each kind, a space, and a letter beyond U+FFFF. -/
theorem types_of_characters : [0x61, 0x5D0, 0x627, 0x31, 0x661, 0x20, 0x10A00].map typeOf = [n%"L", n%"R", n%"AL", n%"EN", n%"AN", n%"WS", n%"R"] := by decide +kernel

/-- spec 020 FR1: what a name of a URL pattern can begin with and go on with (URL Pattern §2.1): letters of every script, `$` and `_`, and digits only behind them; no space, no hyphen, and no colon. -/
theorem names_of_groups : [0x61, 0x24, 0x5F, 0xE9, 0x5D0, 0x31, 0x2D, 0x20, 0x3A].map (fun c => (startsAName c, goesOnInAName c)) =
    [(true, true), (true, true), (true, true), (true, true), (true, true), (false, true), (false, false), (false, false), (false, false)] := by decide +kernel

/-- spec 020 FR4: two types never have one name. -/
theorem nameOfType_injective (a b : Unicode.BidiClass) (h : nameOfType a = nameOfType b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide +kernel)

end Web.DomainsTest
