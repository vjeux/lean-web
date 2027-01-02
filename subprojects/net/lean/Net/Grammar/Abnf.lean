import Net.Wire.Codec

/-!
# Grammars in ABNF

Most fields of HTTP, addresses and the descriptions of a session are defined by rules in ABNF (RFC 5234): `token = 1*tchar`. A
rule is an `Abnf` here, and `Net/Gen/Grammar/` has those of every text, under their names. What a rule means is `Abnf.Gives`:
which bytes are one of its texts, and which other rules are found in them. `Net.Grammar.Find` has the function that finds them.
-/

namespace Net

/-- An element of a grammar in ABNF. A rule holds what it is, so that a name in Lean is the whole of its grammar. -/
inductive Abnf where
  /-- One byte of these: bit `b` is set when byte `b` is one of them. -/
  | byte (allowed : Nat)
  /-- Nothing at all. -/
  | nothing
  /-- One element and then another one. -/
  | both (first second : Abnf)
  /-- One of two elements. -/
  | either (first second : Abnf)
  /-- An element at least `least` and at most `most` times. -/
  | times (least : Nat) (most : Option Nat) (of : Abnf)
  /-- A rule, by its name. -/
  | rule (name : String) (is : Abnf)
  /-- The rule that is `depth` rules around this place, once more: a comment can have comments in it. -/
  | again (depth : Nat)
deriving Repr, DecidableEq, Inhabited

/-- A rule that was found in some bytes: from which byte up to which one, and the rules in it. -/
inductive Found where
  | mk (rule : String) (first stop : Nat) (parts : List Found)
deriving Repr, Inhabited

/-- Who has to do with a text: who writes it, or who reads it. A list can have more for who reads it (RFC 9110, 5.6.1). -/
inductive Side where
  | sender | recipient
deriving Repr, DecidableEq, Inhabited

namespace Abnf

/-! ## How a grammar is written -/

/-- One of two elements. Where both are one byte, it is one byte of both sets. -/
def or : Abnf → Abnf → Abnf
  | .byte a, .byte b => .byte (a ||| b)
  | a, b => .either a b

/-- One of several elements: "Elements separated by a forward slash (\"/\") are alternatives" (RFC 5234, 3.2). [RFC 5234: 3.2/3; 3.4/5, 6] -/
def oneOf : List Abnf → Abnf
  | [] => .byte 0
  | [a] => a
  | a :: more => a.or (oneOf more)

/-- Elements one after the other: "a simple, ordered string of values" (RFC 5234, 3.1). [RFC 5234: 2.3/29; 3.1/5; 3.4/10; RFC 7405: 2.1/22] -/
def inOrder : List Abnf → Abnf
  | [] => .nothing
  | [a] => a
  | a :: more => .both a (inOrder more)

/-- An element that can be there: `[foo bar]` is `*1(foo bar)` (RFC 5234, 3.8). [RFC 5234: 3.8/2, 4] -/
def optional (a : Abnf) : Abnf :=
  .times 0 (some 1) a

/-- One byte of a range: "A range of alternative numeric values can be specified compactly, using a dash" (RFC 5234, 3.4). [RFC 5234: 3.4/3, 10] -/
def range (first last : Nat) : Abnf :=
  .byte (2 ^ (last + 1) - 2 ^ first)

/-- These bytes one after the other: `%d13.10` (RFC 5234, 2.3). [RFC 5234: 2.3/10, 11, 15, 29, 31; 3.1/3, 4; RFC 7405: 2.1/22, 24] -/
def bytes (all : List Nat) : Abnf :=
  inOrder (all.map fun byte => range byte byte)

/-- This text as it stands here: `%s"aBc"` "will match only \"aBc\"" (RFC 7405, 2.1). [RFC 7405: 2.1/10, 18] -/
def exactly (own : String) : Abnf :=
  bytes (own.toList.map Char.toNat)

/-- This text, in upper or lower case: "ABNF strings are case insensitive and the character set for these strings is US-ASCII"
(RFC 5234, 2.3). [RFC 5234: 2.3/18, 23, 25; RFC 7405: 2.1/3, 10, 13, 15] -/
def text (own : String) : Abnf :=
  inOrder (own.toList.map fun c => (range c.toLower.toNat c.toLower.toNat).or (range c.toUpper.toNat c.toUpper.toNat))

/-! ## What it means -/

/-- What the elements of a grammar give: the bytes from `i` up to `j` are one of the texts of an element, with the rules that
are found in them. `around` are the rules around the element, the innermost first, and `deep` is how often a rule can stand in
itself: one that does is found there like any other. -/
inductive Gives (bytes : Bytes) : (deep : Nat) → (around : List Abnf) → Abnf → (i j : Nat) → List Found → Prop where
  | byte {deep around allowed i} (h : i < bytes.size) (is : allowed.testBit bytes[i].toNat = true) :
    Gives bytes deep around (.byte allowed) i (i + 1) []
  | nothing {deep around i} : Gives bytes deep around .nothing i i []
  | both {deep around a b i j k s t} (h : Gives bytes deep around a i j s) (h' : Gives bytes deep around b j k t) :
    Gives bytes deep around (.both a b) i k (s ++ t)
  | first {deep around a b i j t} (h : Gives bytes deep around a i j t) : Gives bytes deep around (.either a b) i j t
  | second {deep around a b i j t} (h : Gives bytes deep around b i j t) : Gives bytes deep around (.either a b) i j t
  | done {deep around most a i} : Gives bytes deep around (.times 0 most a) i i []
  | more {deep around least most a i j k s t} (room : most ≠ some 0) (h : Gives bytes deep around a i j s)
    (h' : Gives bytes deep around (.times (least - 1) (most.map (· - 1)) a) j k t) :
    Gives bytes deep around (.times least most a) i k (s ++ t)
  | rule {deep around name a i j t} (h : Gives bytes deep (.rule name a :: around) a i j t) :
    Gives bytes deep around (.rule name a) i j [.mk name i j t]
  | again {deep around depth a outer i j t} (is : around.drop depth = a :: outer)
    (h : Gives bytes deep outer a i j t) : Gives bytes (deep + 1) around (.again depth) i j t

variable {bytes : Bytes} {deep : Nat} {around : List Abnf}

theorem Gives.le {e i j t} (h : Gives bytes deep around e i j t) : i ≤ j := by
  induction h with
  | byte => omega
  | nothing => omega
  | both _ _ one two => omega
  | first _ ih => exact ih
  | second _ ih => exact ih
  | done => omega
  | more _ _ _ one two => omega
  | rule _ ih => exact ih
  | again _ _ ih => exact ih

theorem Gives.within {e i j t} (h : Gives bytes deep around e i j t) : i < j → j ≤ bytes.size := by
  induction h with
  | byte h => omega
  | nothing => omega
  | both h h' one two => have := h.le; have := h'.le; omega
  | first _ ih => exact ih
  | second _ ih => exact ih
  | done => omega
  | more _ h h' one two => have := h.le; have := h'.le; omega
  | rule _ ih => exact ih
  | again _ _ ih => exact ih

end Abnf

/-! ## What was found -/

namespace Found

/-- The name of the rule. -/
def rule : Found → String
  | .mk rule _ _ _ => rule

/-- The rules in it. -/
def parts : Found → List Found
  | .mk _ _ _ parts => parts

/-- Its text. -/
def text (bytes : Bytes) : Found → Bytes
  | .mk _ first stop _ => bytes.extract first stop

mutual
/-- The rules with this name in one that was found, itself first, but none that is inside of another one of them. -/
def named (name : String) : Found → List Found
  | .mk rule first stop parts => if rule = name then [.mk rule first stop parts] else allNamed name parts

/-- The same in several. -/
def allNamed (name : String) : List Found → List Found
  | [] => []
  | found :: more => found.named name ++ allNamed name more
end

/-- The texts of a rule of a grammar in what was found, in their order. A rule that is a set of bytes has no name that could be
found, and so there is no answer for one. -/
def texts (bytes : Bytes) (rule : Abnf) (found : List Found) : Option (List Bytes) :=
  match rule with
  | .rule name _ => some ((allNamed name found).map (·.text bytes))
  | _ => none

end Found
end Net
