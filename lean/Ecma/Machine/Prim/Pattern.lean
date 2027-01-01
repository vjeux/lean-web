import Ecma.Loops
import Ecma.Machine.Prim.Text
import Ecma.Notation.Utf16

/-!
# Regular expressions

The primitives of the pattern semantics (§22.2.2): CharSets, what the Unicode Character Database says about them, and
questions about the Parse Nodes of a pattern.
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-! ## Canonicalize (§22.2.2.7.3)

Canonicalize is an algorithm that the machine runs. Two sentences ask for it for every member of a CharSet, and a CharSet
can have a million. So it is a function here too, with a list of the characters that it can take to a given one. -/

/-- Canonicalize for a RegExp Record: `unicode` is HasEitherUnicodeFlag, and `ignoreCase` is its [[IgnoreCase]]. -/
def canonicalize (U : Unicode) (unicode ignoreCase : Bool) (c : Nat) : Nat :=
  match ignoreCase, unicode with
  | false, _ => c
  | true, true => U.fold c
  | true, false => match encode (U.upper c) with
    | [u] => match Nat.ble 128 c && Nat.blt u 128 with
      | true => c
      | false => u
    | _ => c

/-- The other characters that Canonicalize can take to `c`. -/
def canonicalSources (U : Unicode) (unicode ignoreCase : Bool) (c : Nat) : List Nat :=
  match ignoreCase, unicode with
  | false, _ => []
  | true, true => U.foldSources c
  | true, false => U.upperSources c

/-- Whether Canonicalize takes a member of a set of characters to `c`. -/
def hasCanonical (U : Unicode) (unicode ignoreCase : Bool) (A : Chars) (c : Nat) : Bool :=
  (A.contains c && Nat.beq (canonicalize U unicode ignoreCase c) c) ||
    (canonicalSources U unicode ignoreCase c).any fun a => A.contains a && Nat.beq (canonicalize U unicode ignoreCase a) c

/-- The characters that are not in `A` and that Canonicalize takes to one in it. -/
def extraCharacters (U : Unicode) (unicode ignoreCase : Bool) (A : Chars) : Chars :=
  (A.toList.flatMap (canonicalSources U unicode ignoreCase)).foldl (fun B c =>
    match !A.contains c && A.contains (canonicalize U unicode ignoreCase c) with
    | true => B.union (Chars.interval c c)
    | false => B) []

theorem encode_eq_single {cs : List Nat} {u : Nat} (h : encode cs = [u]) : cs = [u] := by
  match cs with
  | [] => cases h
  | c :: cs =>
    unfold encode at h
    split at h
    · injection h with h₁ h₂
      subst h₁
      match cs with
      | [] => rfl
      | d :: ds => unfold encode at h₂; split at h₂ <;> cases h₂
    · cases h

/-- Every character that Canonicalize takes to another one is among the sources of that one. -/
theorem mem_canonicalSources {U : Unicode} (hf : ∀ c, U.fold c = c ∨ c ∈ U.foldSources (U.fold c))
    (hu : ∀ c d, U.upper c = [d] → d = c ∨ c ∈ U.upperSources d) (unicode ignoreCase : Bool) (c : Nat) :
    canonicalize U unicode ignoreCase c = c ∨
      c ∈ canonicalSources U unicode ignoreCase (canonicalize U unicode ignoreCase c) := by
  unfold canonicalize canonicalSources
  cases ignoreCase with
  | false => exact .inl rfl
  | true =>
    cases unicode with
    | true => exact hf c
    | false =>
      simp only
      split
      · next u h =>
        split
        · exact .inl rfl
        · exact hu c u (encode_eq_single h)
      · exact .inl rfl

/-- spec 011 FR2: “there exists a CharSetElement in” `A` “containing exactly one character _a_ such that Canonicalize(_rer_,
_a_) is” `c` (§22.2.2.7.1). -/
theorem hasCanonical_iff (M : Model) (unicode ignoreCase : Bool) (A : Chars) (c : Nat) :
    hasCanonical M.unicode unicode ignoreCase A c = true ↔
      ∃ a, A.contains a = true ∧ canonicalize M.unicode unicode ignoreCase a = c := by
  unfold hasCanonical
  rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.any_eq_true]
  constructor
  · rintro (⟨h, h'⟩ | ⟨a, _, h⟩)
    · exact ⟨c, h, h'⟩
    · rw [Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨a, h⟩
  · rintro ⟨a, h, rfl⟩
    rcases mem_canonicalSources M.laws.mem_foldSources M.laws.mem_upperSources unicode ignoreCase a with h' | h'
    · rw [h']; exact .inl ⟨h, h'⟩
    · exact .inr ⟨a, h', by rw [Bool.and_eq_true, Nat.beq_eq]; exact ⟨h, rfl⟩⟩

/-! ## CharSets (§22.2.2.1, §22.2.2.9) -/

/-- The CharSetElement that an element of a List stands for: a character, or a sequence of characters as a List. -/
def charSetElement (σ : M.Store) : Value M → Option (List Nat)
  | .math (.int (.ofNat c)) => some [c]
  | .list r => natsOf (M.elems σ r)
  | _ => none

/-- The CharSet of the elements that values stand for. -/
def charSetOf (σ : M.Store) : List (Value M) → Option CharSet
  | [] => some .empty
  | v :: vs => match charSetElement σ v, charSetOf σ vs with
    | some s, some A => some ((CharSet.single s).union A)
    | _, _ => none

/-- `charSetOf` in a loop: the elements first, and then their union from the last one on. -/
def charSetOfLoop (σ : M.Store) (vs : List (Value M)) : Option CharSet :=
  (eachOnto (charSetElement σ) [] vs).map fun ss => ss.reverse.foldl (fun A s => (CharSet.single s).union A) .empty

@[csimp] theorem charSetOf_eq : @charSetOf = @charSetOfLoop := by
  funext M σ vs
  let each : List (Value M) → Option (List (List Nat)) := fun vs => eachOnto (charSetElement σ) [] vs
  suffices h : ∀ vs, charSetOf σ vs = (vs.mapM (charSetElement σ)).map fun ss => ss.foldr (fun s A => (CharSet.single s).union A) .empty by
    rw [h, charSetOfLoop]
    congr 1
    · funext ss; rw [List.foldl_reverse]
    · refine eq_eachOnto _ (List.mapM (charSetElement σ)) rfl (fun v vs => ?_) vs
      rw [List.mapM_cons]
      cases charSetElement σ v <;> cases vs.mapM (charSetElement σ) <;> rfl
  intro vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [charSetOf, ih, List.mapM_cons]
    cases charSetElement σ v <;> cases vs.mapM (charSetElement σ) <;> rfl

def charSet (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match charSetOf σ (M.elems σ r) with
    | some A => pure (.charSet A) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- A CharSet from two. -/
def ofTwoSets (f : CharSet → CharSet → CharSet) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.charSet A, .charSet B] => pure (.charSet (f A B)) σ
  | _ => badArgs σ

def charSetUnion (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := ofTwoSets .union args σ
def charSetIntersection (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := ofTwoSets .inter args σ
def charSetDifference (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := ofTwoSets .diff args σ

/-- A CharSet of characters. -/
def characters (A : Chars) (σ : M.Store) : Res M (Value M) := pure (.charSet ⟨A, []⟩) σ

def characterRange (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat a)), .math (.int (.ofNat b))] => match Nat.ble a b with
    | true => characters (Chars.interval a b) σ
    | false => badArgs σ
  | _ => badArgs σ

def onlyElement (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.charSet A] => match A.elements with
    | [s] => newList (nats s) σ
    | _ => badArgs σ
  | _ => badArgs σ

def onlyCharacter (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.charSet A] => match A.elements with
    | [[c]] => pure (nat c) σ
    | _ => badArgs σ
  | _ => badArgs σ

def singleCharacters (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.charSet A] => characters A.chars σ
  | _ => badArgs σ

/-- A new List for each sequence of characters. -/
def newLists : List (List Nat) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | s :: ss, σ => match M.alloc σ n%"List" [] with
    | (r, σ) => match newLists ss (M.setElems σ r (nats s)) with
      | (vs, σ) => (.list r :: vs, σ)

/-- `newLists` in a loop. -/
def newListsLoop : (done : List (Value M)) → List (List Nat) → M.Store → List (Value M) × M.Store
  | done, [], σ => (done.reverse, σ)
  | done, s :: ss, σ => match M.alloc σ n%"List" [] with
    | (r, σ) => newListsLoop (.list r :: done) ss (M.setElems σ r (nats s))

theorem newListsLoop_eq : ∀ (ss : List (List Nat)) (done : List (Value M)) (σ : M.Store),
    newListsLoop done ss σ = (done.reverse ++ (newLists ss σ).1, (newLists ss σ).2)
  | [], done, σ => by simp [newListsLoop, newLists]
  | s :: ss, done, σ => by simp [newListsLoop, newLists, newListsLoop_eq ss]

def newListsByLoop (ss : List (List Nat)) (σ : M.Store) : List (Value M) × M.Store := newListsLoop [] ss σ

@[csimp] theorem newLists_eq : @newLists = @newListsByLoop := by
  funext M ss σ; rw [newListsByLoop, newListsLoop_eq]; rfl

/-- A List of Lists. -/
def listOfLists (ss : List (List Nat)) (σ : M.Store) : Res M (Value M) :=
  match newLists ss σ with
  | (vs, σ) => newList vs σ

/-- The sequences are in this order in the CharSet, and the only one with fewer than 2 characters is the empty one. -/
def stringsByLength (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.charSet A] => listOfLists (A.strings.filter fun s => !s.isEmpty) σ
  | _ => badArgs σ

def charSetElements (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.charSet A] => listOfLists A.elements σ
  | _ => badArgs σ

def allCodePoints (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  characters (Chars.interval 0 0x10FFFF) σ

def allCodeUnits (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  characters (Chars.interval 0 0xFFFF) σ

def unfoldedCodePoints (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  characters ((Chars.interval 0 0x10FFFF).diff M.unicode.folded) σ

/-- HasEitherUnicodeFlag and [[IgnoreCase]] of a RegExp Record. -/
def flagsOf (σ : M.Store) (rer : Ref) : Option (Bool × Bool) :=
  match M.field σ rer n%"Unicode", M.field σ rer n%"UnicodeSets", M.field σ rer n%"IgnoreCase" with
  | .bool u, .bool v, .bool i => some (u || v, i)
  | _, _, _ => none

def extraWordCharacters (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record rer, .charSet A] => match flagsOf σ rer with
    | some (unicode, ignoreCase) => characters (extraCharacters M.unicode unicode ignoreCase A.chars) σ
    | none => badArgs σ
  | _ => badArgs σ

/-! ### Properties (§22.2.2.9.7, §22.2.2.9.8) -/

/-- The name that a value is as a source text. A text that is not ASCII is no name of the database. -/
def nameOf (σ : M.Store) (v : Value M) : Option Name :=
  match codePointsVal σ v with
  | some cps => nameOfText cps 0
  | none => none

/-- The canonical name of the value `v` of the property `p`, both source texts. -/
def canonicalValue (σ : M.Store) (p v : Value M) : Option Name :=
  match nameOf σ p, nameOf σ v with
  | some p, some v => M.unicode.canonicalValue p v
  | _, _ => none

def canonicalPropertyValue (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [p, v] => match canonicalValue σ p v with
    | some c => pure (.text (M.strOfUnits c.bytes)) σ
    | none => badArgs σ
  | _ => badArgs σ

def charactersWithProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [p, v] => match nameOf σ p, canonicalValue σ p v with
    | some p, some c => match M.unicode.withValue p c with
      | some A => characters A σ
      | none => badArgs σ
    | _, _ => badArgs σ
  | _ => badArgs σ

def elementsWithProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [p] => match nameOf σ p with
    | some p => match M.unicode.withProperty p with
      | some A => pure (.charSet A) σ
      | none => .fail (.unsupported p) σ
    | none => badArgs σ
  | _ => badArgs σ

/-! ## Parse Nodes and the input -/

def nodesIn (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => newList ((n.instances nt []).map (.node t)) σ
  | _ => badArgs σ

/-- The index of a character among those of a text (§22.2.7.2), and the store. -/
def indexIn (r : Ref) (unit : Nat) (σ : M.Store) : Res M (Value M) :=
  match charactersOf unit (M.elems σ r) with
  | some (_, i) => .ok (nat i) σ
  | none => badArgs σ

/-- `indexIn`, as compiled code does it: the model knows how far it came the last time (`Ops.characters`). -/
def indexKnowing (r : Ref) (unit : Nat) (σ : M.Store) : Res M (Value M) :=
  match M.characters σ r unit with
  | (some (_, i), σ) => .ok (nat i) σ
  | (none, σ) => badArgs σ

/-- spec 011 FR18, spec 002 FR3: it gives the same, and the store is the same. -/
@[csimp] theorem indexIn_eq : @indexIn = @indexKnowing := by
  funext M r unit σ
  unfold indexIn indexKnowing
  rw [M.laws.characters_eq]
  cases charactersOf unit (M.elems σ r) <;> rfl

def characterIndex (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .math (.int (.ofNat unit))] => indexIn r unit σ
  | _ => badArgs σ

/-! ## The text of a pattern (§22.2.6.13.1) -/

/-- How a line terminator is written after a backslash. -/
def escapeOf : Nat → Option (List Nat)
  | 0x0A => some [0x6E]
  | 0x0D => some [0x72]
  | 0x2028 => some [0x75, 0x32, 0x30, 0x32, 0x38]
  | 0x2029 => some [0x75, 0x32, 0x30, 0x32, 0x39]
  | _ => none

/-- A pattern as a |RegularExpressionLiteral| can have it: with a backslash before a `/` that is not in a class, and with
line terminators as escapes. `inClass` says whether a `[` is open, and `escaped` whether a backslash is just before. -/
def escapeFrom : (inClass escaped : Bool) → List Nat → List Nat
  | _, _, [] => []
  | inClass, escaped, u :: us => match escapeOf u, escaped with
    | some e, true => e ++ escapeFrom inClass false us
    | some e, false => 0x5C :: e ++ escapeFrom inClass false us
    | none, true => u :: escapeFrom inClass false us
    | none, false => match u with
      | 0x5C => u :: escapeFrom inClass true us
      | 0x5B => u :: escapeFrom true false us
      | 0x5D => u :: escapeFrom false false us
      | 0x2F => match inClass with
        | true => u :: escapeFrom inClass false us
        | false => 0x5C :: u :: escapeFrom inClass false us
      | _ => u :: escapeFrom inClass false us

/-- `escapeFrom` in a loop. -/
def escapeLoop : (done : List Nat) → (inClass escaped : Bool) → List Nat → List Nat
  | done, _, _, [] => done.reverse
  | done, inClass, escaped, u :: us => match escapeOf u, escaped with
    | some e, true => escapeLoop (e.reverse ++ done) inClass false us
    | some e, false => escapeLoop (e.reverse ++ 0x5C :: done) inClass false us
    | none, true => escapeLoop (u :: done) inClass false us
    | none, false => match u with
      | 0x5C => escapeLoop (u :: done) inClass true us
      | 0x5B => escapeLoop (u :: done) true false us
      | 0x5D => escapeLoop (u :: done) false false us
      | 0x2F => match inClass with
        | true => escapeLoop (u :: done) inClass false us
        | false => escapeLoop (u :: 0x5C :: done) inClass false us
      | _ => escapeLoop (u :: done) inClass false us

theorem escapeLoop_eq : ∀ (us done : List Nat) (inClass escaped : Bool),
    escapeLoop done inClass escaped us = done.reverse ++ escapeFrom inClass escaped us
  | [], done, _, _ => by simp [escapeLoop, escapeFrom]
  | u :: us, done, inClass, escaped => by
    unfold escapeLoop escapeFrom
    cases escapeOf u <;> cases escaped <;> simp only [escapeLoop_eq us, List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.append_assoc, List.cons_append, List.nil_append]
    split <;> first | rfl | (cases inClass <;> simp)

def escapeByLoop (inClass escaped : Bool) (us : List Nat) : List Nat := escapeLoop [] inClass escaped us

@[csimp] theorem escapeFrom_eq : @escapeFrom = @escapeByLoop := by
  funext inClass escaped us; rw [escapeByLoop, escapeLoop_eq]; rfl

/-- "If _P_ is the empty String, this specification can be met by letting _S_ be *"(?:)"*." -/
def escapePattern : List Nat → List Nat
  | [] => (u%"(?:)").units
  | us => escapeFrom false false us

def escapedPattern (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str p, .str _] => newString (escapePattern (M.strUnits p)) σ
  | _ => badArgs σ

/-- spec 012 FR8: what V8 answers for these patterns. -/
example : [u%"", u%"a/b", u%"[/]/", u%"\\/", u%"\\\\/", u%"\n", u%"\\\n", u%"\\[/", u%"[\\]/]"].map
      (fun p => escapePattern p.units) =
    [u%"(?:)", u%"a\\/b", u%"[/]\\/", u%"\\/", u%"\\\\\\/", u%"\\n", u%"\\n", u%"\\[\\/", u%"[\\]/]"].map (·.units) := by
  decide

end Ecma.Machine.Prim
