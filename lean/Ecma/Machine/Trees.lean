import Ecma.Machine.Step

/-!
# Texts that were parsed before

A program makes the same regular expression again and again: a literal in a loop has its pattern parsed every time that it is evaluated (§13.2.7.3), and
a pattern can have millions of characters. Compiled code keeps the last texts with their Parse Nodes. Each comes with the proof that the parser gives this
tree for this text, so what is kept changes no answer, and the steps of a run are the same.

"New Parse Nodes are instantiated for each invocation of the parser" (§5.1.4): the nodes of two invocations are told apart by the Record of their text,
which is a new one each time here as well.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- A text with what the parser gives for it. -/
structure Parsed (M : Model) (parser : ParserOps) where
  goal : Nat
  args : Nat
  strict : Bool
  text : M.Str
  root : ParseNode
  right : parser.parse goal args strict (M.strUnits text) = .ok root

/-- The texts that are kept, the one that was asked for last in front. -/
abbrev Trees (M : Model) (parser : ParserOps) := List (Parsed M parser)

namespace Trees

variable {parser : ParserOps}

/-- How many code units the texts that are kept have together, but for one, which is kept however long it is. -/
def room : Nat := 65536

/-- How many texts are kept at most. An element of a String is found by parsing its index (§7.1.21, §10.4.3.5), so a loop over a String asks for a text in each of its turns. -/
def most : Nat := 256

/-- Whether `x` is for this text. -/
@[inline] def isFor (goal args : Nat) (strict : Bool) (text : M.Str) (x : Parsed M parser) : Bool :=
  Nat.beq x.goal goal && Nat.beq x.args args && x.strict == strict && M.strIs x.text text

theorem isFor_right {goal args : Nat} {strict : Bool} {text : M.Str} {x : Parsed M parser} (h : isFor goal args strict text x = true) :
    parser.parse goal args strict (M.strUnits text) = .ok x.root := by
  unfold isFor at h
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hg, ha⟩, hs⟩, ht⟩ := h
  rw [← (M.laws.strIs_iff _ _).mp ht, ← hg, ← ha, ← hs]
  exact x.right

/-- Whether a text is longer than all others together may be. -/
@[inline] def isLong (text : M.Str) : Bool := Nat.blt room (M.strLength text)

/-- Some of the texts, the first ones that are at most `n` and at most `units` long together. A long one is beside them: the first one, when `long` allows it. -/
def within (units n : Nat) (long : Bool) : Trees M parser → Trees M parser
  | [] => []
  | x :: xs => match n with
    | 0 => []
    | n + 1 => match isLong x.text with
      | true => match long with
        | true => x :: within units n false xs
        | false => within units (n + 1) false xs
      | false => match Nat.ble (M.strLength x.text) units with
        | true => x :: within (units - M.strLength x.text) n long xs
        | false => within units (n + 1) long xs

/-- What is kept with one text more. -/
def add (x : Parsed M parser) (kept : Trees M parser) : Trees M parser := match isLong x.text with
  | true => x :: within room (most - 1) false kept
  | false => x :: within (room - M.strLength x.text) (most - 1) true kept

/-- What the parser gives for a text, and what is kept then. This is no part of `parse`: what `kept` doesn't have has gone when the parser begins, for a tree takes hundreds of bytes for each character of its text. -/
@[noinline] def anew (kept : Trees M parser) (goal args : Nat) (strict : Bool) (text : M.Str) : Except ParseFailure ParseNode × Trees M parser :=
  match hp : parser.parse goal args strict (M.strUnits text) with
  | .ok root => (.ok root, add ⟨goal, args, strict, text, root, hp⟩ kept)
  | .error why => (.error why, kept)

theorem anew_eq (kept : Trees M parser) (goal args : Nat) (strict : Bool) (text : M.Str) :
    (anew kept goal args strict text).1 = parser.parse goal args strict (M.strUnits text) := by
  unfold anew
  split <;> next h => exact h.symm

/-- The texts that stay while this one is parsed: a long one makes room for a long one. -/
def besides (text : M.Str) (kept : Trees M parser) : Trees M parser := match isLong text with
  | true => kept.filter fun x => !isLong x.text
  | false => kept

/-- The first text that `p` is true of, and the others without it; `before` are those before these, the last one first. -/
def take (p : Parsed M parser → Bool) (before : Trees M parser) : Trees M parser → Option (Parsed M parser × Trees M parser)
  | [] => none
  | x :: xs => match p x with
    | true => some (x, before.reverseAux xs)
    | false => take p (x :: before) xs

theorem take_right {p : Parsed M parser → Bool} {x : Parsed M parser} {others : Trees M parser} :
    ∀ {xs before : Trees M parser}, take p before xs = some (x, others) → p x = true
  | [], _, h => by cases h
  | y :: xs, before, h => by
    unfold take at h
    split at h
    · next hy => cases h; exact hy
    · exact take_right h

/-- What the parser gives for a text, from what is kept or anew, and what is kept then. -/
def parse (kept : Trees M parser) (goal args : Nat) (strict : Bool) (text : M.Str) : Except ParseFailure ParseNode × Trees M parser :=
  match take (isFor goal args strict text) [] kept with
  | some (x, others) => (.ok x.root, x :: others)
  | none => anew (besides text kept) goal args strict text

/-- spec 011 FR19, spec 015 FR1: a text that is kept has the tree that the parser gives for it. -/
theorem parse_eq (kept : Trees M parser) (goal args : Nat) (strict : Bool) (text : M.Str) :
    (kept.parse goal args strict text).1 = parser.parse goal args strict (M.strUnits text) := by
  unfold parse
  split
  · next h => exact (isFor_right (take_right h)).symm
  · exact anew_eq ..

end Trees

/-- `parseText` with texts that are kept. -/
def parseTextKeeping (E : Env M) (kept : Trees M E.prog.parser) (text : M.Str) (goal : Name) (σ : M.Store) : Res M (Value M) × Trees M E.prog.parser :=
  match kept.parse (Prim.goalOf goal).1 (Prim.goalOf goal).2 (isStrictText E.prog E.callers goal) text with
  | (r, kept) => (match r with
    | .ok root => match M.alloc σ n%"Source Text" [(n%"Text", .text text)] with
      | (tree, σ) => .ok (.node tree root) (M.setField σ tree n%"Root" (.node tree root))
    | .error (.syntaxError _) => .ok (.enum n%"syntax-error") σ
    | .error (.unsupported what) => .fail (.unsupported what) σ
    | .error .limit => .fail (.limit n%"parser") σ, kept)

theorem parseTextKeeping_eq (E : Env M) (kept : Trees M E.prog.parser) (text : M.Str) (goal : Name) (σ : M.Store) :
    (parseTextKeeping E kept text goal σ).1 = parseText E text goal σ := by
  unfold parseTextKeeping parseText
  rw [← Trees.parse_eq kept]
  rfl

/-- `parseValues` with texts that are kept. -/
def parseValuesKeeping (E : Env M) (kept : Trees M E.prog.parser) : Res M (List (Value M)) → Res M (Value M) × Trees M E.prog.parser
  | .ok [.text s, .enum goal] σ => parseTextKeeping E kept s goal σ
  | .ok [.str s, .enum goal] σ => parseTextKeeping E kept s goal σ
  | .ok [v, .enum goal] σ => match Prim.codePointsVal σ v with
    | some cps => match isUnitPattern goal || Prim.codePointsOf (Prim.encode cps) == cps with
      | true => parseTextKeeping E kept (M.strOfUnits (Prim.encode cps)) goal σ
      | false => (.fail (.unsupported n%"surrogate code points") σ, kept)
    | none => (.fail (.stuck n%"source text") σ, kept)
  | .ok _ σ => (.fail (.stuck n%"source text") σ, kept)
  | .fail why σ => (.fail why σ, kept)

theorem parseValuesKeeping_eq (E : Env M) (kept : Trees M E.prog.parser) (r : Res M (List (Value M))) :
    (parseValuesKeeping E kept r).1 = parseValues E r := by
  fun_cases parseValuesKeeping E kept r <;> simp_all only [parseValues, parseTextKeeping_eq]

variable {H : HostOps M}

/-- The step of an instruction that parses a text, with the texts that are kept. -/
def parseLine (P : Program) (H : HostOps M) (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref)
    (σ : M.Store) (h : H.State) (k : Nat) (p : Notation.StepPath) (d : Nat) (text goal : Exp) (kept : Trees M P.parser) : StepResult M H × Trees M P.parser :=
  match parseValuesKeeping ⟨P, fs, cx, ag⟩ kept
      (andThen (fun σ => andThen (.ok []) (eval ⟨P, fs, cx, ag⟩ L goal σ)) (eval ⟨P, fs, cx, ag⟩ L text σ)) with
  | (r, kept) => (seenByProgram P (k + 1) (putIn alg pc L dst fs cx ag h (k + 1) p d r), kept)

theorem parseLine_eq (P : Program) (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref)
    (σ : M.Store) (h : H.State) (k : Nat) (p : Notation.StepPath) (d : Nat) (text goal : Exp) (kept : Trees M P.parser) :
    (parseLine P H alg pc L dst fs cx ag σ h k p d text goal kept).1 =
      runLine P H alg pc L dst fs cx ag σ h k (some ⟨p, .eval d (.parse text goal)⟩) := by
  show seenByProgram P (k + 1) (putIn alg pc L dst fs cx ag h (k + 1) p d (parseValuesKeeping ⟨P, fs, cx, ag⟩ kept _).1) = _
  rw [parseValuesKeeping_eq]
  rfl

end Ecma.Machine
