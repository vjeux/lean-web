import EcmaEngine.Straight
import Ecma.Machine.Prim.Objects

/-!
# How a program reads the keys that are numbers (§7.1.21)

String objects and TypedArrays ask CanonicalNumericIndexString for each key that is a String, and answer for the Numbers among them themselves. So what such an object has depends on what that operation gives,
and it has to give the same for the same text every time. Its steps read the parse tree of the text, calculate, and write the Number as a text again. `Steady` names algorithms that do nothing else, and `Ran`
says what steps have come to in some environment. `canonOf` is the value that a text has for a program.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect

variable {M : Model} {P : Machine.Program}

/-! ## What steps came to -/

/-- What an instruction did that stays in its activation, in some environment of the program. -/
def Did (P : Machine.Program) (i : Instr) (pc : Nat) (L : Locals M) (σ : M.Store) (pc' : Nat) (L' : Locals M) (σ' : M.Store) : Prop :=
  ∃ E : Env M, E.prog = P ∧ match i with
    | .eval d e => ∃ v, eval E L e σ = .ok v σ' ∧ pc' = pc + 1 ∧ L' = setLocal L d v
    | .branch t skip => L' = L ∧ (test E L t σ = .ok true σ' ∧ pc' = pc + 1 ∨ test E L t σ = .ok false σ' ∧ pc' = pc + 1 + skip)
    | .assert t => test E L t σ = .ok true σ' ∧ pc' = pc + 1 ∧ L' = L
    | .jump skip => pc' = pc + 1 + skip ∧ L' = L ∧ σ' = σ
    | _ => False

/-- The steps of an algorithm, from an instruction on, have returned this value and left this store. -/
inductive Ran (P : Machine.Program) : M.Store → AlgId → Nat → Locals M → Value M → M.Store → Prop where
  | own {σ a pc L v τ p i pc' L' σ'} (hf : Machine.fetch P a pc = some ⟨p, i⟩) (h : Did P i pc L σ pc' L' σ') (next : Ran P σ' a pc' L' v τ) : Ran P σ a pc L v τ
  | ret {σ a pc L v τ p e} {E : Env M} (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) (hE : E.prog = P) (h : eval E L e σ = .ok v τ) : Ran P σ a pc L v τ
  | call {σ a pc L v τ p d f args vs σ₁ g ws q us σ₂ w σ₃} {E : Env M} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (hE : E.prog = P) (he : evalArgs E L args σ = .ok vs σ₁)
      (hr : resolve E σ₁ f vs = .ok ⟨g, ws, false⟩) (hd : P.def? g = some (.proc q)) (hb : bindArgs false q.params ws σ₁ = .ok us σ₂) (inner : Ran P σ₂ q.id 0 (initialLocals us q.size) w σ₃)
      (next : Ran P σ₃ a (pc + 1) (setLocal L d w) v τ) : Ran P σ a pc L v τ

/-! ## Algorithms that only read and calculate -/

/-- Whether a literal is a value without an address, and no BigInt. -/
def isFlatLit : Notation.Lit → Bool
  | .bigint _ | .intrinsic _ | .symbol _ => false
  | _ => true

/-- The primitives that calculate with Numbers and mathematical values, count code points, and make a text of digits. -/
def isMildPrim : Notation.Prim → Bool
  | .neg | .toNumber | .codePointCount | .mul | .add | .pow | .sub | .codePointCountExcluding | .roundDownDigits | .roundUpDigits | .implementationChoice | .stringConcat | .shortestDigits | .digits
  | .replicate | .take | .drop | .abs => true
  | _ => false

mutual
/-- Whether an expression only calculates, with what the locals have. -/
def isMild : Exp → Bool
  | .var _ => true
  | .lit l => isFlatLit l
  | .index a b => isMild a && isMild b
  | .prim p es => isMildPrim p && allMild es
  | _ => false
def allMild : List Exp → Bool
  | [] => true
  | e :: es => isMild e && allMild es
end

mutual
/-- The same of a condition. -/
def isMildTest : Test → Bool
  | .is a b | .compare _ a b => isMild a && isMild b
  | .isOneOf a bs => isMild a && allMild bs
  | .isPresent a => isMild a
  | .pred p es => (match p with | .hasAtMostDigits => true | _ => false) && allMild es
  | .not c => isMildTest c
  | .and cs | .or cs => allMildTests cs
  | _ => false
def allMildTests : List Test → Bool
  | [] => true
  | c :: cs => isMildTest c && allMildTests cs
end

/-- Whether an expression is a literal without an address. -/
def isLit : Exp → Bool
  | .lit l => isFlatLit l
  | _ => false

/-- `replicate` only repeats a literal. -/
def repeatsLit : Notation.Prim → List Exp → Bool
  | .replicate, e :: _ => isLit e
  | .replicate, [] => false
  | _, _ => true

mutual
/-- Whether each `replicate` in an expression repeats a literal. -/
def repeatsLits : Exp → Bool
  | .prim p es => repeatsLit p es && allRepeatLits es
  | .index a b => repeatsLits a && repeatsLits b
  | _ => true
def allRepeatLits : List Exp → Bool
  | [] => true
  | e :: es => repeatsLits e && allRepeatLits es
end

mutual
/-- Whether a condition compares with literals alone, where it asks whether two values are the same. -/
def againstLits : Test → Bool
  | .is a b => isLit b && repeatsLits a
  | .isOneOf a bs => bs.all isLit && repeatsLits a
  | .compare _ a b => repeatsLits a && repeatsLits b
  | .isPresent a => repeatsLits a
  | .pred _ es => allRepeatLits es
  | .not c => againstLits c
  | .and cs | .or cs => allAgainstLits cs
  | _ => false
def allAgainstLits : List Test → Bool
  | [] => true
  | c :: cs => againstLits c && allAgainstLits cs
end

/-- What an instruction calls is one of these algorithms. -/
def CallsOnly (P : Machine.Program) (S : AlgId → Prop) : Instr → Prop
  | .call _ (.alg g) _ => S g
  | .call _ (.sdo op) _ => Nat.beq op n%"Evaluation" = false ∧ ∀ table n r n', P.sdos.find? op = some table → findRule table n = some (r, n') → S r.proc
  | _ => True

/-- What the steps of such an algorithm are: they calculate, compare with literals, and call. -/
def isComparable : Instr → Bool
  | .eval _ e | .ret e => isMild e && repeatsLits e
  | .branch t _ | .assert t => isMildTest t && againstLits t
  | .jump _ => true
  | .call _ (.alg _) es => allMild es && allRepeatLits es
  | .call _ (.sdo op) es => allMild es && allRepeatLits es && !Nat.beq op n%"Evaluation"
  | _ => false

/-- A set of algorithms whose steps are such, and which call only each other. No parameter of theirs takes the rest of the arguments. -/
structure Closed (P : Machine.Program) (S : AlgId → Prop) : Prop where
  there : ∀ a, S a → ∃ q, P.def? a = some (.proc q)
  ids : ∀ a q, S a → P.def? a = some (.proc q) → q.id = a ∧ q.params.all (· != .rest) = true
  steps : ∀ a pc p i, S a → Machine.fetch P a pc = some ⟨p, i⟩ → isComparable i = true ∧ CallsOnly P S i

/-- An algorithm of such a set, at which no error at a limit is thrown. -/
def Steady (P : Machine.Program) (g : AlgId) : Prop := ∃ S : AlgId → Prop, Closed P S ∧ S g ∧ ∀ a q, S a → P.def? a = some (.proc q) → q.onLimit ≠ .throws

/-! ## The value of a text -/

/-- The source text that ParseText makes of a String. -/
def sourceOf (t : M.Str) : M.Str := M.strOfUnits (Prim.encode (Prim.codePointsOf (M.strUnits t)))

/-- What the parser of a program makes of a String as a |StringNumericLiteral|. -/
def parsedNumber (P : Machine.Program) (t : M.Str) : Except ParseFailure ParseNode := P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits (sourceOf t))

/-- StringNumericValue has returned this value for the whole of a parse tree of this text, in some store. -/
def ReadAs (P : Machine.Program) (s : M.Str) (root : ParseNode) (v : Value M) : Prop :=
  ∃ (σ : M.Store) (t : Ref) (table : SdoTable) (r : Rule) (n : ParseNode) (q : Proc) (us : List (Value M)) (σ₁ τ : M.Store), There σ t ∧ M.field σ t n%"Text" = .text s ∧
    P.sdos.find? n%"StringNumericValue" = some table ∧ findRule table root = some (r, n) ∧ P.def? r.proc = some (.proc q) ∧ bindArgs false q.params (.node t n :: kidArgs t n.kids r.kids ++ []) σ = .ok us σ₁ ∧
    Ran P σ₁ q.id 0 (initialLocals us q.size) v τ

/-- StringToNumber (§7.1.4.1.1) gives this value for a String. -/
def Reads (P : Machine.Program) (t : M.Str) (v : Value M) : Prop := match parsedNumber P t with
  | .ok root => ReadAs P (sourceOf t) root v
  | .error (.syntaxError _) => v = .num M.numNaN
  | .error _ => False

/-- Number::toString (§6.1.6.1.20) gives this value for a Number, with the radix 10. -/
def Writes (P : Machine.Program) (x : Value M) (v : Value M) : Prop := ∃ (σ : M.Store) (q : Proc) (τ : M.Store), P.def? n%"Number::toString" = some (.proc q) ∧ Ran P σ q.id 0 (initialLocals [x, Prim.int 10] q.size) v τ

/-- What the steps of CanonicalNumericIndexString (§7.1.21) give for a String. -/
def Canonical (P : Machine.Program) (t : M.Str) (v : Value M) : Prop :=
  match M.strIs t (M.strLit u%"-0") with
  | true => v = .num M.numNegZero
  | false => ∃ x s, Reads P t x ∧ Writes P x s ∧ v = bif isSame s (.str t) then x else .undefined

open Classical in
/-- The value that a String has as a key that is a Number, or *undefined*. -/
noncomputable def canonOf (P : Machine.Program) (t : M.Str) : Value M := if h : ∃ v, Canonical P t v then h.choose else .undefined

/-- The index that such a value is: an integral Number that isn't *-0* (§10.4.3.5, steps 3 and 4). -/
def indexIn (v : Value M) : Option Nat := match v with
  | .num x => match M.numIs x M.numNegZero, Prim.intOfNum x with
    | false, some (.ofNat i) => some i
    | _, _ => none
  | _ => none

end EcmaEngine.Invariants
