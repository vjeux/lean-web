import Wasm.Features
import Wasm.Text.Tokens

/-!
# Function types that a text uses without naming them

"A type use may also be replaced entirely by inline parameter and result declarations. In that case, a type index is automatically inserted: … where `x` is the smallest existing type index whose recursive type definition parses into a singular,
final function type with the same parameters and results. If no such index exists, then a new recursive type of the same form is inserted at the end of the module. Abbreviations are expanded in the order they appear, such that
previously inserted type definitions are reused by consecutive expansions." (`text/types.rst`)

The grammar has the first half (`Spec.Ttypeuse_.abbrev_param`); its source says of the other that it "does not yet formalise how new type definitions are appended to the module". Here it is a relation between the tokens of a text and those that
the grammar reads (spec 016 FR2).

"These expansions are assumed to be applied, recursively and in order of appearance, before applying the core grammar rules to construct the abstract syntax" (`text/conventions.rst`). So a type use counts where it stands once the folded instructions
around it are written out: behind the operands of a folded `call_indirect` and behind the condition of a folded `if`.
-/

namespace Wasm.Text

/-! ## Where a type use begins -/

/-- A place where a type use without an index begins: whether it is the type of a block, and the tokens from there on, up to the end of the brackets that it stands in. -/
abbrev Place := Bool × List String

/-- Whether a token is a name of something that is imported or exported. -/
def IsName (t : String) : Prop := ∃ nm, Spec.Tname t.toList nm

/-- Whether a token is an index: an identifier or a natural number. -/
def IsIndex (t : String) : Prop := (∃ nm, Spec.Tid t.toList nm) ∨ ∃ (N : Nat) (n : uN N), Spec.TuN N t.toList n

/-- Here `x` is all of what may stand in front of `ts` and need not: a token of this kind, or nothing where none follows. -/
def Optional (G : String → Prop) (x ts : List String) : Prop := (∃ t, x = [t] ∧ G t) ∨ x = [] ∧ ∀ t more, ts = t :: more → ¬G t

/-- An identifier, or nothing. -/
def IdOrNone (x ts : List String) : Prop := Optional (fun t => ∃ nm, Spec.Tid t.toList nm) x ts

/-- The plain instructions with a type use. -/
def callWords : List String := ["call_indirect", "return_call_indirect"]

/-- What begins with a block type. -/
def blockWords : List String := ["block", "loop", "if", "try_table", "try"]

/-- What can stand behind the keyword of an instruction in front of its type: an index of a table, or a label. -/
def BeforeType (w : String) (x ts : List String) : Prop := w ∈ callWords ∧ Optional IsIndex x ts ∨ w ∈ blockWords ∧ IdOrNone x ts

/-- The type use without an index of an instruction, if it has one: `ts` stands behind its keyword `w`. -/
inductive Asks : (w : String) → (ts : List String) → List Place → Prop where
  | other {w : String} {ts : List String} : w ∉ callWords → w ∉ blockWords → Asks w ts []
  | index {w : String} {x ts : List String} : BeforeType w x ts → ["(", "type"] <+: ts → Asks w (x ++ ts) []
  | use {w : String} {x ts : List String} : BeforeType w x ts → ¬["(", "type"] <+: ts → Asks w (x ++ ts) [(decide (w ∈ blockWords), ts)]

/-- Nothing in these tokens that stands outside of their brackets is `(then …)`. -/
def NoThen (ts : List String) : Prop := ∀ a b, ts = a ++ "(" :: "then" :: b → ¬Balanced a

/-- The type uses without an index among instructions, and among what these stand in, in the order in which they are expanded. -/
inductive Uses : List String → List Place → Prop where
  | nil : Uses [] []
  | word {w : String} {ts : List String} {us vs : List Place} : w ≠ "(" ∧ w ≠ ")" → Asks w ts us → Uses ts vs → Uses (w :: ts) (us ++ vs)
  | group {ts rest : List String} {us vs : List Place} : (∀ w more, ts = w :: more → w ∉ callWords ∧ w ≠ "if") → Uses ts us → Uses rest vs → Uses ("(" :: (ts ++ ")" :: rest)) (us ++ vs)
  /-- `"(" Tplaininstr_(I) Tinstrs_(I) ")"` is `Tinstrs_(I) Tplaininstr_(I)`. -/
  | folded {w : String} {ts rest : List String} {us vs ws : List Place} : w ∈ callWords → Asks w ts us → Uses ts vs → Uses rest ws → Uses ("(" :: w :: (ts ++ ")" :: rest)) (vs ++ (us ++ ws))
  /-- `"(" "if" Tlabel_(I) Tblocktype_(I) Tfoldedinstr_(I)* "(" "then" Tinstrs_(I') ")" …` is `Tfoldedinstr_(I)* "if" Tlabel_(I) Tblocktype_(I) Tinstrs_(I') …` -/
  | if_ {before after rest : List String} {us vs ws xs : List Place} : NoThen before → after = [] ∨ ["(", "then"] <+: after → Asks "if" (before ++ after) us → Uses before vs → Uses after ws → Uses rest xs →
      Uses ("(" :: "if" :: (before ++ (after ++ ")" :: rest))) (vs ++ (us ++ (ws ++ xs)))

/-! ## In declarations -/

/-- The type use of a function or a tag behind its keyword and what is in front of it. -/
def HasUse (ts : List String) (us : List Place) : Prop := ["(", "type"] <+: ts ∧ us = [] ∨ ¬["(", "type"] <+: ts ∧ us = [(false, ts)]

/-- That of an external type. -/
inductive ExternUses : List String → List Place → Prop where
  | function {w : String} {x ts : List String} {us : List Place} : w ∈ ["func", "tag"] → IdOrNone x ts → Balanced ts → HasUse ts us → ExternUses ("(" :: w :: (x ++ (ts ++ [")"]))) us
  | other {w : String} {ts : List String} : w ∈ ["global", "memory", "table"] → Balanced ts → ExternUses ("(" :: w :: (ts ++ [")"])) []

/-- Those of the items of an import, one behind the other. -/
inductive ItemUses : List String → List Place → Prop where
  | nil : ItemUses [] []
  | cons {nm : String} {xt rest : List String} {us vs : List Place} : IsName nm → ExternUses xt us → ItemUses rest vs → ItemUses ("(" :: "item" :: nm :: (xt ++ ")" :: rest)) (us ++ vs)

/-- Items without a type of their own. -/
inductive Names : List String → Prop where
  | nil : Names []
  | cons {nm : String} {rest : List String} : IsName nm → Names rest → Names ("(" :: "item" :: nm :: ")" :: rest)

/-- What stands behind the inline exports and the inline import, if there are some. -/
inductive BehindDots : List String → List String → Prop where
  | none {ts : List String} : ¬["(", "export"] <+: ts → ¬["(", "import"] <+: ts → BehindDots ts ts
  | export_ {nm : String} {ts us : List String} : IsName nm → BehindDots ts us → BehindDots ("(" :: "export" :: nm :: ")" :: ts) us
  | import_ {nm_1 nm_2 : String} {ts : List String} : IsName nm_1 → IsName nm_2 → BehindDots ("(" :: "import" :: nm_1 :: nm_2 :: ")" :: ts) ts

/-- The type uses without an index of one declaration. -/
inductive DeclUses : List String → List Place → Prop where
  /-- In a definition `(func …)` is a function type, and in an export an index. -/
  | none {w : String} {ts : List String} : w ∈ ["type", "rec", "export", "start"] → Balanced ts → DeclUses ("(" :: w :: (ts ++ [")"])) []
  | import_ {nm_1 nm_2 : String} {xt : List String} {us : List Place} : IsName nm_1 → IsName nm_2 → ExternUses xt us → DeclUses ("(" :: "import" :: nm_1 :: nm_2 :: (xt ++ [")"])) us
  | items {nm_1 : String} {its : List String} {us : List Place} : IsName nm_1 → ItemUses its us → DeclUses ("(" :: "import" :: nm_1 :: (its ++ [")"])) us
  /-- One type for several items is used by each of them in the same way. Without an item it "still implicitly defines a func type" (the proposal's `imports-compact.wast`). -/
  | shared {nm_1 : String} {its xt : List String} {us : List Place} : IsName nm_1 → Names its → ExternUses xt us → DeclUses ("(" :: "import" :: nm_1 :: (its ++ (xt ++ [")"]))) us
  | function {w : String} {x ts behind : List String} {us vs : List Place} : w ∈ ["func", "tag"] → IdOrNone x ts → BehindDots ts behind → HasUse behind us → Uses behind vs → DeclUses ("(" :: w :: (x ++ (ts ++ [")"]))) (us ++ vs)
  | other {w : String} {ts : List String} {us : List Place} : w ∈ ["global", "memory", "table", "data", "elem"] → Uses ts us → DeclUses ("(" :: w :: (ts ++ [")"])) us

/-- Those of declarations one behind the other. -/
inductive AllUses : List String → List Place → Prop where
  | nil : AllUses [] []
  | cons {ts rest : List String} {us vs : List Place} : DeclUses ts us → AllUses rest vs → AllUses (ts ++ rest) (us ++ vs)

/-! ## What is inserted -/

/-- The definition of a singular, final function type. -/
def functionDef (t_1s t_2s : List ValType) : DefType := .DEF (.REC [.SUB (some .FINAL) [] (.FUNC t_1s t_2s)]) 0

/-- All the parameters and results in front of `rest`: what a type use without an index is, and its type. -/
structure Signature (I : IdCtxt) (use rest : List String) (t_1s t_2s : List ValType) : Prop where
  read : ∃ ps rs params, use = ps ++ rs ∧ Spec.Tparam_.many I ps params ∧ Spec.Tresult_.many I rs t_2s ∧ t_1s = params.map (·.1)
  params : ¬["(", "param"] <+: rest
  results : ¬["(", "result"] <+: rest

/-- Which types are inserted for these uses, where `there` are the types so far. -/
inductive Inserted (I : IdCtxt) : (there : List (Option DefType)) → (places : List Place) → (added : List (List String)) → Prop where
  | nil {there : List (Option DefType)} : Inserted I there [] []
  /-- "The special case of a type use that is syntactically empty or consists of only a single result is not regarded as an abbreviation for an inline function type, but is parsed directly into an optional value type", where it is of a block
  (`text/instructions.rst`). -/
  | block {there : List (Option DefType)} {use rest : List String} {places : List Place} {added : List (List String)} {t_2s : List ValType} : Signature I use rest [] t_2s → t_2s.length ≤ 1 → Inserted I there places added →
      Inserted I there ((true, use ++ rest) :: places) added
  /-- "Previously inserted type definitions are reused by consecutive expansions." -/
  | known {there : List (Option DefType)} {isBlock : Bool} {use rest : List String} {places : List Place} {added : List (List String)} {t_1s t_2s : List ValType} : Signature I use rest t_1s t_2s → ¬(isBlock = true ∧ t_1s = [] ∧ t_2s.length ≤ 1) →
      some (functionDef t_1s t_2s) ∈ there → Inserted I there places added → Inserted I there ((isBlock, use ++ rest) :: places) added
  /-- "If no such index exists, then a new recursive type of the same form is inserted at the end of the module." -/
  | new {there : List (Option DefType)} {isBlock : Bool} {use rest : List String} {places : List Place} {added : List (List String)} {t_1s t_2s : List ValType} : Signature I use rest t_1s t_2s → ¬(isBlock = true ∧ t_1s = [] ∧ t_2s.length ≤ 1) →
      some (functionDef t_1s t_2s) ∉ there → Inserted I (there ++ [some (functionDef t_1s t_2s)]) places added → Inserted I there ((isBlock, use ++ rest) :: places) (use :: added)
  /-- What is no parameters and results is no abbreviation, so nothing is inserted for it, and no grammar derives it. -/
  | other {there : List (Option DefType)} {isBlock : Bool} {ts : List String} {places : List Place} {added : List (List String)} : (∀ use rest t_1s t_2s, ts = use ++ rest → ¬Signature I use rest t_1s t_2s) → Inserted I there places added →
      Inserted I there ((isBlock, ts) :: places) added

/-- The declaration of an inserted type. -/
def typeOf (use : List String) : List String := "(" :: "type" :: "(" :: "func" :: (use ++ [")", ")"])

/-- The declarations of a module with those that are inserted. `I` is the context of all of them, whose last types are the inserted ones. -/
def Completed (I : IdCtxt) (decls decls' : List String) : Prop :=
  ∃ places added, AllUses decls places ∧ Inserted I (I.TYPEDEFS.take (I.TYPEDEFS.length - added.length)) places added ∧ decls' = decls ++ (added.map typeOf).flatten

/-! ## Texts -/

/-- What stands in front of the declarations of a module: `(module`, and its name if it has one. -/
def Opening (head decls : List String) : Prop := ∃ x, head = "(" :: "module" :: x ∧ IdOrNone x decls

/-- Whether tokens describe a module: with the types that are inserted, the grammar derives it. "In a source file, the toplevel `(module …)` surrounding the module body may be omitted." -/
def IsModule (ts : List String) (m : Module) : Prop :=
  ∃ head decls decls' I vs, (ts = head ++ (decls ++ [")"]) ∧ Opening head decls ∨ head = [] ∧ ts = decls) ∧
    Spec.Tdecldots_ I (Spec.concat_idctxt []) decls' vs ∧ I = Spec.concat_idctxt (vs.map (·.2)) ∧ Spec.Idctxt_ok I ∧ Completed I decls decls' ∧ Spec.Tmodule ("(" :: "module" :: (decls' ++ [")"])) m

/-- Whether an import among the declarations of a module brings several things at once: the second name is missing behind the first one. What stands in front of it in the module is whole. -/
def Compact (ts : List String) : Prop :=
  ∃ head decls before nm rest, (ts = head ++ (decls ++ [")"]) ∧ Opening head decls ∨ head = [] ∧ ts = decls) ∧ decls ++ [")"] = before ++ "(" :: "import" :: nm :: rest ∧ Balanced before ∧ rest.head? ∈ [some "(", some ")"]

/-- "A text string is a well-formed description of a module if and only if it is generated by the grammar", which is about tokens. "The set of keywords is defined implicitly: only those tokens are defined to be keywords that occur as a terminal
symbol in literal form", and "any token that does not fall into any of the other categories is considered *reserved*, and cannot occur in source text": what stands in no production is in no module. The grammar has the words of four proposals, too,
and which of them are on is for `f` to say: without one, a text that has anything of them is none (spec 016 FR4). Beside legacy instructions for exceptions there is nothing of another. -/
def IsText (source : List Char) (m : Module) (f : Features := {}) : Prop :=
  ∃ ts, Tokens false [] source ts ∧ IsModule ts m ∧ f.Allow m ∧ (Compact ts → f.compactImports = true) ∧
    (m.uses .legacyExceptions = true → ¬Compact ts ∧ m.uses .threads = false ∧ m.uses .wideArithmetic = false)

end Wasm.Text
