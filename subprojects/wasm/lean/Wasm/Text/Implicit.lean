import Wasm.Features
import Wasm.Text.Tokens

/-!
# Function types that a text uses without naming them

"A type use may also be replaced entirely by inline parameter and result declarations. In that case, a type index is automatically inserted: … where `x` is the smallest existing type index whose recursive type definition parses into a singular,
final function type with the same parameters and results. If no such index exists, then a new recursive type of the same form is inserted at the end of the module. Abbreviations are expanded in the order they appear, such that
previously inserted type definitions are reused by consecutive expansions." (`text/types.rst`)

The grammar has the first half (`Spec.Ttypeuse_.abbrev_param`); its source says of the other that it "does not yet formalise how new type definitions are appended to the module". Here it is a relation between the tokens of a text and those that
the grammar reads (spec 016 FR2).
-/

namespace Wasm.Text

/-- The brackets that are open behind these tokens, the innermost first, each with the token behind it. -/
def openHeads : (open_ : List String) → List String → List String
  | open_, [] => open_
  | open_, "(" :: t :: ts => openHeads (t :: open_) ts
  | open_, ")" :: ts => openHeads open_.tail ts
  | open_, _ :: ts => openHeads open_ ts
termination_by _ ts => ts.length

/-- `(param …)` or `(result …)`: a word in brackets, with what is in them. -/
def Group (word : String) (g : List String) : Prop := ∃ ts, g = ["(", word] ++ ts ++ [")"] ∧ Balanced ts

/-- An identifier, or nothing. -/
def IdOrNone (ts : List String) : Prop := ts = [] ∨ ∃ id nm, ts = [id] ∧ Lexeme Spec.Tid [id] nm

/-- What can stand in front of the type use of a function or a tag: inline exports, and then an inline import. -/
def Inline (ts : List String) : Prop := ∃ (es : List (List String)) (i : List String), ts = es.flatten ++ i ∧ (∀ e ∈ es, Spec.Texportdots e) ∧ (i = [] ∨ Spec.Timportdots i)

/-- What a type use belongs to. -/
inductive User where
  | declaration
  | call
  | block
deriving DecidableEq

/-- Whether a type use is to follow these tokens, and what it belongs to. A function or a tag is declared in a module or in an import; in a type, `(func …)` is a function type, and in an export an index. -/
def AsksForType (before : List String) : User → Prop
  | .declaration => ∃ pre word id dots, before = pre ++ ["(", word] ++ id ++ dots ∧ (word = "func" ∨ word = "tag") ∧ IdOrNone id ∧ Inline dots ∧ (openHeads [] pre).head? ∈ [none, some "module", some "import", some "item"]
  | .call => ∃ pre word index, before = pre ++ [word] ++ index ∧ (word = "call_indirect" ∨ word = "return_call_indirect") ∧ (IdOrNone index ∨ ∃ t x, index = [t] ∧ Lexeme Spec.Tu32 [t] x)
  | .block => ∃ pre word id, before = pre ++ [word] ++ id ∧ word ∈ ["block", "loop", "if", "try_table", "try"] ∧ IdOrNone id

/-- A type use without an index stands between these tokens: all the parameters and results that are there. "The special case of a type use that is syntactically empty or consists of only a single result is not regarded as an abbreviation for an
inline function type, but is parsed directly into an optional value type", where it is of a block. -/
def ImplicitUse (I : IdCtxt) (before use after : List String) : Prop :=
  ∃ (user : User) (ps rs : List (List String)), AsksForType before user ∧ use = ps.flatten ++ rs.flatten ∧ (∀ p ∈ ps, Group "param" p) ∧ (∀ r ∈ rs, Group "result" r) ∧
    ¬(["(", "type"] <+: use ++ after) ∧ ¬(["(", "param"] <+: after) ∧ ¬(["(", "result"] <+: after) ∧ (user = .block → ps ≠ [] ∨ ∃ ts, Spec.Tresult_.many I rs.flatten ts ∧ 2 ≤ ts.length)

/-- All of them, in the order in which they appear: their places and how long they are. -/
def Uses (I : IdCtxt) (ts : List String) (places : List (Nat × Nat)) : Prop :=
  places.Pairwise (fun p q => p.1 < q.1) ∧ ∀ i n, (i, n) ∈ places ↔ i + n ≤ ts.length ∧ ImplicitUse I (ts.take i) ((ts.drop i).take n) (ts.drop (i + n))

/-- The definition of a singular, final function type. -/
def functionDef (t_1s t_2s : List ValType) : DefType := .DEF (.REC [.SUB (some .FINAL) [] (.FUNC t_1s t_2s)]) 0

/-- Which types are inserted for these uses, where `there` are the types so far. -/
inductive Inserted (I : IdCtxt) : (there : List (Option DefType)) → (uses added : List (List String)) → Prop where
  | nil {there : List (Option DefType)} : Inserted I there [] []
  /-- "Previously inserted type definitions are reused by consecutive expansions." -/
  | known {there : List (Option DefType)} {ps rs : List String} {uses added : List (List String)} {params : List (ValType × Option Name)} {t_2s : List ValType} : Spec.Tparam_.many I ps params → Spec.Tresult_.many I rs t_2s →
      some (functionDef (params.map (·.1)) t_2s) ∈ there → Inserted I there uses added → Inserted I there ((ps ++ rs) :: uses) added
  /-- "If no such index exists, then a new recursive type of the same form is inserted at the end of the module." -/
  | new {there : List (Option DefType)} {ps rs : List String} {uses added : List (List String)} {params : List (ValType × Option Name)} {t_2s : List ValType} : Spec.Tparam_.many I ps params → Spec.Tresult_.many I rs t_2s →
      some (functionDef (params.map (·.1)) t_2s) ∉ there → Inserted I (there ++ [some (functionDef (params.map (·.1)) t_2s)]) uses added → Inserted I there ((ps ++ rs) :: uses) ((ps ++ rs) :: added)

/-- The declaration of an inserted type. -/
def typeOf (use : List String) : List String := ["(", "type", "(", "func"] ++ use ++ [")", ")"]

/-- The declarations of a module with those that are inserted. `I` is the context of all of them, whose last types are the inserted ones. -/
def Completed (I : IdCtxt) (decls decls' : List String) : Prop :=
  ∃ places added, Uses I decls places ∧ Inserted I (I.TYPEDEFS.take (I.TYPEDEFS.length - added.length)) (places.map fun p => (decls.drop p.1).take p.2) added ∧ decls' = decls ++ added.flatMap typeOf

/-- Whether tokens describe a module: with the types that are inserted, the grammar derives it. "In a source file, the toplevel `(module …)` surrounding the module body may be omitted." -/
def IsModule (ts : List String) (m : Module) : Prop :=
  ∃ head decls decls' I vs, (ts = head ++ decls ++ [")"] ∧ (∃ id, head = ["(", "module"] ++ id ∧ IdOrNone id) ∨ head = [] ∧ ts = decls) ∧
    Spec.Tdecldots_ I (Spec.concat_idctxt []) decls' vs ∧ I = Spec.concat_idctxt (vs.map (·.2)) ∧ Completed I decls decls' ∧ Spec.Tmodule (["(", "module"] ++ decls' ++ [")"]) m

/-- Whether an import brings several things at once: the second name is missing behind the first one. -/
def Compact (ts : List String) : Prop := ∃ pre nm rest, ts = pre ++ ["(", "import", nm] ++ rest ∧ rest.head? ∈ [some "(", some ")"]

/-- "A text string is a well-formed description of a module if and only if it is generated by the grammar", which is about tokens. "The set of keywords is defined implicitly: only those tokens are defined to be keywords that occur as a terminal
symbol in literal form", and "any token that does not fall into any of the other categories is considered *reserved*, and cannot occur in source text": what stands in no production is in no module. The grammar has the words of four proposals, too,
and which of them are on is for `f` to say: without one, a text that has anything of them is none (spec 016 FR4). Beside legacy instructions for exceptions there is nothing of another. -/
def IsText (source : List Char) (m : Module) (f : Features := {}) : Prop :=
  ∃ ts, Tokens false [] source ts ∧ IsModule ts m ∧ f.Allow m ∧ (Compact ts → f.compactImports = true) ∧
    (m.uses .legacyExceptions = true → ¬Compact ts ∧ m.uses .threads = false ∧ m.uses .wideArithmetic = false)

end Wasm.Text
