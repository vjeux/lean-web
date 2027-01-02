import Shaders.Glsl.Gen.Es100.Grammar
import Shaders.Glsl.Gen.Es100.States
import Shaders.Glsl.Gen.Es300.Grammar
import Shaders.Glsl.Gen.Es300.States
import Shaders.Glsl.Preprocess

/-!
# Parsing a shader

The grammar of chapter 9 of both texts, read by the states that `cargo xtask gen` makes of it. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

open Shaders.Syntax

/-- The productions of a version by their numbers. -/
def Version.productions : Version → Array (Nonterminal × List (Symbol Token Nonterminal))
  | .es100 => Es100.productions
  | .es300 => Es300.productions

/-- The grammar of a version [GLSL ES 3.00: 9/10 to 348]. A number that is none of its productions says nothing. [GLSL ES 3.00: 4/2 to 4, 6; 4.1.1/1, 2; 4.1.8/18, 20, 22; 5.1/21, 22; 6/20] -/
def Version.grammar (v : Version) : Grammar Token Nonterminal Nat where
  left p := (v.productions[p]?.map (·.1)).getD .translation_unit
  right p := (v.productions[p]?.map (·.2)).getD [.token .FIELD_SELECTION, .token .FIELD_SELECTION]

/-- What the states of a parser do with each token by its number, and behind those with the end of the text, and where they go after each rule. -/
structure Tables where
  actions : Array (Array (Action Nat))
  afters : Array (List (Nonterminal × Nat))

def Tables.of (states : List (State Token Nonterminal Nat)) : Tables :=
  let count := Token.all.length
  let row (s : State Token Nonterminal Nat) : Array (Action Nat) :=
    let reduce := s.reduces.foldl (init := Array.replicate (count + 1) Action.refuse) fun row (p, atEnd, tokens) =>
      let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
      if atEnd then row.setIfInBounds count (.reduce p) else row
    let shift := s.shifts.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to)) reduce
    if s.isEnd then shift.setIfInBounds count .accept else shift
  { actions := (states.map row).toArray, afters := (states.map (·.after)).toArray }

def tables100 : Thunk Tables := Thunk.mk fun _ => .of Es100.states
def tables300 : Thunk Tables := Thunk.mk fun _ => .of Es300.states

def Version.tables : Version → Tables
  | .es100 => tables100.get
  | .es300 => tables300.get

/-! ## Names of types

A name is a `TYPE_NAME` where a structure of that name can be seen and an `IDENTIFIER` anywhere else (§4.1.8, §4.2.3), and a `FIELD_SELECTION` behind a point [GLSL ES 3.00: 9/22]. What can be seen is on the parser's
stack: a statement that has been read whole keeps the names of its scopes to itself. -/

/-- A shader as the grammar says it. -/
abbrev SyntaxTree := Tree Token Nat

variable (v : Version)

mutual
/-- What a tree adds to the scope that it is in: names, each with whether it's that of a structure, the last ones first. `isOpen`: whether the parameters of a function count, as they do while its body
is read [4.2.2/6]. -/
def namesOf (isOpen : Bool) : SyntaxTree → List (String × Bool)
  | .token .. => []
  | .node p parts => match v.grammar.left p, parts with
    | .struct_specifier, .token _ _ _ :: .token .IDENTIFIER name _ :: _ => [(name, true)]
    -- These have scopes of their own [4.2.2/3, 4, 12, 16, 17].
    | .struct_specifier, _ | .selection_statement, _ | .iteration_statement, _ | .switch_statement, _ | .compound_statement_with_scope, _ | .compound_statement_no_new_scope, _ | .statement_with_scope, _
    | .expression, _ | .assignment_expression, _ | .constant_expression, _ | .initializer, _ | .struct_declaration_list, _ | .layout_qualifier, _ => []
    | .parameter_declaration, parts | .parameter_declarator, parts => if isOpen then ownOf isOpen parts else []
    -- The scope of the parameters ends with the function, and with its declaration if it has no body [4.2.2/5].
    | .function_definition, parts | .declaration, parts => ownOf false parts
    | _, parts => ownOf isOpen parts

/-- The names of several trees that stand one behind the other: those that are tokens, and those inside of the others. -/
def ownOf (isOpen : Bool) : List SyntaxTree → List (String × Bool)
  | [] => []
  | .token .IDENTIFIER name _ :: rest => ownOf isOpen rest ++ [(name, false)]
  | tree :: rest => ownOf isOpen rest ++ namesOf isOpen tree
end

/-- The only production that a state can take, whatever comes next, if it can do nothing else. -/
def Tables.only (t : Tables) (state : Nat) : Option Nat := do
  let row ← t.actions[state]?
  let first ← row.findSome? fun | .reduce p => some p | _ => none
  if row.all fun | .reduce p => p = first | .refuse => true | _ => false then some first else none

/-- The stack where everything that has been read whole is one tree, before the next token is known. -/
def reduced (t : Tables) : (fuel : Nat) → Stack Token Nonterminal Nat → Stack Token Nonterminal Nat
  | 0, stack => stack
  | fuel + 1, stack => match t.only (top stack) with
    | none => stack
    | some p => match take (v.grammar.right p).reverse stack [] with
      | none => stack
      | some (parts, below) => match (t.afters[top below]?).bind (·.lookup (v.grammar.left p)) with
        | some to => reduced t fuel ((to, .list (v.grammar.left p), .node p parts) :: below)
        | none => stack

/-- Whether a name is that of a structure behind what has been read: the innermost scope that has it says so [4.2.3/4, 5]. A closed block that is not one tree yet has nothing that can be seen. [4.2.2/24,
25] -/
def isType (stack : Stack Token Nonterminal Nat) (name : String) : Bool := go 0 stack
where
  go : (depth : Nat) → Stack Token Nonterminal Nat → Bool
    | _, [] => false
    | depth, (_, .token .RIGHT_BRACE, _) :: rest => go (depth + 1) rest
    | depth, (_, .token .LEFT_BRACE, _) :: rest => go (depth - 1) rest
    | depth, (_, _, tree) :: rest => if depth > 0 then go depth rest else
      match (namesOf v true tree).lookup name with
      | some is => is
      | none => go depth rest

/-- What is left to read, with the names of all structures of the shader, for no other name has to be looked for. -/
structure Left where
  words : List Word
  structures : List String

def structuresOf : List Word → List String
  | { token := .STRUCT, .. } :: { token := .IDENTIFIER, text, .. } :: rest => text :: structuresOf rest
  | _ :: rest => structuresOf rest
  | [] => []

def actionOf (state : Nat) (token : Option Token) : Action Nat :=
  ((v.tables.actions[state]?).bind (·[(token.map Token.ctorIdx).getD Token.all.length]?)).getD .refuse

def afterOf (state : Nat) (n : Nonterminal) : Option Nat := (v.tables.afters[state]?).bind (·.lookup n)

/-- The place of a token is its number among the words. -/
def driver (words : Array Word) : Driver Token Nonterminal Nat Left Wrong where
  grammar := v.grammar
  start := .translation_unit
  action := actionOf v
  after := afterOf v
  scan stack left := match left.words with
    | [] => .ok (none, left)
    | w :: rest =>
      let token := if w.token ≠ .IDENTIFIER then w.token
        else match stack with
        | (_, .token .DOT, _) :: _ => .FIELD_SELECTION
        -- Where no type can stand, a name is declared, which hides what had it before [4.1.8/14, 16; 4.2.3/4].
        | stack =>
          if left.structures.contains w.text ∧ goesOn (actionOf v) (afterOf v) v.grammar .TYPE_NAME 1000000 [] stack ∧ isType v (reduced v v.tables 1000 stack) w.text then .TYPE_NAME else .IDENTIFIER
      .ok (some (token, w.text, words.size - rest.length - 1), { left with words := rest })
  refused _ _ next := match next with
    | some (_, text, i) => { what := s!"{text} is not expected here", place := ((words[i]?).map (·.place)).getD default }
    | none => { what := "the shader is not finished", place := ((words.back?).map (·.place)).getD default }
  broken := { what := "limit: the parser", place := default }

/-- The words without a precision between `uniform` and the name of a block. The grammar has none there [GLSL ES 3.00: 9/128], and in all browsers it does nothing (`DIFFERENCES.md`). -/
def withoutPrecisionsOfBlocks : List Word → List Word
  | a :: p :: name :: brace :: rest =>
    if a.token = .UNIFORM ∧ p.token ∈ [.LOW_PRECISION, .MEDIUM_PRECISION, .HIGH_PRECISION] ∧ name.token = .IDENTIFIER ∧ brace.token = .LEFT_BRACE then a :: name :: brace :: withoutPrecisionsOfBlocks rest
    else a :: withoutPrecisionsOfBlocks (p :: name :: brace :: rest)
  | words => words

/-- The tree of a shader [GLSL ES 3.00: 3.1/34, 35; 9/1, 9; 10.2/1, 3]. Each token has the number of its word as its place. -/
def parse (words : List Word) : Checked SyntaxTree :=
  (driver v words.toArray).parse (64 * (words.length + 16)) { words, structures := structuresOf words }

/-- spec 067 FR4: what the parser gives is a tree of the grammar of chapter 9 for the whole shader. -/
theorem parse_is_of_the_grammar {words : List Word} {tree : SyntaxTree} (h : parse v words = .ok tree) :
    Derives v.grammar (.list .translation_unit) tree := (driver v words.toArray).parse_derives h

end Shaders.Glsl
