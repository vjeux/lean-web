import Shaders.Glsl.Tree

/-!
# From the tree of the grammar to a shader

Each rule of chapter 9 and what it stands for (GLSL ES 3.00; the rules of 1.00 are among them). Nothing comes back for a tree that is none of the grammar.
-/

namespace Shaders.Glsl

open Shaders.Syntax

/-- What the trees are read with: the version, and how deep a tree can be. -/
structure Reader where
  version : Version
  words : Array Word

namespace Reader

variable (r : Reader)

/-- The first word of a tree. -/
def placeOf : SyntaxTree → Nat
  | .token _ _ n => n
  | .node _ parts => first parts
where
  first : List SyntaxTree → Nat
    | [] => 0
    | .node _ [] :: rest => first rest
    | tree :: _ => placeOf tree

/-- The rule of a tree, without those that only stand for another one. -/
def rule : SyntaxTree → Option Nonterminal
  | .token .. => none
  | .node p _ => some (r.version.grammar.left p)

/-- A list that its rule has as itself, a separator perhaps, and one more: all of its elements. -/
def elements (of : Nonterminal) : (fuel : Nat) → SyntaxTree → List SyntaxTree
  | 0, _ => []
  | fuel + 1, tree => match tree with
    | .node p parts => if r.version.grammar.left p ≠ of then [tree]
      else match parts with
        | first :: rest => if r.rule first = some of then elements of fuel first ++ rest.filter fun | .token .COMMA _ _ => false | _ => true else parts
        | [] => []
    | tree => [tree]

/-- The precision of a token. -/
def precisionOf : Token → Option Precision
  | .LOW_PRECISION => some .lowp
  | .MEDIUM_PRECISION => some .mediump
  | .HIGH_PRECISION => some .highp
  | _ => none

def operatorOf : Token → Option String
  | .STAR => some "*" | .SLASH => some "/" | .PERCENT => some "%" | .PLUS => some "+" | .DASH => some "-" | .LEFT_OP => some "<<" | .RIGHT_OP => some ">>"
  | .LEFT_ANGLE => some "<" | .RIGHT_ANGLE => some ">" | .LE_OP => some "<=" | .GE_OP => some ">=" | .EQ_OP => some "==" | .NE_OP => some "!=" | .AMPERSAND => some "&" | .CARET => some "^"
  | .VERTICAL_BAR => some "|" | .AND_OP => some "&&" | .XOR_OP => some "^^" | .OR_OP => some "||" | _ => none

/-- [5.8/1, 2, 13 to 23] -/
def assignmentOf : Token → Option (Option String)
  | .EQUAL => some none
  | .MUL_ASSIGN => some (some "*") | .DIV_ASSIGN => some (some "/") | .MOD_ASSIGN => some (some "%") | .ADD_ASSIGN => some (some "+") | .SUB_ASSIGN => some (some "-")
  | .LEFT_ASSIGN => some (some "<<") | .RIGHT_ASSIGN => some (some ">>") | .AND_ASSIGN => some (some "&") | .XOR_ASSIGN => some (some "^") | .OR_ASSIGN => some (some "|")
  | _ => none

mutual
/-- An expression [GLSL ES 3.00: 9/10 to 123]. [4.1.2/4; 5.9/11 to 13] -/
def expr : (fuel : Nat) → SyntaxTree → Option Expr
  | 0, _ => none
  | fuel + 1, tree =>
    let at_ := placeOf tree
    match tree with
    | .token t text n => match t with
      | .IDENTIFIER => some (.name text n)
      | .INTCONSTANT | .UINTCONSTANT => (integerConstant text).map fun (k, isUnsigned) => .int k isUnsigned n
      | .FLOATCONSTANT => (floatConstant text).map fun (digits, e) => .float digits e n
      | .BOOLCONSTANT => some (.bool (text = "true") n)
      | _ => none
    | .node _ parts => match parts with
      | [.token .LEFT_PAREN _ _, e, .token .RIGHT_PAREN _ _] => expr fuel e
      | [one] => expr fuel one
      | [of, .token .LEFT_BRACKET _ _, i, .token .RIGHT_BRACKET _ _] => do return .index (← expr fuel of) (← expr fuel i) at_
      | [of, .token .DOT _ _, .token .FIELD_SELECTION name _] => do return .field (← expr fuel of) name at_
      | [of, .token .DOT _ _, call] => do
        let (name, _, arguments) ← callee fuel call
        return .method (← expr fuel of) (← name) arguments at_
      | [.token .INC_OP _ _, e] => do return .unary "++" (← expr fuel e) at_
      | [.token .DEC_OP _ _, e] => do return .unary "--" (← expr fuel e) at_
      | [e, .token .INC_OP _ _] => do return .unary "p++" (← expr fuel e) at_
      | [e, .token .DEC_OP _ _] => do return .unary "p--" (← expr fuel e) at_
      | [call, .token .RIGHT_PAREN _ _] => do
        let (name, type, arguments) ← callee fuel (.node 0 [call, .token .RIGHT_PAREN "" 0])
        match name, type with
        | some name, _ => return .call name arguments at_
        | none, some type => return .construct type arguments at_
        | none, none => none
      | [.node _ [.token operator text _], e] => match operator with
        | .PLUS | .DASH | .BANG | .TILDE => do return .unary text (← expr fuel e) at_
        | _ => none
      | [a, .token .COMMA _ _, b] => do return .comma (← expr fuel a) (← expr fuel b) at_
      | [a, .token operator _ _, b] => do return .binary (← operatorOf operator) (← expr fuel a) (← expr fuel b) at_
      | [a, .node _ [.token operator _ _], b] => do return .assign (← assignmentOf operator) (← expr fuel a) (← expr fuel b) at_
      | [c, .token .QUESTION _ _, a, .token .COLON _ _, b] => do return .choose (← expr fuel c) (← expr fuel a) (← expr fuel b) at_
      | _ => none

/-- A call: the name or the type in front of its parenthesis, and its arguments [GLSL ES 3.00: 9/27 to 47]. [5.4/1, 2] -/
def callee : (fuel : Nat) → SyntaxTree → Option (Option String × Option TypeExpr × List Expr)
  | 0, _ => none
  | fuel + 1, tree => match tree with
    | .token t text n => match t with
      | .IDENTIFIER | .FIELD_SELECTION => some (some text, none, [])
      | t => some (none, some (.mk none (if t = .TYPE_NAME then .named text else .keyword t) none n), [])
    | .node _ [one] => match r.rule one with
      | some .type_specifier => do return (none, some (← type fuel one), [])
      | _ => callee fuel one
    | .node _ [head, .token .LEFT_PAREN _ _] | .node _ [head, .token .RIGHT_PAREN _ _] | .node _ [head, .token .VOID _ _] => callee fuel head
    | .node _ [head, e] => do let (name, type, all) ← callee fuel head; return (name, type, all ++ [← expr fuel e])
    | .node _ [head, .token .COMMA _ _, e] => do let (name, type, all) ← callee fuel head; return (name, type, all ++ [← expr fuel e])
    | _ => none

/-- A type [GLSL ES 3.00: 9/207 to 276]. -/
def type : (fuel : Nat) → SyntaxTree → Option TypeExpr
  | 0, _ => none
  | fuel + 1, tree =>
    let at_ := placeOf tree
    match tree with
    | .token .TYPE_NAME name n => some (.mk none (.named name) none n)
    | .token t _ n => some (.mk none (.keyword t) none n)
    | .node _ [one] => type fuel one
    | .node _ [.node _ [.token p _ _], one] => do let t ← type fuel one; return .mk (some (← precisionOf p)) t.base t.array at_
    | .node _ [one, .token .LEFT_BRACKET _ _, .token .RIGHT_BRACKET _ _] => do let t ← type fuel one; return .mk t.precision t.base (some none) at_
    | .node _ [one, .token .LEFT_BRACKET _ _, e, .token .RIGHT_BRACKET _ _] => do let t ← type fuel one; return .mk t.precision t.base (some (some (← expr fuel e))) at_
    | .node _ [.token .STRUCT _ _, .token .IDENTIFIER name _, _, all, _] => do return .mk none (.struct (some name) (← (r.elements .struct_declaration_list fuel all).mapM (member fuel))) none at_
    | .node _ [.token .STRUCT _ _, _, all, _] => do return .mk none (.struct none (← (r.elements .struct_declaration_list fuel all).mapM (member fuel))) none at_
    | _ => none

/-- Members of a structure or of a block [GLSL ES 3.00: 9/264 to 276]. -/
def member : (fuel : Nat) → SyntaxTree → Option Member
  | 0, _ => none
  | fuel + 1, tree =>
    let names (all : SyntaxTree) : Option (List (String × Option (Option Expr) × Nat)) := (r.elements .struct_declarator_list fuel all).mapM fun
      | .node _ [.token .IDENTIFIER name n] => some (name, none, n)
      | .node _ [.token .IDENTIFIER name n, _, _] => some (name, some none, n)
      | .node _ [.token .IDENTIFIER name n, _, e, _] => do return (name, some (some (← expr fuel e)), n)
      | _ => none
    match tree with
    | .node _ [t, all, .token .SEMICOLON _ _] => do return .mk [] (← type fuel t) (← names all)
    | .node _ [q, t, all, .token .SEMICOLON _ _] => do return .mk (← qualifiers fuel q) (← type fuel t) (← names all)
    | _ => none

/-- Qualifiers [GLSL ES 3.00: 9/181 to 206]. -/
def qualifiers : (fuel : Nat) → SyntaxTree → Option (List Qualifier)
  | 0, _ => none
  | fuel + 1, tree => match tree with
    | .token t _ _ => match t with
      | .CONST => some [.const] | .IN => some [.in] | .OUT => some [.out] | .INOUT => some [.inout] | .UNIFORM => some [.uniform] | .ATTRIBUTE => some [.attribute] | .VARYING => some [.varying]
      | .SMOOTH => some [.smooth] | .FLAT => some [.flat] | .INVARIANT => some [.invariant] | _ => none
    | .node _ [.token .CENTROID _ _, .token .IN _ _] => some [.centroidIn]
    | .node _ [.token .CENTROID _ _, .token .OUT _ _] => some [.centroidOut]
    | .node _ [.token .LAYOUT _ _, _, all, _] => do
      let ids ← (r.elements .layout_qualifier_id_list fuel all).mapM fun
        | .node _ [.token .IDENTIFIER name _] => some (name, none)
        | .node _ [.token .IDENTIFIER name _, _, .token _ text _] => do return (name, some (← integerConstant text).1)
        | _ => none
      return [.layout ids]
    | .node _ parts => do return (← parts.mapM (qualifiers fuel)).flatten
end

/-- A type with qualifiers in front of it [GLSL ES 3.00: 9/178 to 180]. -/
def specified (fuel : Nat) : SyntaxTree → Option (List Qualifier × TypeExpr)
  | .node _ [q, t] => if r.rule q = some .type_qualifier ∨ r.rule q = some .parameter_type_qualifier then do return (← qualifiers r fuel q, ← type r fuel t) else none
  | .node _ [t] => do return ([], ← type r fuel t)
  | _ => none

/-- A parameter: its qualifiers, its type, and its name and brackets if it has them [GLSL ES 3.00: 9/144 to 158]. -/
def parameter (fuel : Nat) (tree : SyntaxTree) : Option ParameterExpr := do
  let .node _ parts := tree | none
  let (before, last) := (parts.dropLast, ← parts.getLast?)
  -- Nothing stands for `in`, and adds no qualifier.
  let all := (← before.mapM fun | .node _ [] => some [] | q => qualifiers r fuel q).flatten
  let place := placeOf tree
  match last with
  | .node _ [t] => return { qualifiers := all, type := ← type r fuel t, place }
  | .node _ [t, .token .IDENTIFIER name _] => return { qualifiers := all, type := ← type r fuel t, name := some name, place }
  | .node _ [t, _, e, .token .RIGHT_BRACKET _ _] => return { qualifiers := all, type := ← type r fuel t, array := some (some (← expr r fuel e)), place }
  | .node _ [t, .token .IDENTIFIER name _, _, e, _] => return { qualifiers := all, type := ← type r fuel t, name := some name, array := some (some (← expr r fuel e)), place }
  | _ => none

/-- A prototype [GLSL ES 3.00: 9/134 to 143]. -/
def function (tree : SyntaxTree) : (fuel : Nat) → SyntaxTree → Option FunctionExpr
  | 0, _ => none
  | fuel + 1, part => match part with
    | .node _ [t, .token .IDENTIFIER name _, .token .LEFT_PAREN _ _] => do let (all, returns) ← specified r fuel t; return { qualifiers := all, returns, name, parameters := [], place := placeOf tree }
    | .node _ [one] | .node _ [one, .token .RIGHT_PAREN _ _] => function tree fuel one
    | .node _ [head, p] | .node _ [head, .token .COMMA _ _, p] => do let f ← function tree fuel head; return { f with parameters := f.parameters ++ [← parameter r fuel p] }
    | _ => none

/-- The brackets and the initializer behind a name [GLSL ES 3.00: 9/159 to 176]. -/
def rest (fuel : Nat) (name : String) (place : Nat) : List SyntaxTree → Option Declared
  | [] => some { name, place }
  | [.token .EQUAL _ _, e] => do return { name, place, initializer := some (← expr r fuel e) }
  | [.token .LEFT_BRACKET _ _, n, .token .RIGHT_BRACKET _ _] => do return { name, place, array := some (some (← expr r fuel n)) }
  | [.token .LEFT_BRACKET _ _, .token .RIGHT_BRACKET _ _, .token .EQUAL _ _, e] => do return { name, place, array := some none, initializer := some (← expr r fuel e) }
  | [.token .LEFT_BRACKET _ _, n, .token .RIGHT_BRACKET _ _, .token .EQUAL _ _, e] => do return { name, place, array := some (some (← expr r fuel n)), initializer := some (← expr r fuel e) }
  | _ => none

/-- The names of a declaration, one after the other. -/
def declarators (fuel : Nat) : (depth : Nat) → SyntaxTree → Option Declaration
  | 0, _ => none
  | depth + 1, tree => match tree with
    | .node _ [one] => match r.rule one with
      | some .single_declaration => declarators fuel depth one
      | _ => do let (all, t) ← specified r fuel one; return .variables all t [] (placeOf tree)
    | .node _ [.token .INVARIANT _ n, .token .IDENTIFIER name m] => some (.invariant [(name, m)] n)
    | .node _ (head :: .token .COMMA _ _ :: .token .IDENTIFIER name n :: more) => do match ← declarators fuel depth head with
      | .variables all t names place => return .variables all t (names ++ [← rest r fuel name n more]) place
      | .invariant names place => if more.isEmpty then return .invariant (names ++ [(name, n)]) place else none
      | _ => none
    | .node _ (t :: .token .IDENTIFIER name n :: more) => do let (all, t) ← specified r fuel t; return .variables all t [← rest r fuel name n more] (placeOf tree)
    | _ => none

/-- A declaration [GLSL ES 3.00: 9/124 to 133]. -/
def declaration (fuel : Nat) (tree : SyntaxTree) : Option Declaration := do
  let .node _ parts := tree | none
  let at_ := placeOf tree
  let members (all : SyntaxTree) := (r.elements .struct_declaration_list fuel all).mapM (member r fuel)
  match parts with
  | [.token .PRECISION _ _, .node _ [.token p _ _], t, _] => return .precision (← precisionOf p) (← type r fuel t) at_
  | [one, .token .SEMICOLON _ _] => match r.rule one with
    | some .function_prototype => return .prototype (← function r one fuel one)
    | some .type_qualifier => return .qualifiers (← qualifiers r fuel one) at_
    | _ => declarators r fuel fuel one
  | q :: .token .IDENTIFIER name _ :: _ :: all :: _ :: more => match more with
    | [_] => return .block (← qualifiers r fuel q) name (← members all) none none at_
    | [.token .IDENTIFIER own _, _] => return .block (← qualifiers r fuel q) name (← members all) (some own) none at_
    | [.token .IDENTIFIER own _, _, n, _, _] => return .block (← qualifiers r fuel q) name (← members all) (some own) (some (← expr r fuel n)) at_
    | _ => none
  | _ => none

/-- A condition of a loop [GLSL ES 3.00: 9/314 to 316]. -/
def condition (fuel : Nat) : SyntaxTree → Option ConditionExpr
  | .node _ [t, .token .IDENTIFIER name n, _, e] => do let (all, t) ← specified r fuel t; return .variable all t name (← expr r fuel e) n
  | .node _ [e] => do return .expression (← expr r fuel e)
  | _ => none

/-- A statement [GLSL ES 3.00: 9/279 to 340]. -/
def statement : (fuel : Nat) → SyntaxTree → Option Stmt
  | 0, _ => none
  | fuel + 1, tree =>
    let at_ := placeOf tree
    let body (all : SyntaxTree) : Option (List Stmt) := (r.elements .statement_list fuel all).mapM (statement fuel)
    let optional : SyntaxTree → Option (Option ConditionExpr) := fun
      | .node _ [] => some none
      | .node _ [c] => (condition r fuel c).map some
      | _ => none
    match tree with
    | .token .. => none
    | .node p parts => match r.version.grammar.left p, parts with
      | .declaration_statement, [d] => (declaration r fuel d).map .declare
      | .expression_statement, [_] => some (.expression none at_)
      | .expression_statement, [e, _] => do return .expression (some (← expr r fuel e)) at_
      | .compound_statement_with_scope, [_, _] => some (.block true [] at_)
      | .compound_statement_with_scope, [_, all, _] => do return .block true (← body all) at_
      | .compound_statement_no_new_scope, [_, _] => some (.block false [] at_)
      | .compound_statement_no_new_scope, [_, all, _] => do return .block false (← body all) at_
      | .selection_statement, [_, _, e, _, .node _ [yes]] => do return .if (← expr r fuel e) (← statement fuel yes) none at_
      | .selection_statement, [_, _, e, _, .node _ [yes, _, no]] => do return .if (← expr r fuel e) (← statement fuel yes) (some (← statement fuel no)) at_
      | .switch_statement, [_, _, e, _, _, .node _ [], _] => do return .switch (← expr r fuel e) [] at_
      | .switch_statement, [_, _, e, _, _, .node _ [all], _] => do return .switch (← expr r fuel e) (← body all) at_
      | .case_label, [_, e, _] => do return .case (some (← expr r fuel e)) at_
      | .case_label, [_, _] => some (.case none at_)
      | .iteration_statement, [.token .WHILE _ _, _, c, _, s] => do return .while (← condition r fuel c) (← statement fuel s) at_
      | .iteration_statement, [.token .DO _ _, s, _, _, e, _, _] => do return .doWhile (← statement fuel s) (← expr r fuel e) at_
      | .iteration_statement, [.token .FOR _ _, _, .node _ [first], .node _ (c :: _ :: after), _, s] => do
        return .for (← statement fuel first) (← optional c) (← after.head?.mapM (expr r fuel)) (← statement fuel s) at_
      | .jump_statement, .token .CONTINUE _ _ :: _ => some (.continue at_)
      | .jump_statement, .token .BREAK _ _ :: _ => some (.break at_)
      | .jump_statement, .token .DISCARD _ _ :: _ => some (.discard at_)
      | .jump_statement, [.token .RETURN _ _, _] => some (.return none at_)
      | .jump_statement, [.token .RETURN _ _, e, _] => do return .return (some (← expr r fuel e)) at_
      | _, [one] => statement fuel one
      | _, _ => none

/-- A whole shader [GLSL ES 3.00: 9/341 to 348]. -/
def shader (fuel : Nat) (tree : SyntaxTree) : Option (List Global) := (r.elements .translation_unit fuel tree).mapM fun
  | .node _ [d] => match r.rule d, d with
    | some .function_definition, .node _ [f, body] => do
      let .block _ body _ ← statement r fuel body | none
      return .function (← function r f fuel f) body
    | _, d => (declaration r fuel d).map .declare
  | _ => none

end Reader

end Shaders.Glsl
