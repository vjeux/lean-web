import IsoC.Tokens

/-!
# What the tokens of a program are, by the productions

C23 6.5 to 6.9 have the productions. Two readings of the same tokens are told apart by what an identifier is: a name that a `typedef` has declared, and that is visible, stands for a type, and any other one doesn't.
So the names that are declared are kept while a program is read, with their scopes (C23 6.2.1).
-/

namespace IsoC

open Grammar (Rule)

/-- What is known where something is read. -/
structure Names where
  /-- The names of each scope that is open, the innermost one first, each with whether it stands for a type (C23 6.2.1p4). -/
  scopes : List (List (String × Bool)) := [[]]
  /-- Whether the specifiers that are being read have said a type already. A typedef name is the only type specifier of its declaration (C23 6.7.3.1p2). -/
  hasType : Bool := false
  isTypedef : Bool := false
  inParameter : Bool := false
deriving Inhabited

namespace Names

/-- Whether a name stands for a type: as the innermost scope says that has it (C23 6.2.1p4/7). -/
def isType (names : Names) (name : String) : Bool :=
  (names.scopes.findSome? (·.lookup name)).getD false

/-- A name of the innermost scope. -/
def declare (names : Names) (name : String) (isType : Bool) : Names :=
  match names.scopes with
  | [] => { names with scopes := [[(name, isType)]] }
  | scope :: rest => { names with scopes := ((name, isType) :: scope) :: rest }

end Names

/-- What the tables know a token by. -/
def keyOfIdentifier : UInt64 := 1
def keyOfConstant : UInt64 := 2
def keyOfString : UInt64 := 3
def keyOfText (text : String) : UInt64 := hash text ||| 0x8000000000000000

/-- The grammar of programs, by their tokens. What an identifier, a constant and a string literal look like is read before. -/
def phraseGrammar : Grammar Rule where
  rules := Rule.all.toArray
  number := Rule.ctorIdx
  ways := Rule.ways
  keyOfWord := keyOfText
  keyOfToken
    | .identifier => some keyOfIdentifier
    | .constant => some keyOfConstant
    | .stringLiteral => some keyOfString
    | _ => none

/-- What each rule of it can begin with. -/
def phraseTables : Tables := phraseGrammar.tables

/-- The identifier that a declarator declares, by its place among the tokens (C23 6.7.7.1p4): the one in the middle. -/
def declaredBy (tree : Tree Rule) : Option Nat :=
  match tree with
  | .node .declarator _ [_, direct] => declaredBy direct
  | .node .directDeclarator 0 (.part at_ _ :: _) => some at_
  | .node .directDeclarator 1 [_, inner, _] => declaredBy inner
  | .node .directDeclarator _ (inner :: _) => declaredBy inner
  | .node .arrayDeclarator _ (inner :: _) => declaredBy inner
  | .node .functionDeclarator _ (inner :: _) => declaredBy inner
  | _ => none

/-- The parameters of the function that a declarator declares: those right behind its name (C23 6.7.7.1p1). -/
def parametersBy (tree : Tree Rule) : Option (Tree Rule) :=
  match tree with
  | .node .declarator _ [_, direct] => parametersBy direct
  | .node .directDeclarator 1 [_, inner, _] => parametersBy inner
  | .node .directDeclarator _ (inner :: _) => parametersBy inner
  | .node .arrayDeclarator _ (inner :: _) => parametersBy inner
  | .node .functionDeclarator _ [inner, _, parameters, _] =>
    match parametersBy inner with
    | some own => some own
    | none => some parameters
  | _ => none

/-- The names that the parameters in a list have (C23 6.7.7.1p1). -/
def namesOfParameters (tree : Tree Rule) : List Nat :=
  match tree with
  | .node .parameterTypeList _ (list :: _) => namesOfParameters list
  | .node .parameterList 0 [one] => namesOfParameters one
  | .node .parameterList _ [list, _, one] => namesOfParameters list ++ namesOfParameters one
  | .node .parameterDeclaration 0 children => match children.getLast? with
    | some declarator => (declaredBy declarator).toList
    | none => []
  | _ => []

/-- A type specifier that an annex adds to the production, or the name of an extended integer type in our headers, stands where `_Complex` does (C23 G.2p1/1, G.2p1/2, H.7p1). -/
def standIn (text : String) : String :=
  if text = "_Imaginary" || text.startsWith "_Float" || text.startsWith "__iso_extended_" || (text.startsWith "_Decimal" && !["_Decimal32", "_Decimal64", "_Decimal128"].contains text) then "_Complex" else text

/-- Tokens as a language. -/
def phrases (tokens : Array Lexeme) : Reading Rule Names where
  toGrammar := phraseGrammar
  tables := phraseTables
  size := tokens.size
  key at_ := match tokens[at_]? with
    | none => 0
    | some token => match token.category with
      | .identifier => keyOfIdentifier
      | .constant => keyOfConstant
      | .string => keyOfString
      -- These three are constants, and nothing else (C23 6.4.5.6p1).
      | .keyword => if isPredefined token then keyOfConstant else keyOfText (standIn token.text)
      | .punctuator => keyOfText token.text
  word text at_ := match tokens[at_]? with
    | some token => if (token.category = .keyword ∧ standIn token.text = text) ∨ (token.category = .punctuator ∧ token.text = text) then some (at_ + 1) else none
    | none => none
  prose number at_ := match number, tokens[at_]? with
    -- Any token that is no parenthesis, bracket or brace (C23 6.7.13.2p1).
    | 11, some token => if token.category = .punctuator ∧ ["(", ")", "[", "]", "{", "}"].contains token.text then none else some (at_ + 1)
    | _, _ => none
  token rule at_ := match rule, tokens[at_]? with
    | .identifier, some token => if token.category = .identifier then some (at_ + 1) else none
    | .constant, some token => if token.category = .constant ∨ isPredefined token then some (at_ + 1) else none
    | .stringLiteral, some token => if token.category = .string then some (at_ + 1) else none
    | _, _ => none
  enter rule names _ := match rule with
    -- Each declaration says its own types.
    | .declaration | .functionDefinition | .memberDeclaration | .typeName | .enumTypeSpecifier =>
      .to { names with hasType := false, isTypedef := false, inParameter := false }
    | .parameterDeclaration => .to { names with hasType := false, isTypedef := false, inParameter := true }
    -- A block, and the parameters of a prototype, are scopes (C23 6.2.1p4, 6.8.1p3).
    | .primaryBlock | .secondaryBlock | .parameterTypeList => .to { names with scopes := [] :: names.scopes }
    | _ => .keep
  after rule way index tree names at_ := match rule, way, index, tree with
    -- An object, a function or a type is declared behind its declarator (C23 6.2.1p7/4), and so is a parameter.
    | .initDeclarator, _, 0, tree => declare names tree names.isTypedef
    | .parameterDeclaration, 0, 2, tree => declare names tree false
    | .functionDefinition, _, 2, tree =>
      let names := ((declaredBy tree).bind nameAt).elim names (names.declare · false)
      -- Its parameters have the scope of its body (C23 6.2.1p4/3).
      let own := ((parametersBy tree).map namesOfParameters).getD [] |>.filterMap nameAt |>.map (·, false)
      .to { names with scopes := own :: names.scopes }
    -- An enumeration constant is declared behind its enumerator (C23 6.2.1p7/2).
    | .enumerator, _, 0, tree => match tree with
      | .node _ _ [.part own _] => (nameAt own).elim .keep fun name => .to (names.declare name false)
      | _ => .keep
    -- A name that stands for a type is no expression.
    | .primaryExpression, 0, 0, .part own _ => if isTypeAt names own then .refuse else .keep
    -- Where it could be either one in a parameter, it is the name of a type (C23 6.7.7.4p10).
    | .directDeclarator, 0, 0, .part own _ => if names.inParameter && isTypeAt names own && (tokens[own - 1]?.map (·.text)) = some "(" then .refuse else .keep
    | _, _, _, _ => if at_ = 0 then .keep else .keep
  leave rule _ children begun names _ := match rule, children with
    -- The first specifier that a typedef name can be is one: a name that stands for a type around a block can't be declared in it by `auto` alone (C23 6.7.9p3/7).
    | .typedefName, [.part own _] => if !names.hasType && isTypeAt names own then .keep else .refuse
    | .typeSpecifier, _ => .to { names with hasType := true }
    | .storageClassSpecifier, [.part own _] => if (tokens[own]?.map (·.text)) = some "typedef" then .to { names with isTypedef := true } else .keep
    -- `_Atomic` in front of a parenthesis is a type specifier, and no qualifier (C23 6.7.3.5p4/2, 6.7.4.1p4).
    | .typeQualifier, [.part own _] =>
      if (tokens[own]?.map (·.text)) = some "_Atomic" && (tokens[own + 1]?.map (·.text)) = some "(" then .refuse else .keep
    | .declaration, _ | .memberDeclaration, _ | .typeName, _ | .enumTypeSpecifier, _ | .parameterDeclaration, _ =>
      .to { names with hasType := begun.hasType, isTypedef := begun.isTypedef, inParameter := begun.inParameter }
    | .primaryBlock, _ | .secondaryBlock, _ | .parameterTypeList, _ => .back
    | .functionDefinition, _ => .to { names with scopes := names.scopes.tail, hasType := begun.hasType, isTypedef := begun.isTypedef }
    | _, _ => .keep
where
  isPredefined (token : Lexeme) : Bool :=
    token.category = .keyword && (token.text = "true" || token.text = "false" || token.text = "nullptr")
  nameAt (at_ : Nat) : Option String := tokens[at_]?.map (·.text)
  isTypeAt (names : Names) (at_ : Nat) : Bool := (nameAt at_).elim false names.isType
  declare (names : Names) (tree : Tree Rule) (isType : Bool) : Change Names :=
    match (declaredBy tree).bind nameAt with
    | some name => .to (names.declare name isType)
    | none => .keep

end IsoC
