import Rust.Syntax.Words

/-!
# The grammar, ready to read tokens

A production is only looked at where the next token can begin it, and a text that stands between brackets is known to do so. What the text writes with itself in front, such as
`Expression -> Expression + Expression`, is taken apart here by the table of precedence (expr.precedence): an operator has the line of its sign, and how it associates.
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- For each class of tokens whether something can begin with one, and whether it can be nothing. -/
structure Starts where
  by' : ByteArray
  isNothing : Bool
  deriving Inhabited, BEq

def Starts.none : Starts := ⟨⟨Array.replicate classCount 0⟩, false⟩
def Starts.nothing : Starts := { Starts.none with isNothing := true }
def Starts.or (one other : Starts) : Starts := ⟨⟨one.by'.data.zipWith (· ||| ·) other.by'.data⟩, one.isNothing || other.isNothing⟩
def Starts.of (p : Nat → Bool) : Starts := ⟨⟨(Array.range classCount).map fun i => if p i then 1 else 0⟩, false⟩
def Starts.has (starts : Starts) (cls : Nat) : Bool := starts.by'[cls]! != 0

/-- The class of a punctuation that no production has the text of, as `<-`. -/
def clsOfPunctuation : Nat := texts.size + 6 + otherKinds.size

section
variable (ofClass : Array (List Name)) (ofName : Name → Starts)

mutual
def startsOf : Expr Name → Starts
  | .name n => if isLexical n then .of fun i => (ofClass.getD i []).contains n else ofName n
  | .text signs => .of fun i => match texts[i]? with
    | some text => text == signs || (signs.length < text.length && text.startsWith signs)
    | none => (signs == "<" && i == clsOfPunctuation) || (classCount ≤ i + earlyNames.size && earlyNames[i + earlyNames.size - classCount]? == some signs)
  | .seq parts => startsOfAll parts
  | .choice ways => startsOfAny ways
  | .times what least _ => if least == 0 then (startsOf what).or .nothing else startsOf what
  | .such what _ _ => startsOf what
  | .cut | .isNext _ | .notNext _ => .nothing
  | _ => .none

def startsOfAll : List (Expr Name) → Starts
  | [] => .nothing
  | part :: rest =>
    let first := startsOf part
    if first.isNothing then
      let other := startsOfAll rest
      { first.or other with isNothing := other.isNothing }
    else first

def startsOfAny : List (Expr Name) → Starts
  | [] => .none
  | way :: ways => (startsOf way).or (startsOfAny ways)
end
end

/-- What a production can begin with because it takes a whole fragment. -/
def startsOfFragments (n : Name) : Starts :=
  .of fun i => match fragmentKinds[i - texts.size - kinds.size]? with
    | some kind => texts.size + kinds.size ≤ i && mayTake n kind
    | none => false

/-- What all productions can begin with, by their numbers: from what the round before has found, until nothing changes. -/
def startsRounds (edition : Edition) (isLibrary : Bool) (ofClass : Array (List Name)) : (rounds : Nat) → Array Starts → Array Starts
  | 0, all => all
  | rounds + 1, all =>
    let next := names.map fun n => if isLexical n then .none else (startsOf ofClass (fun m => all[m.ctorIdx]!) (ruleOf edition isLibrary n)).or (startsOfFragments n)
    if next == all then all else startsRounds edition isLibrary ofClass rounds next

/-- A part of a production, ready to run. -/
inductive Ready where
  /-- A token that is written so. Where a list of generic arguments ends, or a type begins, it can also be the beginning of one: `>` of `>>`. -/
  | text (signs : String) (canBreak : Bool)
  /-- A token of one of the lexer's kinds. -/
  | lexical (n : Name)
  /-- Another production. `isInside` says that it stands between brackets, so what its place forbids doesn't hold there. -/
  | name (n : Name) (isInside : Bool)
  /-- An operand of an operator, which is an expression that the operator's precedence allows there. -/
  | operand
  | seq (parts : List Ready)
  | choice (ways : List Ready)
  | optional (what : Ready)
  | many (what : Ready)
  /-- What `what` matches, when it's none of these names and texts. -/
  | except (what : Ready) (names : List Name) (texts : List String) (orEndsInBrace : Bool)
  /-- Only where the next token is one of these. -/
  | guarded (starts : Starts) (what : Ready)
  /-- In the head of a loop, an `if` or a `match`, where a brace begins the block. -/
  | head (what : Ready)
  /-- Where a statement or the expression of an arm begins, which a block there ends. -/
  | statement (what : Ready)
  /-- In such a head, not where the next token is a brace. -/
  | noBrace (what : Ready)
  /-- Where this comes next, or where it doesn't, which takes nothing. -/
  | isNext (what : Ready)
  | notNext (what : Ready)
  | cut
  | never
  deriving Inhabited

/-- The signs that can be the beginning of a longer token in this production. Of `&&`, `||`, `<<` and `>>` the FLS says that they "may be treated as a single compound punctuator or two adjacent
simple punctuators" (fls_5zxdgxy8tjrq), and `>=`, `>>=` and `<-` are taken apart in the same places (`docs/spec-issues/rust-two-signs-in-one.md`). -/
def broken : Name → List String
  | .GenericArgs | .GenericParams | .QualifiedPathType | .UseBoundGenericArgs => ["<", ">"]
  | .ReferenceType => ["&"]
  | .ClosureExpression => ["|"]
  | _ => []

mutual
/-- The names and the texts that a condition excludes. A production that only lists others stands for them. -/
def excluded : Expr Name → List Name × List String
  | .name n => match rule n with
    | .choice ways => match n with
      | .ExcludedConditions | .ExcludedMatchConditions | .MacroRepOp => listed ways
      | _ => ([n], [])
    | _ => ([n], [])
  | .text signs => ([], [signs])
  | _ => ([], [])

def excludedAll : List (Expr Name) → List Name × List String
  | [] => ([], [])
  | one :: rest => ((excluded one).1 ++ (excludedAll rest).1, (excluded one).2 ++ (excludedAll rest).2)
/-- The names and texts that a list has, without looking into them. -/
def listed : List (Expr Name) → List Name × List String
  | [] => ([], [])
  | .name n :: rest => (n :: (listed rest).1, (listed rest).2)
  | .text signs :: rest => ((listed rest).1, signs :: (listed rest).2)
  | _ :: rest => listed rest
end

/-- Where a block ends a statement: "This can cause an ambiguity between it being parsed as a standalone statement and as a part of another expression; in this case, it is parsed as a
statement." (statement.expr.restriction-semicolon) The arms of a `match` are read so too, and only `.` and `?` go on behind such a block (`docs/spec-issues/rust-blocks-that-end-statements.md`). -/
def beginsStatement : Name → Bool
  | .ExpressionStatement | .Statements | .MatchArms => true
  | _ => false

/-- The operators whose operand can be left out, and doesn't begin with the brace of the block in a head (`docs/spec-issues/rust-braces-in-heads.md`). -/
def endsInHead : Name → Bool
  | .RangeExpr | .RangeInclusiveExpr | .RangeToExpr | .RangeToInclusiveExpr | .BreakExpression => true
  | _ => false

section
variable (starts : Expr Name → Starts) (place : Name) (hasOperands : Bool)

/-- Look at it only where the next token can begin it. -/
def guard (e : Expr Name) (ready : Ready) : Ready :=
  let own := starts e
  if own.isNothing then ready else .guarded own ready

mutual
/-- `depth` says in how many brackets of its production a part is. -/
def readyOf (depth : Nat) : Expr Name → Ready
  | .name n =>
    if isLexical n then .lexical n
    else if hasOperands && n == .Expression && depth == 0 then if endsInHead place then .noBrace .operand else .operand
    else if beginsStatement place && (n == .Expression || n == .ExpressionWithoutBlock) then .statement (.name n (depth != 0))
    else .name n (depth != 0)
  | .text signs => .text signs ((broken place).contains signs)
  | .seq parts => .seq (readyOfAll depth parts)
  | .choice ways => .choice (readyOfAny depth ways)
  | .times what least most =>
    let own := guard starts what (readyOf depth what)
    match least, most with
    | 0, some 1 => .optional own
    | 0, none => .many own
    | 1, none => .seq [own, .many own]
    | _, _ => .never
  | .such what that these =>
    let (names, texts) := excludedAll these
    let own := readyOf depth what
    match that with
    | .except => if names.contains .StructExpression then .head (.except own names texts false) else .except own names texts false
    | .exceptOrEndsInBrace => .except own names texts true
    | _ => .never
  | .cut => .cut
  | .isNext what => .isNext (readyOf depth what)
  | .notNext what => .notNext (readyOf depth what)
  | _ => .never

def readyOfAll (depth : Nat) : List (Expr Name) → List Ready
  | [] => []
  | .text signs :: rest =>
    let inner := if ["(", "[", "{"].contains signs then depth + 1 else if [")", "]", "}"].contains signs then depth - 1 else depth
    .text signs ((broken place).contains signs) :: readyOfAll inner rest
  | part :: rest => readyOf depth part :: readyOfAll depth rest

def readyOfAny (depth : Nat) : List (Expr Name) → List Ready
  | [] => []
  | way :: ways => guard starts way (readyOf depth way) :: readyOfAny depth ways
end
end

/-- How operators of one line of the table group. -/
inductive Associates where
  | left
  | right
  /-- "Require parentheses". -/
  | never
  deriving DecidableEq, Repr, Inhabited

/-- A way to write an expression: the productions that lead to it, and what it says behind its first operand, if it begins with one. -/
structure Form where
  /-- From `ExpressionWithoutBlockNoAttrs` or `ExpressionWithBlockNoAttrs` on. -/
  path : List Name
  isBlock : Bool
  rest : Ready
  starts : Starts
  /-- The line of the table of precedence, from 1. What is no operator has 0. -/
  level : Nat := 0
  associates : Associates := .left
  deriving Inhabited

/-- The lines of the table that have this sign for this rule. -/
def lineOf (sign : String) (rule' : String) : Option (Nat × Associates) :=
  let has (row : List (String × String) × String) := row.1.any fun (shown, name) => (shown == sign || shown.isEmpty) && rule'.startsWith name
  (precedence.findIdx? has).map fun i =>
    (i + 1, match precedence[i]?.map (·.2) with
      | some "right to left" => .right
      | some "Require parentheses" => .never
      | _ => .left)

mutual
/-- The first text of a part, which is the sign of an operator. -/
def signOf : Expr Name → Option String
  | .text signs => some signs
  | .seq parts => signOfAll parts
  | .choice ways => signOfAll ways
  | .times what _ _ => signOf what
  | _ => none

def signOfAll : List (Expr Name) → Option String
  | [] => none
  | part :: rest => (signOf part).or (signOfAll rest)
end

/-- The line of a production that begins or ends with an operand. The table names no line for `await` and for the index of a tuple, which are written like fields, and has the ranges by both
of their signs. -/
def lineOfForm (n : Name) (body : Expr Name) : Option (Nat × Associates) :=
  let sign := (signOf body).getD ""
  match n with
  | .AwaitExpression | .TupleIndexingExpression | .FieldExpression => lineOf "" "expr.field"
  | .MethodCallExpression => lineOf "" "expr.method"
  | .CallExpression => lineOf "" "expr.call"
  | .IndexExpression => lineOf "" "expr.array.index"
  | .TryPropagationExpression => lineOf sign "expr.try"
  | .BorrowExpression => lineOf "" "expr.operator.borrow"
  | .DereferenceExpression => lineOf sign "expr.deref"
  | .NegationExpression => lineOf sign "expr.negate"
  | .TypeCastExpression => lineOf sign "expr.as"
  | .ArithmeticOrLogicalExpression => lineOf sign "expr.arith-logic"
  | .ComparisonExpression => lineOf sign "expr.cmp"
  | .LazyBooleanExpression => lineOf sign "expr.bool-logic"
  | .AssignmentExpression => lineOf sign "expr.assign"
  | .CompoundAssignmentExpression => lineOf sign "expr.compound-assign"
  | .RangeExpr | .RangeFromExpr | .RangeInclusiveExpr | .RangeToExpr | .RangeToInclusiveExpr => lineOf sign "expr.range"
  | .ReturnExpression => lineOf "return" "expr.return"
  | .BreakExpression => lineOf "break" "expr.loop.break"
  | .ClosureExpression => lineOf "" "expr.closure"
  | _ => none

/-- The names that only choose between ways to write an expression. -/
def isFamily : Name → Bool
  | .ExpressionWithoutBlockNoAttrs | .ExpressionWithBlockNoAttrs | .OperatorExpression | .RangeExpression => true
  | _ => false

/-- Whether an expression of this kind can have another one at its end or at its beginning. -/
def isOperator (n : Name) : Bool := (lineOfForm n (rule n)).isSome

/-- All ways to write an expression below a name, in the order of the text: those with an operand in front, and the others. -/
def formsOf (edition : Edition) (isLibrary : Bool) (starts : Expr Name → Starts) (isBlock : Bool) : (depth : Nat) → (path : List Name) → Name → List (Bool × Form)
  | 0, _, _ => []
  | depth + 1, path, n =>
    let path := path ++ [n]
    let ways := match ruleOf edition isLibrary n with
      | .choice ways => ways
      | other => [other]
    if isFamily n then
      ways.flatMap fun way => match way with
        | .name m => formsOf edition isLibrary starts isBlock depth path m
        | _ => []
    else if isOperator n then
      ways.map fun way =>
        let (level, associates) := (lineOfForm n way).getD (0, .left)
        match way with
        | .seq (.name .Expression :: rest) =>
          (true, { path, isBlock, rest := readyOf starts n true 0 (.seq rest), starts := starts (.seq rest), level, associates })
        | _ => (false, { path, isBlock, rest := readyOf starts n true 0 way, starts := starts way, level, associates })
    else [(false, { path := path.dropLast, isBlock, rest := .name n false, starts := starts (.name n) })]

/-- A grammar that is ready to run. -/
structure Ready.Grammar where
  edition : Edition
  /-- Whether it's for the library's own source, which has features that are not stable. -/
  isLibrary : Bool
  /-- What the productions of the lexer can begin with. -/
  begins : Array Lexer.Begins
  classes : Classes
  /-- Which tokens are one of a name of the lexer, by their classes. -/
  lexical : Array (List Name)
  /-- What each production can begin with, by its number. -/
  starts : Array Starts
  /-- Each production of syntax, by its number. -/
  rules : Array Ready
  /-- What an expression can begin with, by the class of its first token, and what can go on behind one, by the class of the next. -/
  seeds : Array (List Form)
  operators : Array (List Form)

def ready (edition : Edition) (isLibrary : Bool := false) : Ready.Grammar :=
  let classes := Syntax.classes edition
  let lexical := namesOfClass
  let all := startsRounds edition isLibrary lexical names.size (names.map fun _ => .none)
  let starts := startsOf lexical fun m => all[m.ctorIdx]!
  let forms := formsOf edition isLibrary starts false 8 [] .ExpressionWithoutBlockNoAttrs ++ formsOf edition isLibrary starts true 8 [] .ExpressionWithBlockNoAttrs
  let byClass (isBehind : Bool) := (Array.range classCount).map fun cls => forms.filterMap fun (is, form) => if is == isBehind && form.starts.has cls then some form else none
  { edition, isLibrary, classes, lexical, starts := all
    begins := beginsOfFiles edition isLibrary (characters edition identifiers)
    rules := names.map fun n => if isLexical n then .never else readyOf starts n false 0 (ruleOf edition isLibrary n)
    seeds := byClass false
    operators := byClass true }

end Rust.Syntax
