import Shaders.Glsl.Declare

/-!
# Statements

§6.2 to §6.4 of GLSL ES 3.00 and of GLSL ES 1.00. WebGL 1.0 (§4.3) lets a shader of GLSL ES 1.00 have only the loops that Appendix A, §4, has.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Case Approx)
open Check

def boolean : GlslType := .scalar .bool

/-- An expression that decides something (§6.2, §6.3). -/
def decisionOf (e : Typed) : Check Typed := do
  if e.type ≠ boolean then fail e.line "S0003" s!"a condition of the type {← nameOf e.type}"
  return e

/-- What is not true. -/
def negated (e : Typed) : Term := callTerm "!" [e.read] boolean.lowered

/-- A declaration where a statement can stand. -/
def declareHere : Declaration → Check Unit
  | .variables type names => do
    let base ← typeAt type.line true type.type
    if base = .void ∧ !names.isEmpty then fail type.line "G0001" "a variable of the type void"
    if names.isEmpty then
      let _ ← arrayType type.line base type.array none
      if type.qualifiers.storage.isSome ∧ type.qualifiers.storage ≠ some .const then declareLocal type.qualifiers base type.array { line := type.line, name := "" }
    for d in names do declareLocal type.qualifiers base type.array d
  | .invariant line names => do for name in names do invariantOf line name
  | .precision line p type => setPrecision line p type
  | .prototype p => fail p.line "G0001" "a function is declared inside of another one"
  | .block line .. => fail line "S0046" "a block inside of a function"
  | .defaults line _ => fail line "S0060" "a layout inside of a function"
where
  setPrecision (line : Nat) (p : Precision) (type : TypeSpec) : Check Unit := do
    let t ← typeAt line false type
    let isRight := t = .scalar .f32 ∨ t = .scalar .i32 ∨ (t matches .sampler _)
    if !isRight then fail line "S0028" s!"a default precision for {← nameOf t}"
    modify fun s => match s.scopes with
      | first :: rest => { s with scopes := { first with precisions := (t, p) :: first.precisions } :: rest }
      | [] => s

/-! ## The loops of GLSL ES 1.00 (Appendix A, §4) -/

/-- The variable that a loop counts with, from the declaration at its beginning. -/
def loopIndexOf (line : Nat) (first : Stmt) : Check Variable := do
  let bad {α : Type} (what : String) : Check α := fail line "G0001" s!"a loop that GLSL ES 1.00 doesn't have: {what}"
  let .declare (.variables type [d]) := first | bad "it declares no counter"
  let base ← typeAt line false type.type
  if base ≠ .scalar .i32 ∧ base ≠ .scalar .f32 then bad "its counter is neither an int nor a float"
  if type.qualifiers.storage.isSome ∨ d.array.isSome then bad "its counter has a qualifier or a size"
  let (initial, _) ← collect (d.initializer.mapM expression)
  if (initial.bind (·.value)).isNone then bad "its counter begins with no constant"
  declareLocal type.qualifiers base none d (isLoopIndex := true)
  match ← lookup d.name with
  | some (.variable v) => return v
  | _ => bad "it declares no counter"

/-- The condition compares the counter with a constant. -/
def checkLoopCondition (line : Nat) (index : Variable) (c : Option Condition) : Check Unit := do
  let bad : Check Unit := fail line "G0001" "a loop that GLSL ES 1.00 doesn't have: its condition doesn't compare its counter with a constant"
  match c with
  | some (.expression (.binary _ operator (.name _ name) e)) =>
    if name ≠ index.name ∨ !["<", ">", "<=", ">=", "==", "!="].contains operator then bad
    let (e, _) ← collect (expression e)
    if e.value.isNone then bad
  | _ => bad

/-- What the counter gets at the end of each round: one more, one less, or a constant more or less. -/
def loopStep (line : Nat) (index : Variable) (next : Option Expr) : Check Unit := do
  let bad : Check Unit := fail line "G0001" "a loop that GLSL ES 1.00 doesn't have: its counter doesn't go by a constant"
  let own : Typed := { ← variableOf line index with target := some index.name }
  match next with
  | some (.postfix _ operator (.name _ name)) | some (.unary _ operator (.name _ name)) =>
    if name ≠ index.name ∨ !["++", "--"].contains operator then bad
    let _ ← stepOf line operator false own
  | some (.assign _ operator (.name _ name) e) =>
    if name ≠ index.name ∨ !["+=", "-="].contains operator then bad
    let e ← collect (expression e)
    if e.1.value.isNone then bad
    let _ ← assignmentOf line operator (own, []) e
  | _ => bad

/-! ## switch (GLSL ES 3.00, §6.2) -/

/-- Whether control flow never comes behind a statement. -/
def isJump : Command → Bool
  | .«break» | .«continue» | .«return» _ => true
  | _ => false

/-- The statements behind each label, with the values of the labels that stand together. -/
abbrev Group := List (Option Int) × List Command

/-- A group goes on with the next one unless it ends with a jump. -/
def withFallThrough : List Group → List Group
  | [] => []
  | (labels, body) :: rest =>
    let rest := withFallThrough rest
    (labels, if body.any isJump then body else body ++ (rest.head?.map (·.2)).getD []) :: rest

/-- What stands in a loop. -/
def inLoop (body : Check Unit) : Check Unit := do
  modify fun s => { s with loops := s.loops + 1 }
  body
  modify fun s => { s with loops := s.loops - 1 }

/-- Leave a loop where its condition does not hold. -/
def loopCondition : Condition → Check Unit
  | .expression e => do
    let c ← decisionOf (← expression e)
    emit (.«if» (negated c) [.«break»] [])
  | .declare type d => do
    let base ← typeAt type.line false type.type
    if base ≠ boolean then fail type.line "S0003" "a condition that declares something else than a bool"
    declareLocal type.qualifiers base type.array d
    let c ← nameOnly d.line d.name
    emit (.«if» (negated c) [.«break»] [])

/-! ## Every kind of statement -/

mutual
def statement : Stmt → Check Unit
  | .empty => return
  | .declare d => declareHere d
  | .expression e => do let _ ← expression e
  | .block body => do
    let (_, code) ← collect (inScope (statements body))
    emit (.block code)
  | .«if» _ condition yes no => do
    let c ← decisionOf (← expression condition)
    let (_, first) ← collect (inScope (statement yes))
    let (_, second) ← match no with
      | some no => collect (inScope (statement no))
      | none => pure ((), [])
    emit (.«if» c.read first second)
  | .switch line selector body => do
    let s ← expression selector
    if s.type ≠ .scalar .i32 ∧ s.type ≠ .scalar .u32 then fail line "S0057" "switch needs an integer"
    let s ← settledIn s
    modify fun t => { t with switches := t.switches + 1 }
    let groups ← inScope (caseGroups line s.type body (some []))
    modify fun t => { t with switches := t.switches - 1 }
    let labels := groups.flatMap (·.1)
    if labels.eraseDups.length ≠ labels.length then fail line "S0057" "two labels of a switch are one value"
    if groups.getLast?.any (·.2.isEmpty) then fail line "G0001" "the last label of a `switch` has no statement"
    -- A label can come behind the declaration of a variable of the same scope.
    let declared := groups.flatMap fun (_, body) => body.filterMap fun | .declare n t _ => some (n, t) | _ => none
    for (n, t) in declared do emit (.declare n t none)
    emit (.switch s.read ((withFallThrough groups).map fun (labels, body) => .mk labels body))
  | .case line _ => fail line "G0001" "a label outside of a switch"
  | .«while» line condition body => do
    if ← isOld then fail line "G0001" "GLSL ES 1.00 in WebGL has no while"
    let (_, code) ← collect (inScope do
      loopCondition condition
      -- The braces of a loop's body make no scope of their own (§4.2.2).
      inLoop (match body with | .block own => statements own | other => statement other))
    emit (.loop code [] none)
  | .doWhile line body condition => do
    if ← isOld then fail line "G0001" "GLSL ES 1.00 in WebGL has no do"
    let (_, code) ← collect (inScope (inLoop (match body with | .block own => statements own | other => statement other)))
    let (c, last) ← collect (do decisionOf (← expression condition))
    emit (.loop code last (some (negated c)))
  | .«for» line first condition next body => do
    let (_, code) ← collect (inScope do
      if ← isOld then
        let index ← loopIndexOf line first
        checkLoopCondition line index condition
        let (_, code) ← collect (do
          if let some c := condition then loopCondition c
          inLoop (match body with | .block own => statements own | other => statement other))
        let (_, last) ← collect (loopStep line index next)
        emit (.loop code last none)
      else
        statement first
        let (_, code) ← collect (do
          -- What the condition declares is there until the body ends, and the expression behind it doesn't see it.
          if let some c := condition then loopCondition c
          inLoop (match body with | .block own => statements own | other => statement other))
        let (_, last) ← collect (do if let some e := next then let _ ← expression e)
        emit (.loop code last none))
    emit (.block code)
  | .«continue» line => do
    if (← get).loops = 0 then fail line "G0001" "continue outside of a loop"
    emit .«continue»
  | .«break» line => do
    if (← get).loops = 0 ∧ (← get).switches = 0 then fail line "G0001" "break outside of a loop and of a switch"
    emit .«break»
  | .«return» line e => do
    let some f := (← get).current | fail line "G0001" "return outside of a function"
    modify fun s => { s with hasReturn := true }
    match e with
    | none =>
      if f.returns ≠ .void then fail line "S0038" s!"{f.name} has to return something"
      emit (.«return» none)
    | some e =>
      if f.returns = .void then fail line "S0039" s!"{f.name} returns nothing"
      let e ← expression e
      checkOperand e
      if e.type ≠ f.returns then fail line "S0001" s!"{← nameOf e.type} is returned for {← nameOf f.returns}"
      emit (.«return» (some (← rounded { e with precision := f.precision }).read))
  -- Nothing that an invocation does behind this is seen, but the derivatives of its neighbors go by it, so it goes on. In a loop it might never end.
  | .discard line => do
    if !(← isFragment) then fail line "G0001" "discard is for fragment shaders"
    emit .discard
    let s ← get
    if s.loops > 0 then if let some f := s.current then
      let v ← zeroNow f.returns
      emit (.«return» (if f.returns = .void then none else some (.constant f.returns.lowered v)))

def statements : List Stmt → Check Unit
  | [] => return
  | s :: rest => do
    statement s
    statements rest

/-- The statements of a switch by their labels. `waiting` has the labels that stand in front, and none behind a statement: what comes there in front of the next label has no label of its own. -/
def caseGroups (line : Nat) (t : GlslType) : List Stmt → (waiting : Option (List (Option Int))) → Check (List Group)
  | [], waiting => return match waiting with
    | none | some [] => []
    | some labels => [(labels, [])]
  | .case at_ label :: rest, waiting => do
    let value ← match label with
      | none => pure none
      | some e => do
        let (e, _) ← collect (expression e)
        if e.type ≠ t then fail at_ "S0057" "a label with another type than the value of its switch"
        match e.integer? with
        | some n => pure (some n)
        | none => fail at_ "S0015" "a label that is no constant"
    caseGroups line t rest (some (waiting.getD [] ++ [value]))
  | s :: rest, waiting => do
    if waiting = some [] then fail line "G0001" "a statement in front of the first label of a switch"
    let own := waiting.getD []
    let (_, code) ← collect (statement s)
    match ← caseGroups line t rest none with
    | (labels, body) :: others => if labels.isEmpty then return (own, code ++ body) :: others else return (own, code) :: (labels, body) :: others
    | [] => return [(own, code)]
end

end Shaders.Glsl
