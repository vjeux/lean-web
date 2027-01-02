import Std.Data.HashMap
import Wasm.Gen.Keywords
import Wasm.Text.Nodes

/-!
# The instructions of a text

`Tinstrs_`, with folded instructions and others mixed as they come. A block that ends with `end` is a frame in a list, so a function can have as many of them in a row as it likes; what
is in brackets is read by a call (spec 016 FR2).
-/

namespace Wasm.Text

/-- The rows of the plain instructions by their keywords. -/
def rowOf : Std.HashMap String Row := Std.HashMap.ofList plainRows

/-- What an instruction reads its indices in. -/
structure Around where
  scope : Scope
  locals : List (Option Name)
  labels : List (Option Name)

def Around.index (I : Around) : Space → List Node → P (Idx × List Node) := I.scope.index I.locals I.labels

/-- An index that can be left out, and is 0 then. -/
def Around.orZero (I : Around) (s : Space) (nodes : List Node) : P (Idx × List Node) :=
  if isIndex nodes then I.index s nodes else pure (0, nodes)

/-- What is behind a prefix that is part of a keyword, as in `offset=8`. -/
def behind? (pre : String) (text : String) : Option (List Char) := if pre.toList <+: text.toList then some (text.toList.drop pre.toList.length) else none

/-- `Toffset`, which is 0 where it is left out. -/
def offsetOf (nodes : List Node) : P (U64 × List Node) :=
  match nodes with
  | .atom ⟨text, .word, source⟩ :: rest => match behind? "offset=" text with
    | some digits => match unsigned? 64 digits with
      | some (some n) => pure (n, rest)
      | some none => fail (.indexRange 64) source
      | none => fail (misplaced text) source
    | none => pure (0, nodes)
  | _ => pure (0, nodes)

/-- `Talign_`: of which power of 2 it is. Where it is left out, it is as large as the access. -/
def alignOf (natural : Nat) (nodes : List Node) : P (Nat × List Node) :=
  match nodes with
  | .atom ⟨text, .word, source⟩ :: rest => match behind? "align=" text with
    | some digits => match unsigned? 64 digits with
      | some (some n) => if n ≠ 0 ∧ 2 ^ n.toNat.log2 = n.toNat then pure (n.toNat.log2, rest) else fail .alignment source
      | some none => fail (.indexRange 64) source
      | none => fail (misplaced text) source
    | none => pure (natural.log2, nodes)
  | _ => pure (natural.log2, nodes)

/-- `Tmemarg_` -/
def memarg (natural : Nat) (nodes : List Node) : P (MemArg × List Node) := do
  let (offset, rest) ← offsetOf nodes
  let (align, rest) ← alignOf natural rest
  pure (⟨BitVec.ofNat 32 align, offset⟩, rest)

/-- Whether a word with this prefix stands there. -/
def placeOf (pre : String) : List Node → Bool
  | .atom ⟨text, .word, _⟩ :: _ => (behind? pre text).isSome
  | _ => false

/-- Whether `offset=…` or `align=…` stands there. -/
def isPlace (nodes : List Node) : Bool := placeOf "offset=" nodes || placeOf "align=" nodes

/-- Whether a number stands there, of any type. -/
def isLiteral : List Node → Bool
  | .atom ⟨text, .word, _⟩ :: _ => isNumber text.toList
  | _ => false

/-- A number of a type. -/
def literal {α : Type} (read : List Char → Option (Option α)) (nodes : List Node) : P (α × List Node) :=
  match nodes with
  | .atom ⟨text, .word, source⟩ :: rest => match read text.toList with
    | some (some c) => pure (c, rest)
    | some none => fail .constantRange source
    | none => fail (misplaced text) source
  | nodes => unexpected nodes

/-- Exactly `n` numbers of a type, with the bytes of each. -/
def lanes (bytes : List Char → Option (Option (List Byte))) (n : Nat) (nodes : List Node) : P (List (List Byte) × List Node) :=
  let there := nodes.takeWhile fun node => isLiteral [node]
  if there.length = n then do let all ← there.mapM fun node => do { let (b, _) ← literal bytes [node]; pure b }; pure (all, nodes.drop n)
  else fail .laneLiterals ((nodes.head?.map Node.source).getD [])

/-- The bytes of an integer, and of a floating-point number. -/
def integerBytes? (N : Nat) (text : List Char) : Option (Option (List Byte)) := (integer? N text).map (·.bind (Spec.ibytes_ N))
def floatBytes? (N : Nat) (text : List Char) : Option (Option (List Byte)) := (float? N text).map (·.bind (Spec.fbytes_ N))

/-- How many lanes a vector of this shape has, and what reads one of them. -/
def lanesOf? : String → Option (Nat × (List Char → Option (Option (List Byte))))
  | "i8x16" => some (16, integerBytes? 8)
  | "i16x8" => some (8, integerBytes? 16)
  | "i32x4" => some (4, integerBytes? 32)
  | "i64x2" => some (2, integerBytes? 64)
  | "f32x4" => some (4, floatBytes? 32)
  | "f64x2" => some (2, floatBytes? 64)
  | _ => none

/-- The vector with these bytes, which are as many as it has. -/
def vectorOf (bytes : List Byte) : Option I128 := Spec.inv_ibytes_ 128 bytes

/-- `v128.const`, whose bytes are those of its lanes. -/
def vector (nodes : List Node) : P (Instr × List Node) :=
  match nodes with
  | .atom ⟨text, .word, _⟩ :: rest => match lanesOf? text with
    | some (n, read) => do
      let (bytes, rest') ← lanes read n rest
      match vectorOf (Spec.concat_ bytes) with
      | some c => pure (.VCONST .V128 c, rest')
      | none => unexpected rest
    | none => unexpected nodes
  | _ => unexpected nodes

/-- The lanes of `i8x16.shuffle`. -/
def shuffleLanes : (n : Nat) → (acc : List LaneIdx) → List Node → P (List LaneIdx × List Node)
  | 0, acc, nodes => pure (acc.reverse, nodes)
  | n + 1, acc, nodes => if isLiteral nodes then do let (i, rest) ← natural 8 nodes; shuffleLanes n (i :: acc) rest else fail .laneIndices ((nodes.head?.map Node.source).getD [])

/-- The labels of `br_table`, of which there is at least one. -/
def labelList (I : Around) : (fuel : Nat) → (acc : List Idx) → List Node → P (List Idx × List Node)
  | 0, acc, nodes => pure (acc, nodes)
  | n + 1, acc, nodes => if isIndex nodes then do let (l, rest) ← I.index .labelidx nodes; labelList I n (l :: acc) rest else pure (acc, nodes)

/-- An index that can be left out where it counts tables or memories. -/
def Around.operand (I : Around) (s : Space) (nodes : List Node) : P (Idx × List Node) := if s.isOptional then I.orZero s nodes else I.index s nodes

/-- The memory in front of a place in it and of a lane. One number alone is the lane. -/
def Around.memoryBeforeLane (I : Around) (nodes : List Node) : P (Idx × List Node) :=
  if isIndex nodes = true ∧ (isIndex (nodes.drop 1) = true ∨ isPlace (nodes.drop 1) = true) then I.index .memidx nodes else pure (0, nodes)

/-- Two indices. -/
def Around.both (I : Around) (s_1 s_2 : Space) (f : Idx → Idx → Instr) (nodes : List Node) : P (Instr × List Node) := do
  let (x, rest) ← I.index s_1 nodes
  let (y, rest) ← I.index s_2 rest
  pure (f x y, rest)

/-- What stands behind a keyword with this row. -/
def byRow (I : Around) (nodes : List Node) : Row → P (Instr × List Node)
  | .alone i => pure (i, nodes)
  | .index s f => do let (x, rest) ← I.operand s nodes; pure (f x, rest)
  | .indices s_1 s_2 f =>
    -- `table.copy` and `memory.copy` have both indices or none, `table.init` and `memory.init` can leave out the first one.
    if s_1.isOptional ∧ s_2 = s_1 ∧ isIndex nodes = false then pure (f 0 0, nodes)
    else if s_1.isOptional ∧ s_2 ≠ s_1 ∧ isIndex (nodes.drop 1) = false then do let (y, rest) ← I.index s_2 nodes; pure (f 0 y, rest)
    else I.both s_1 s_2 f nodes
  | .field f => do
    let (x, rest) ← I.index .typeidx nodes
    let (i, rest) ← index "field" ((I.scope.fields[x.toNat]?).getD []) rest
    pure (f x i, rest)
  | .lane f => do let (i, rest) ← natural 8 nodes; pure (f i, rest)
  | .memory k f => do
    let (x, rest) ← I.orZero .memidx nodes
    let (ao, rest) ← memarg k rest
    pure (f x ao, rest)
  | .memoryLane k f => do
    let (x, rest) ← I.memoryBeforeLane nodes
    let (ao, rest) ← memarg k rest
    let (i, rest) ← natural 8 rest
    pure (f x ao i, rest)

/-- A label and two reference types. -/
def Around.cast (I : Around) (f : Idx → RefType → RefType → Instr) (nodes : List Node) : P (Instr × List Node) := do
  let (l, rest) ← I.index .labelidx nodes
  let (rt_1, rest) ← reftype I.scope rest
  let (rt_2, rest) ← reftype I.scope rest
  pure (f l rt_1 rt_2, rest)

/-- The instructions whose operands no other has. -/
def byHand (I : Around) (word : String) (source : List Char) (nodes : List Node) : P (Instr × List Node) := do
  match word with
  | "select" => do
    let (results, rest) ← groups "result" (valtype I.scope) nodes.length [] nodes
    if results.any (·.2.isSome) then unexpected nodes
    else pure (.SELECT (if (group? "result" nodes).isSome then some (results.map (·.1)) else none), rest)
  | "br_table" => do
    let (ls, rest) ← labelList I (nodes.length + 1) [] nodes
    match ls with
    | [] => unexpected nodes
    | l :: ls => pure (.BR_TABLE ls.reverse l, rest)
  | "br_on_cast" => I.cast .BR_ON_CAST nodes
  | "br_on_cast_fail" => I.cast .BR_ON_CAST_FAIL nodes
  | "call_indirect" => do let (x, rest) ← I.orZero .tableidx nodes; let (y, rest) ← typeuseUnnamed I.scope rest; pure (.CALL_INDIRECT x (.IDX y), rest)
  | "return_call_indirect" => do let (x, rest) ← I.orZero .tableidx nodes; let (y, rest) ← typeuseUnnamed I.scope rest; pure (.RETURN_CALL_INDIRECT x (.IDX y), rest)
  | "ref.null" => do let (ht, rest) ← heaptype I.scope nodes; pure (.REF_NULL ht, rest)
  | "ref.test" => do let (rt, rest) ← reftype I.scope nodes; pure (.REF_TEST rt, rest)
  | "ref.cast" => do let (rt, rest) ← reftype I.scope nodes; pure (.REF_CAST rt, rest)
  | "array.new_fixed" => do let (x, rest) ← I.index .typeidx nodes; let (n, rest) ← natural 32 rest; pure (.ARRAY_NEW_FIXED x n, rest)
  | "i32.const" => do let (c, rest) ← literal (integer? 32) nodes; pure (.CONST .I32 c, rest)
  | "i64.const" => do let (c, rest) ← literal (integer? 64) nodes; pure (.CONST .I64 c, rest)
  | "f32.const" => do let (c, rest) ← literal (float? 32) nodes; pure (.CONST .F32 c, rest)
  | "f64.const" => do let (c, rest) ← literal (float? 64) nodes; pure (.CONST .F64 c, rest)
  | "v128.const" => vector nodes
  | "i8x16.shuffle" => do
    let (is, rest) ← shuffleLanes 16 [] nodes
    if isIndex rest then fail .laneIndices ((rest.head?.map Node.source).getD [])
    else if h : Instr.VSHUFFLE_ok ⟨.X .I8 ⟨16, by decide⟩ (by decide), by decide⟩ is then pure (.VSHUFFLE _ is h, rest) else fail .laneIndices source
  | _ => fail (misplaced word) source

/-- A plain instruction, whose keyword is `word`. -/
def plain (I : Around) (word : String) (source : List Char) (nodes : List Node) : P (Instr × List Node) :=
  match rowOf[word]? with
  | some row => byRow I nodes row
  | none => byHand I word source nodes

/-- `Tlabel_`: the context in a block. Its label comes first, and a name that is there already means this block from now on. Where the name stands has to be an index. -/
def label (I : Around) (nodes : List Node) : P (Option Name × Around × List Node) :=
  match id? nodes with
  | (none, rest) => pure (none, { I with labels := none :: I.labels }, rest)
  | (some x, rest) => match I.labels.findIdx? (· == some x) with
    | none => pure (some x, { I with labels := some x :: I.labels }, rest)
    | some i => if i < 2 ^ 32 then pure (some x, { I with labels := some x :: I.labels.set i none }, rest) else fail (.indexRange 32) ((nodes.head?.map Node.source).getD [])

/-- Whether a word begins a clause of a `try_table`. -/
def isCatchWord (word : String) : Bool := word == "catch" || word == "catch_ref" || word == "catch_all" || word == "catch_all_ref"

/-- `Tcatch_`, behind its word. -/
def catchOf (I : Around) (word : String) (inside : List Node) : P Catch :=
  if word = "catch" ∨ word = "catch_ref" then do
    let (x, more) ← I.index .tagidx inside
    let (l, more) ← I.index .labelidx more
    done more
    pure (if word = "catch" then .CATCH x l else .CATCH_REF x l)
  else do
    let (l, more) ← I.index .labelidx inside
    done more
    pure (if word = "catch_all" then .CATCH_ALL l else .CATCH_ALL_REF l)

/-- `Tcatch_`, as many as there are. -/
def catches (I : Around) : (fuel : Nat) → (acc : List Catch) → List Node → P (List Catch × List Node)
  | 0, acc, nodes => pure (acc.reverse, nodes)
  | n + 1, acc, nodes => match nodes with
    | .list _ (.atom t :: inside) :: rest => if isCatchWord t.text then do let c ← catchOf I t.text inside; catches I n (c :: acc) rest else pure (acc.reverse, nodes)
    | nodes => pure (acc.reverse, nodes)

/-- Whether a token is a keyword, a number or a reserved word. -/
def Token.isWord (t : Token) : Bool := match t.kind with | .word => true | _ => false

/-- What a block that waits for its `end` is, as far as it is read. -/
inductive Form where
  /-- Nothing but `end` can follow: a `block`, a `loop`, a `try_table`, and what stands behind `else` and `catch_all`. -/
  | last (close : List Instr → Instr)
  /-- An `if` in front of its `else`. -/
  | first (bt : BlockType)
  /-- A legacy `try` in front of its clauses. -/
  | tried (bt : BlockType)
  /-- The clause of a legacy `try` for this tag, with what it tries and the clauses before, the last one first. -/
  | caught (bt : BlockType) (body : List Instr) (before : List Clause) (x : TagIdx)

namespace Form

/-- What `end` makes of it, with the instructions in front of it. -/
def close (is : List Instr) : Form → Instr
  | .last f => f is
  | .first bt => .IF_ELSE bt is []
  | .tried bt => .TRY bt is []
  | .caught bt body before x => .TRY bt body (.CATCH x is :: before).reverse

/-- What `else` makes of it. -/
def withElse (is : List Instr) : Form → Option Form
  | .first bt => some (.last (.IF_ELSE bt is))
  | _ => none

/-- What `catch` makes of it, for a tag. -/
def withCatch (is : List Instr) : Form → Option (TagIdx → Form)
  | .tried bt => some (.caught bt is [])
  | .caught bt body before y => some (.caught bt body (.CATCH y is :: before))
  | _ => none

/-- What `catch_all` makes of it. -/
def withCatchAll (is : List Instr) : Form → Option Form
  | .tried bt => some (.last fun js => .TRY bt is [.CATCH_ALL js])
  | .caught bt body before y => some (.last fun js => .TRY bt body (.CATCH_ALL js :: .CATCH y is :: before).reverse)
  | _ => none

/-- What `delegate` makes of it, for a label. -/
def withDelegate (is : List Instr) : Form → Option (LabelIdx → Instr)
  | .tried bt => some (.TRY_DELEGATE bt is)
  | _ => none

end Form

/-- A block that waits for its `end`. -/
structure Open where
  around : Around
  name : Option Name
  /-- The instructions before it, the last one first. -/
  before : List Instr
  form : Form

/-- The head of a block behind its label: its type, and the clauses of a `try_table`. -/
def head (I : Around) (word : String) (nodes : List Node) : P (Form × List Node) := do
  let (bt, rest) ← blocktype I.scope nodes
  match word with
  | "block" => pure (.last (.BLOCK bt), rest)
  | "loop" => pure (.last (.LOOP bt), rest)
  | "if" => pure (.first bt, rest)
  | "try" => pure (.tried bt, rest)
  | _ => do let (cs, rest) ← catches I rest.length [] rest; pure (.last (.TRY_TABLE bt cs), rest)

/-- Whether a word begins a block. -/
def isBlockWord (word : String) : Bool := word == "block" || word == "loop" || word == "if" || word == "try_table" || word == "try"

/-- An identifier behind `end` or `else`, which has to be the label of the block. -/
def sameLabel (name : Option Name) (nodes : List Node) : P (List Node) :=
  match id? nodes with
  | (none, rest) => pure rest
  | (some x, rest) => if name = some x then pure rest else fail .mismatchingLabel ((nodes.head?.map Node.source).getD [])

/-- The label that can be repeated in front of an index. One identifier alone is the index. -/
def labelBeforeIndex (name : Option Name) (nodes : List Node) : P (List Node) := if isIndex (nodes.drop 1) then sameLabel name nodes else pure nodes

mutual
/-- Instructions up to the end of the nodes. `acc` has those that are read, the last one first. -/
def instrs (fuel : Nat) (I : Around) (open_ : List Open) (acc : List Instr) (nodes : List Node) : P (List Instr) := do
  match fuel, nodes with
  | _, [] => match open_ with
    | [] => pure acc.reverse
    | _ => fail (.unexpectedToken "") []
  | 0, _ => unexpected nodes
  | n + 1, .list source inside :: rest => do
    let more ← folded n I source inside
    instrs n I open_ (more.reverseAux acc) rest
  | n + 1, .atom t :: rest =>
    if t.isWord = false then unexpected nodes
    else if isBlockWord t.text then do
      let (name, inner, more) ← label I rest
      let (form, more) ← head I t.text more
      instrs n inner (⟨I, name, acc, form⟩ :: open_) [] more
    else match t.text, open_ with
      | "end", b :: open_ => do
        let rest ← sameLabel b.name rest
        instrs n b.around open_ (b.form.close acc.reverse :: b.before) rest
      | "else", b :: open_ => match b.form.withElse acc.reverse with
        | some form => do let rest ← sameLabel b.name rest; instrs n I ({ b with form } :: open_) [] rest
        | none => unexpected nodes
      | "catch", b :: open_ => match b.form.withCatch acc.reverse with
        | some form => do
          let rest ← labelBeforeIndex b.name rest
          let (x, rest) ← b.around.index .tagidx rest
          instrs n I ({ b with form := form x } :: open_) [] rest
        | none => unexpected nodes
      | "catch_all", b :: open_ => match b.form.withCatchAll acc.reverse with
        | some form => do let rest ← sameLabel b.name rest; instrs n I ({ b with form } :: open_) [] rest
        | none => unexpected nodes
      | "delegate", b :: open_ => match b.form.withDelegate acc.reverse with
        | some f => do
          let rest ← labelBeforeIndex b.name rest
          let (l, rest) ← b.around.index .labelidx rest
          instrs n b.around open_ (f l :: b.before) rest
        | none => unexpected nodes
      | _, _ => do let (i, rest) ← plain I t.text t.source rest; instrs n I open_ (i :: acc) rest
termination_by structural fuel

/-- `Tfoldedinstr_`: what is in the brackets comes before the instruction. -/
def folded (fuel : Nat) (I : Around) (source : List Char) (nodes : List Node) : P (List Instr) := do
  match fuel, nodes with
  | n + 1, .atom t :: rest =>
    if t.isWord = false then unexpected nodes
    else if t.text = "if" then do
      let (_, inner, behind) ← label I rest
      let (bt, behind) ← blocktype I.scope behind
      let (conditions, behind) ← foldedUpToThen n I [] behind
      match group? "then" behind with
      | none => unexpected behind
      | some (inside, rest') => do
        let first ← instrs n inner [] [] inside
        match group? "else" rest' with
        | none => do done rest'; pure (conditions ++ [.IF_ELSE bt first []])
        | some (inside, rest') => do
          let second ← instrs n inner [] [] inside
          done rest'; pure (conditions ++ [.IF_ELSE bt first second])
    else if t.text = "try" then do
      let (_, inner, behind) ← label I rest
      let (bt, behind) ← blocktype I.scope behind
      match group? "do" behind with
      | none => unexpected behind
      | some (inside, rest') => do
        let body ← instrs n inner [] [] inside
        match group? "delegate" rest' with
        | some (inside, rest') => do let (l, more) ← I.index .labelidx inside; done more; done rest'; pure [.TRY_DELEGATE bt body l]
        | none => do let cs ← foldedClauses n I inner [] rest'; pure [.TRY bt body cs]
    else if isBlockWord t.text then do
      let (_, inner, behind) ← label I rest
      let (form, behind) ← head I t.text behind
      let body ← instrs n inner [] [] behind
      pure [form.close body]
    else do
      let (i, operands) ← plain I t.text t.source rest
      let before ← instrs n I [] [] operands
      pure (before ++ [i])
  | _, .list inner _ :: _ => fail (.unexpectedToken "(") inner
  | _, _ => fail (.unexpectedToken ")") source
termination_by structural fuel

/-- The clauses of a folded `try`: `inner` has its label. -/
def foldedClauses (fuel : Nat) (I inner : Around) (acc : List Clause) (nodes : List Node) : P (List Clause) := do
  match fuel, nodes with
  | _, [] => pure acc.reverse
  | 0, _ => unexpected nodes
  | n + 1, _ => match group? "catch" nodes with
    | some (inside, rest) => do
      let (x, inside) ← I.index .tagidx inside
      let is ← instrs n inner [] [] inside
      foldedClauses n I inner (.CATCH x is :: acc) rest
    | none => match group? "catch_all" nodes with
      | some (inside, rest) => do let is ← instrs n inner [] [] inside; done rest; pure (.CATCH_ALL is :: acc).reverse
      | none => unexpected nodes
termination_by structural fuel

/-- The folded instructions in front of `(then …)`. -/
def foldedUpToThen (fuel : Nat) (I : Around) (acc : List Instr) (nodes : List Node) : P (List Instr × List Node) := do
  match fuel, nodes with
  | 0, .list _ _ :: _ => if (group? "then" nodes).isSome then pure (acc, nodes) else unexpected nodes
  | n + 1, .list source inside :: rest =>
    if (group? "then" nodes).isSome then pure (acc, nodes)
    else do let more ← folded n I source inside; foldedUpToThen n I (acc ++ more) rest
  | _, nodes => pure (acc, nodes)
termination_by structural fuel
end

mutual
/-- How many words and brackets there are: no reader takes more steps. -/
def Node.size : Node → Nat
  | .atom _ => 1
  | .list _ nodes => 1 + sizes nodes
def sizes : List Node → Nat
  | [] => 0
  | n :: ns => n.size + sizes ns
end

/-- `Texpr_` -/
def expr (I : Around) (nodes : List Node) : P Expr := instrs (sizes nodes) I [] [] nodes

/-- One folded instruction. -/
def oneFolded (I : Around) (nodes : List Node) : P (Expr × List Node) :=
  match nodes with
  | .list source inside :: rest => do let is ← folded (sizes inside) I source inside; pure (is, rest)
  | nodes => unexpected nodes

end Wasm.Text
