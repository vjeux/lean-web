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
def behind? (pre : String) (text : String) : Option (List Char) := if text.startsWith pre then some (text.toList.drop pre.length) else none

/-- `Tmemarg_`: an offset and an alignment, each of which can be left out. -/
def memarg (natural : Nat) (nodes : List Node) : P (MemArg × List Node) := do
  let (offset, rest) ← match nodes with
    | .atom ⟨text, .word, source⟩ :: rest => match behind? "offset=" text with
      | some digits => match unsigned? 64 digits with
        | some (some n) => pure (n, rest)
        | some none => fail (.indexRange 64) source
        | none => fail (misplaced text) source
      | none => pure (0, nodes)
    | _ => pure (0, nodes)
  let (align, rest) ← match rest with
    | .atom ⟨text, .word, source⟩ :: more => match behind? "align=" text with
      | some digits => match unsigned? 64 digits with
        | some (some n) => if n ≠ 0 ∧ 2 ^ n.toNat.log2 = n.toNat then pure (n.toNat.log2, more) else fail .alignment source
        | some none => fail (.indexRange 64) source
        | none => fail (misplaced text) source
      | none => pure (natural.log2, rest)
    | _ => pure (natural.log2, rest)
  pure (⟨BitVec.ofNat 32 align, offset⟩, rest)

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
def lanes (bytes : List Char → Option (Option (List Byte))) (n : Nat) (nodes : List Node) : P (List (List Byte) × List Node) := do
  let there := nodes.takeWhile fun node => isLiteral [node]
  if there.length ≠ n then fail .laneLiterals ((nodes.head?.map Node.source).getD [])
  pure (← there.mapM fun node => do pure (← literal bytes [node]).1, nodes.drop n)

/-- `Ti16`, the lanes of `i16x8`. -/
def i16? (text : List Char) : Option (Option U16) := integer? 16 text

/-- The vector with these bytes, which are as many as it has. -/
def vectorOf (bytes : List Byte) : Option I128 := Spec.inv_ibytes_ 128 bytes

/-- `v128.const` -/
def vector (nodes : List Node) : P (Instr × List Node) := do
  let ints (N : Nat) (text : List Char) := (integer? N text).map (·.bind (Spec.ibytes_ N))
  let floats (N : Nat) (text : List Char) := (float? N text).map (·.bind (Spec.fbytes_ N))
  let (n, read, rest) ← match nodes with
    | .atom ⟨"i8x16", .word, _⟩ :: rest => pure (16, ints 8, rest)
    | .atom ⟨"i16x8", .word, _⟩ :: rest => pure (8, fun text => (i16? text).map (·.bind (Spec.ibytes_ 16)), rest)
    | .atom ⟨"i32x4", .word, _⟩ :: rest => pure (4, ints 32, rest)
    | .atom ⟨"i64x2", .word, _⟩ :: rest => pure (2, ints 64, rest)
    | .atom ⟨"f32x4", .word, _⟩ :: rest => pure (4, floats 32, rest)
    | .atom ⟨"f64x2", .word, _⟩ :: rest => pure (2, floats 64, rest)
    | nodes => unexpected nodes
  let (bytes, rest') ← lanes read n rest
  match vectorOf (Spec.concat_ bytes) with
  | some c => pure (.VCONST .V128 c, rest')
  | none => unexpected rest

/-- The lanes of `i8x16.shuffle`. -/
def shuffleLanes : (n : Nat) → (acc : List LaneIdx) → List Node → P (List LaneIdx × List Node)
  | 0, acc, nodes => pure (acc.reverse, nodes)
  | n + 1, acc, nodes => if isLiteral nodes then do let (i, rest) ← natural 8 nodes; shuffleLanes n (i :: acc) rest else fail .laneIndices ((nodes.head?.map Node.source).getD [])

/-- The labels of `br_table`, of which there is at least one. -/
def labelList (I : Around) : (fuel : Nat) → (acc : List Idx) → List Node → P (List Idx × List Node)
  | 0, acc, nodes => pure (acc, nodes)
  | n + 1, acc, nodes => if isIndex nodes then do let (l, rest) ← I.index .labelidx nodes; labelList I n (l :: acc) rest else pure (acc, nodes)

/-- A plain instruction, whose keyword is `word`. -/
def plain (I : Around) (word : String) (source : List Char) (nodes : List Node) : P (Instr × List Node) := do
  match rowOf[word]? with
  | some row => match row with
    | .alone i => pure (i, nodes)
    | .index s f => do
      let (x, rest) ← if s = .tableidx ∨ s = .memidx then I.orZero s nodes else I.index s nodes
      pure (f x, rest)
    | .indices s_1 s_2 f => do
      -- `table.copy` and `memory.copy` have both indices or none, `table.init` and `memory.init` can leave out the first one.
      if s_1 = .tableidx ∨ s_1 = .memidx then
        if ¬isIndex nodes ∧ s_2 = s_1 then pure (f 0 0, nodes)
        else if s_2 ≠ s_1 ∧ ¬isIndex (nodes.drop 1) then do let (y, rest) ← I.index s_2 nodes; pure (f 0 y, rest)
        else do let (x, rest) ← I.index s_1 nodes; let (y, rest) ← I.index s_2 rest; pure (f x y, rest)
      else do let (x, rest) ← I.index s_1 nodes; let (y, rest) ← I.index s_2 rest; pure (f x y, rest)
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
      -- One number alone is the lane.
      let (x, rest) ← if isIndex nodes ∧ (isIndex (nodes.drop 1) ∨ isPlace (nodes.drop 1)) then I.index .memidx nodes else pure (0, nodes)
      let (ao, rest) ← memarg k rest
      let (i, rest) ← natural 8 rest
      pure (f x ao i, rest)
  | none => match word with
    | "select" => do
      let (results, rest) ← groups "result" (valtype I.scope) nodes.length [] nodes
      if results.any (·.2.isSome) then unexpected nodes
      pure (.SELECT (if (group? "result" nodes).isSome then some (results.map (·.1)) else none), rest)
    | "br_table" => do
      let (ls, rest) ← labelList I nodes.length [] nodes
      match ls with
      | [] => unexpected nodes
      | l :: ls => pure (.BR_TABLE ls.reverse l, rest)
    | "br_on_cast" => cast .BR_ON_CAST
    | "br_on_cast_fail" => cast .BR_ON_CAST_FAIL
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
      if h : Instr.VSHUFFLE_ok ⟨.X .I8 ⟨16, by decide⟩ (by decide), by decide⟩ is then pure (.VSHUFFLE _ is h, rest) else fail .laneIndices source
    | _ => fail (misplaced word) source
where
  /-- Whether `offset=…` or `align=…` stands there. -/
  isPlace : List Node → Bool
    | .atom ⟨text, .word, _⟩ :: _ => text.startsWith "offset=" || text.startsWith "align="
    | _ => false
  cast (f : Idx → RefType → RefType → Instr) : P (Instr × List Node) := do
    let (l, rest) ← I.index .labelidx nodes
    let (rt_1, rest) ← reftype I.scope rest
    let (rt_2, rest) ← reftype I.scope rest
    pure (f l rt_1 rt_2, rest)

/-- The context in a block: its label comes first. A name that is there already means this block from now on. -/
def Around.inBlock (I : Around) (name : Option Name) : Around :=
  { I with labels := name :: if name.isSome then I.labels.map fun l => if l = name then none else l else I.labels }

/-- `Tcatch_`, as many as there are. -/
def catches (I : Around) : (fuel : Nat) → (acc : List Catch) → List Node → P (List Catch × List Node)
  | 0, acc, nodes => pure (acc.reverse, nodes)
  | n + 1, acc, nodes => match nodes with
    | .list _ (.atom ⟨"catch", .word, _⟩ :: inside) :: rest => do let (x, more) ← I.index .tagidx inside; let (l, more) ← I.index .labelidx more; done more; catches I n (.CATCH x l :: acc) rest
    | .list _ (.atom ⟨"catch_ref", .word, _⟩ :: inside) :: rest => do let (x, more) ← I.index .tagidx inside; let (l, more) ← I.index .labelidx more; done more; catches I n (.CATCH_REF x l :: acc) rest
    | .list _ (.atom ⟨"catch_all", .word, _⟩ :: inside) :: rest => do let (l, more) ← I.index .labelidx inside; done more; catches I n (.CATCH_ALL l :: acc) rest
    | .list _ (.atom ⟨"catch_all_ref", .word, _⟩ :: inside) :: rest => do let (l, more) ← I.index .labelidx inside; done more; catches I n (.CATCH_ALL_REF l :: acc) rest
    | nodes => pure (acc.reverse, nodes)

/-- A block that waits for its `end`. -/
structure Open where
  around : Around
  name : Option Name
  /-- The instructions before it, the last one first. -/
  before : List Instr := []
  /-- What the block is, with the instructions in it. -/
  close : List Instr → Instr
  /-- What it is once an `else` came, for an `if`. -/
  withElse : Option (List Instr → List Instr → Instr) := none
  /-- What it is with clauses behind these instructions, for a legacy `try` that can have more of them. -/
  withClauses : Option (List Instr → List Clause → Instr) := none
  /-- What it is with `delegate` behind them, for a legacy `try` without clauses. -/
  withDelegate : Option (List Instr → LabelIdx → Instr) := none

/-- The head of a block: its label and its type, and the clauses of a `try_table`. -/
def head (I : Around) (word : String) (nodes : List Node) : P (Open × List Node) := do
  let (name, rest) := id? nodes
  let (bt, rest) ← blocktype I.scope rest
  let block (close : List Instr → Instr) : Open := { around := I, name, close }
  match word with
  | "block" => pure (block (.BLOCK bt), rest)
  | "loop" => pure (block (.LOOP bt), rest)
  | "if" => pure ({ block (.IF_ELSE bt · []) with withElse := some (.IF_ELSE bt) }, rest)
  | "try" => pure ({ block (.TRY bt · []) with withClauses := some (.TRY bt), withDelegate := some (.TRY_DELEGATE bt) }, rest)
  | _ => do let (cs, rest) ← catches I rest.length [] rest; pure (block (.TRY_TABLE bt cs), rest)

/-- Whether a word begins a block. -/
def isBlockWord (word : String) : Bool := word == "block" || word == "loop" || word == "if" || word == "try_table" || word == "try"

/-- An identifier behind `end` or `else`, which has to be the label of the block. -/
def sameLabel (name : Option Name) (nodes : List Node) : P (List Node) :=
  match id? nodes with
  | (none, rest) => pure rest
  | (some x, rest) => if name = some x then pure rest else fail .mismatchingLabel ((nodes.head?.map Node.source).getD [])

/-- The label that can be repeated in front of an index. One identifier alone is the index. -/
def labelBeforeIndex (name : Option Name) (nodes : List Node) : P (List Node) := if isIndex (nodes.drop 1) then sameLabel name nodes else pure nodes

/-- What a reader leaves, without the types that it adds. Abbreviations are expanded "recursively and in order of appearance" (`text/conventions.rst`), and a folded instruction is one that begins at its bracket: once it is written out, its operands
stand before it, so the types that they insert come first. -/
def leftBy {α : Type} (p : P (α × List Node)) : P (List Node) := do
  let types ← get
  let (_, rest) ← p
  set types
  pure rest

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
    match t.kind with
    | .word =>
      if isBlockWord t.text then do
        let (b, rest) ← head I t.text rest
        instrs n (I.inBlock b.name) ({ b with before := acc } :: open_) [] rest
      else if t.text == "end" then match open_ with
        | [] => unexpected nodes
        | b :: open_ => do let rest ← sameLabel b.name rest; instrs n b.around open_ (b.close acc.reverse :: b.before) rest
      else if t.text == "else" then match open_ with
        | b :: open_ => match b.withElse with
          | some f => do let rest ← sameLabel b.name rest; instrs n I ({ b with close := f acc.reverse, withElse := none } :: open_) [] rest
          | none => unexpected nodes
        | [] => unexpected nodes
      else if t.text == "catch" || t.text == "catch_all" then match open_ with
        | b :: open_ => match b.withClauses with
          | some f =>
            if t.text == "catch" then do
              let rest ← labelBeforeIndex b.name rest
              let (x, rest) ← b.around.index .tagidx rest
              let more (is : List Instr) (cs : List Clause) : Instr := f acc.reverse (.CATCH x is :: cs)
              instrs n I ({ b with close := (more · []), withClauses := some more, withDelegate := none } :: open_) [] rest
            else do
              let rest ← sameLabel b.name rest
              instrs n I ({ b with close := fun is => f acc.reverse [.CATCH_ALL is], withClauses := none, withDelegate := none } :: open_) [] rest
          | none => unexpected nodes
        | [] => unexpected nodes
      else if t.text == "delegate" then match open_ with
        | b :: open_ => match b.withDelegate with
          | some f => do
            let rest ← labelBeforeIndex b.name rest
            let (l, rest) ← b.around.index .labelidx rest
            instrs n b.around open_ (f acc.reverse l :: b.before) rest
          | none => unexpected nodes
        | [] => unexpected nodes
      else do let (i, rest) ← plain I t.text t.source rest; instrs n I open_ (i :: acc) rest
    | _ => unexpected nodes
termination_by fuel

/-- `Tfoldedinstr_`: what is in the brackets comes before the instruction. -/
def folded (fuel : Nat) (I : Around) (source : List Char) (nodes : List Node) : P (List Instr) := do
  match fuel, nodes with
  | n + 1, .atom t :: rest =>
    match t.kind with
    | .word =>
      if t.text == "if" then do
        let behind ← leftBy (head I t.text rest)
        let (conditions, behind) ← foldedUpToThen n I [] behind
        let (b, _) ← head I t.text rest
        let inner := I.inBlock b.name
        match b.withElse, behind with
        | some f, .list _ (.atom ⟨"then", .word, _⟩ :: first) :: rest => do
          let first ← instrs n inner [] [] first
          match rest with
          | [] => pure (conditions ++ [f first []])
          | [.list _ (.atom ⟨"else", .word, _⟩ :: second)] => do let second ← instrs n inner [] [] second; pure (conditions ++ [f first second])
          | nodes => unexpected nodes
        | _, nodes => unexpected nodes
      else if isBlockWord t.text then do
        let (b, rest) ← head I t.text rest
        let inner := I.inBlock b.name
        match b.withClauses with
        | some f => match rest with
          | .list _ (.atom ⟨"do", .word, _⟩ :: inside) :: rest => do
            let body ← instrs n inner [] [] inside
            match b.withDelegate, rest with
            | some g, [.list _ (.atom ⟨"delegate", .word, _⟩ :: inside)] => do let (l, more) ← I.index .labelidx inside; done more; pure [g body l]
            | _, rest => do let cs ← foldedClauses n I inner [] rest; pure [f body cs]
          | nodes => unexpected nodes
        | none => do let body ← instrs n inner [] [] rest; pure [b.close body]
      else do
        let operands ← leftBy (plain I t.text t.source rest)
        let before ← instrs n I [] [] operands
        let (i, _) ← plain I t.text t.source rest
        pure (before ++ [i])
    | _ => unexpected nodes
  | _, .list inner _ :: _ => fail (.unexpectedToken "(") inner
  | _, _ => fail (.unexpectedToken ")") source
termination_by fuel

/-- The clauses of a folded `try`: `inner` has its label. -/
def foldedClauses (fuel : Nat) (I inner : Around) (acc : List Clause) (nodes : List Node) : P (List Clause) := do
  match fuel, nodes with
  | _, [] => pure acc.reverse
  | n + 1, .list _ (.atom ⟨"catch", .word, _⟩ :: inside) :: rest => do
    let (x, inside) ← I.index .tagidx inside
    let is ← instrs n inner [] [] inside
    foldedClauses n I inner (.CATCH x is :: acc) rest
  | n + 1, [.list _ (.atom ⟨"catch_all", .word, _⟩ :: inside)] => do let is ← instrs n inner [] [] inside; pure (.CATCH_ALL is :: acc).reverse
  | _, nodes => unexpected nodes
termination_by fuel

/-- The folded instructions in front of `(then …)`. -/
def foldedUpToThen (fuel : Nat) (I : Around) (acc : List Instr) (nodes : List Node) : P (List Instr × List Node) := do
  match fuel, nodes with
  | n + 1, .list source inside :: rest =>
    if (group? "then" nodes).isSome then pure (acc, nodes)
    else do let more ← folded n I source inside; foldedUpToThen n I (acc ++ more) rest
  | _, nodes => pure (acc, nodes)
termination_by fuel
end

mutual
/-- How many nodes there are, those in brackets with them: no reader takes more steps. -/
def Node.count : Node → Nat
  | .atom _ => 1
  | .list _ nodes => 1 + Node.countAll nodes
def Node.countAll : List Node → Nat
  | [] => 1
  | n :: ns => Node.count n + Node.countAll ns
end

/-- `Texpr_` -/
def expr (I : Around) (nodes : List Node) : P Expr := instrs (2 * Node.countAll nodes + 2) I [] [] nodes

/-- One folded instruction. -/
def oneFolded (I : Around) (nodes : List Node) : P (Expr × List Node) :=
  match nodes with
  | .list source inside :: rest => do let is ← folded (2 * Node.countAll inside + 2) I source inside; pure (is, rest)
  | nodes => unexpected nodes

end Wasm.Text
