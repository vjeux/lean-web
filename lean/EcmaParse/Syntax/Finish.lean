import EcmaParse.Syntax.Again
import EcmaParse.Syntax.Roles

/-!
# From the engine's trees to Parse Nodes

One pass over a parse tree gives its nodes their spans and numbers, marks strict mode code (§11.2.2),
attaches what cover grammars cover (§5.1.4) and puts a function declaration that stands where a statement
belongs in a block (§B.3.3). It goes along the tokens of the tree, so that a covered node is parsed again from
exactly the tokens that its node matched.
-/

namespace EcmaParse
open Ecma Ecma.Notation

mutual
/-- The number of tokens of a tree of the syntactic grammar. -/
def Raw.tokens : Raw → Nat
  | .absent => 0
  | .leaf _ _ _ => 1
  | .node alt _ ks => if Nat.beq alt 0 then 1 else Raw.tokensAll ks
/-- The number of tokens of a list of trees. -/
def Raw.tokensAll : List Raw → Nat
  | [] => 0
  | k :: ks => k.tokens + Raw.tokensAll ks
end

namespace Finish

/-! ## Strict mode code -/

/-- The alternative's nonterminal. -/
def lhs (alt : Name) : Name := ParseNode.lhs 8 alt

/-- The |StringLiteral| that an expression consists entirely of, as its code points: a chain of
productions with one symbol each, down to the token. -/
def stringLiteral? : Raw → Option (List Nat)
  | .node alt _ [k] =>
    if Nat.beq alt 0 then
      match k with
      | .node a _ _ => if Nat.beq (lhs a) n%"StringLiteral" then some (k.cps []) else none
      | _ => none
    else stringLiteral? k
  | _ => none

/-- “each |ExpressionStatement| in the sequence consists entirely of a |StringLiteral| token followed
by a semicolon” (§11.2.1): the text of that token, when a |StatementListItem| is one. -/
def directive? : Raw → Option (List Nat)
  | .node _ _ [k] => directive? k
  | .node alt _ [e, _] =>
    if Nat.beq (lhs alt) n%"ExpressionStatement" then stringLiteral? e else none
  | _ => none

/-- “either of the exact code point sequences `"use strict"` or `'use strict'`” (§11.2.1) -/
def isUseStrict (text : List Nat) : Bool :=
  decide (text = 0x22 :: useStrict ++ [0x22]) || decide (text = 0x27 :: useStrict ++ [0x27])
where
  useStrict : List Nat := [0x75, 0x73, 0x65, 0x20, 0x73, 0x74, 0x72, 0x69, 0x63, 0x74]

/-- The Directive Prologue of a |StatementList| (§11.2.1): whether the whole list is one, and whether
it contains a Use Strict Directive. -/
def prologue : Raw → Bool × Bool
  | .node _ _ [item] => one item (true, false)
  | .node _ _ [items, item] => one item (prologue items)
  | _ => (false, false)
where
  one (item : Raw) : Bool × Bool → Bool × Bool
    | (true, found) => match directive? item with
      | some text => (true, found || isUseStrict text)
      | none => (false, found)
    | r => r

/-- The nonterminals between the body of a script or function and its |StatementList|. -/
def bodyParts : List Name :=
  [n%"Script", n%"ScriptBody", n%"FunctionStatementList"] ++ Roles.bodies

mutual
/-- Does the code of a script or of a function's body begin with a Directive Prologue that contains a
Use Strict Directive? -/
def beginsStrict : Raw → Bool
  | .node alt args ks =>
    if Nat.beq (lhs alt) n%"StatementList" then (prologue (.node alt args ks)).2
    else if bodyParts.any (Nat.beq (lhs alt)) then beginsStrictAny ks
    else false
  | _ => false
/-- `beginsStrict` of one of a list. -/
def beginsStrictAny : List Raw → Bool
  | [] => false
  | k :: ks => beginsStrict k || beginsStrictAny ks
end

/-- Is the child of a function that is its body strict by itself? -/
def bodyStrict (body : Option Nat) (ks : List Raw) : Bool :=
  match body with
  | none => false
  | some i => match ks[i]? with
    | some k => beginsStrict k
    | none => false

/-- Is what an alternative with the role `r` matches strict mode code, inside strict mode code or not? -/
def outer (r : Role) (strict : Bool) : Bool := strict || r.isClass

/-- Is the function code in it strict, when its children are `ks`? -/
def inner (r : Role) (strict : Bool) (ks : List Raw) : Bool := outer r strict || bodyStrict r.body ks

/-- Is the next child strict, where `code` tells which of the children from there on are function code? -/
def kidStrict (outer inner : Bool) : (code : List Bool) → Bool
  | true :: _ => inner
  | _ => outer

/-- Is the source text with the parse tree `t` for `nt` strict mode code, inside strict mode code or not?
“Module code is always strict mode code.” (§11.2.2) -/
def sourceStrict (nt : Name) (strict : Bool) (t : Raw) : Bool :=
  strict || Nat.beq nt n%"Module" || beginsStrict t

/-! ## Covers -/

/-- Is the tree an instance of `nt`? “If |LeftHandSideExpression| is either an |ObjectLiteral| or an
|ArrayLiteral|” asks this of a chain of productions with one symbol each. -/
def isA (nt : Name) : Raw → Bool
  | .node alt _ [k] => if Nat.beq alt 0 then false else Nat.beq (lhs alt) nt || isA nt k
  | .node alt _ _ => Nat.beq (lhs alt) nt
  | _ => false

/-- The parameters of |N|, “set to the same values used when _P_ was originally parsed” (§5.1.4). -/
def coverMask (c : Cover) (args : Nat) : Nat := maskOf (isSet c.given args) c.params
where
  /-- The parameters that are set in `env`, as the bits of a number. -/
  maskOf (env : Name → Bool) : List Name → Nat
    | [] => 0
    | p :: ps => (if env p then 1 else 0) + 2 * maskOf env ps

/-- What the child number `i` has to cover, when it is the tree `t`: the rule, and the parameters of
|N|. -/
def need (c : Option Cover) (i : Nat) (t : Raw) : Option (Cover × Nat) :=
  match c, t with
  | some c, .node alt args _ =>
    if Nat.beq c.pos i && !Nat.beq alt 0 && (c.only.isEmpty || c.only.any (isA · t)) then
      some (c, coverMask c args)
    else none
  | _, _ => none

/-! ## The pass -/

/-- Where the pass is. -/
structure At where
  /-- The tokens that are left. -/
  ts : List Token
  /-- The source after the last token passed. -/
  rest : List Ch
  /-- Whether that is the start of a |Script| or |Module|. -/
  first : Bool
  /-- Where that token ended. -/
  pos : Nat
  /-- The next node's number. -/
  id : Nat

/-- Past one token. -/
def At.pass (a : At) : At :=
  match a.ts with
  | [] => a
  | k :: ts => { a with ts, rest := k.rest, first := false, pos := k.stop }

/-- Where a list of finished nodes starts, or `d` when none of them has any text. -/
def startOf (d : Nat) : List ParseNode → Nat
  | [] => d
  | k :: ks => if Nat.blt k.start k.stop then k.start else startOf d ks

/-- Where a list of finished nodes stops, or `d` when none of them has any text. -/
def stopOf (d : Nat) : List ParseNode → Nat
  | [] => d
  | k :: ks => stopOf (if Nat.blt k.start k.stop then k.stop else d) ks

mutual
/-- The Parse Node of a tree of the lexical grammar, numbered from `id`, and the next number. A node
without text is at `pos`. -/
def lexNode (strict : Bool) (pos : Nat) : Raw → (id : Nat) → ParseNode × Nat
  | .absent, id => (.absent, id)
  | .leaf s e _, id => (.term s e, id)
  | .node alt args ks, id =>
    if Nat.beq alt 0 then
      -- a run of code points is one terminal
      match lexNodes strict pos ks id with
      | (ns, id) => (.term (startOf pos ns) (stopOf pos ns), id)
    else
      match lexNodes strict pos ks (id + 1) with
      | (ns, id') => (.node id alt args strict (startOf pos ns) (stopOf pos ns) ns [], id')
/-- `lexNode` for a list of trees. -/
def lexNodes (strict : Bool) (pos : Nat) : List Raw → (id : Nat) → List ParseNode × Nat
  | [], id => ([], id)
  | k :: ks, id =>
    match lexNode strict pos k id with
    | (n, id) => match lexNodes strict pos ks id with
      | (ns, id) => (n :: ns, id)
end

/-! ### In a loop

A tree of the lexical grammar is as deep as its text is long: |HexDigits| has |HexDigits| in it. The code that runs keeps what it has to come back to in a list, and not on the stack (spec 011 FR17). And nothing else
has the tree, so each part of it goes when its Parse Node comes. -/

/-- The Parse Node of an alternative with its finished children. -/
def closed (strict : Bool) (pos id alt args : Nat) (ns : List ParseNode) : ParseNode :=
  if Nat.beq alt 0 then .term (startOf pos ns) (stopOf pos ns) else .node id alt args strict (startOf pos ns) (stopOf pos ns) ns []

/-- The nodes whose children are being finished, each with the trees that are left, the innermost first. Such a node has its number, its alternative, 0 for a run of code points, its parameters and the finished
children, the last one first: it takes as much as the Parse Node that it becomes, and its place in memory is free for that one then. -/
abbrev Unfinished := List (ParseNode × List Raw)

def opened (id alt args : Nat) (done : List ParseNode) : ParseNode := .node id alt args false 0 0 done []

/-- What is left to do in the nodes around. -/
noncomputable def leftIn : Unfinished → Nat
  | [] => 0
  | o :: os => 1 + 2 * sizeOf o.2 + leftIn os

/-- Finish the node with the number `own`, whose children `done` are finished and `left` are not, and then those that it is in, `around`; `id` is the next number. -/
def lexLoop (strict : Bool) (pos : Nat) (own alt args : Nat) (done : List ParseNode) (left : List Raw) (id : Nat) (around : Unfinished) : ParseNode × Nat :=
  match left with
  | [] => match around with
    | [] => (closed strict pos own alt args done.reverse, id)
    | (.node own' alt' args' _ _ _ done' _, left) :: around => lexLoop strict pos own' alt' args' (closed strict pos own alt args done.reverse :: done') left id around
    -- `opened` gives a node
    | _ :: _ => (closed strict pos own alt args done.reverse, id)
  | .absent :: ks => lexLoop strict pos own alt args (.absent :: done) ks id around
  | .leaf s e _ :: ks => lexLoop strict pos own alt args (.term s e :: done) ks id around
  | .node a p ms :: ks => lexLoop strict pos id a p [] ms (if Nat.beq a 0 then id else id + 1) ((opened own alt args done, ks) :: around)
termination_by 2 * sizeOf left + leftIn around
decreasing_by all_goals simp only [leftIn, List.cons.sizeOf_spec, List.nil.sizeOf_spec, Raw.node.sizeOf_spec]; omega

/-- What comes after a finished node. -/
def lexOn (strict : Bool) (pos : Nat) (n : ParseNode) (id : Nat) : Unfinished → ParseNode × Nat
  | (.node own alt args _ _ _ done _, left) :: around => lexLoop strict pos own alt args (n :: done) left id around
  | _ => (n, id)

mutual
theorem lexLoop_node {strict : Bool} {pos : Nat} : ∀ (t : Raw) {own alt args : Nat} {done : List ParseNode} {ks : List Raw} {id : Nat} {around : Unfinished},
    lexLoop strict pos own alt args done (t :: ks) id around =
      lexLoop strict pos own alt args ((lexNode strict pos t id).1 :: done) ks (lexNode strict pos t id).2 around
  | .absent, _, _, _, _, _, _, _ => by rw [lexLoop, lexNode]
  | .leaf _ _ _, _, _, _, _, _, _, _ => by rw [lexLoop, lexNode]
  | .node a p ms, own, alt, args, done, ks, id, around => by
    rw [lexLoop, lexLoop_all ms, List.reverse_nil, List.nil_append]
    show lexLoop strict pos own alt args (_ :: done) ks _ around = _
    rw [lexNode]
    unfold closed
    split <;> rfl
theorem lexLoop_all {strict : Bool} {pos : Nat} : ∀ (ks : List Raw) {own alt args : Nat} {done : List ParseNode} {id : Nat} {around : Unfinished},
    lexLoop strict pos own alt args done ks id around =
      lexOn strict pos (closed strict pos own alt args (done.reverse ++ (lexNodes strict pos ks id).1)) (lexNodes strict pos ks id).2 around
  | [], own, alt, args, done, id, around => by
    rw [lexNodes, List.append_nil]
    match around with
    | [] => rw [lexLoop]; rfl
    | (.node .., _) :: _ => rw [lexLoop]; rfl
    | (.absent, _) :: _ => rw [lexLoop]; rfl; exact nofun
    | (.term .., _) :: _ => rw [lexLoop]; rfl; exact nofun
  | k :: ks, own, alt, args, done, id, around => by
    rw [lexLoop_node k, lexLoop_all ks, lexNodes, List.reverse_cons, List.append_assoc, List.singleton_append]
end

/-- `lexNode`, in a loop. -/
def lexNodeByLoop (strict : Bool) (pos : Nat) (t : Raw) (id : Nat) : ParseNode × Nat :=
  match t with
  | .absent => (.absent, id)
  | .leaf s e _ => (.term s e, id)
  | .node alt args ks => lexLoop strict pos id alt args [] ks (if Nat.beq alt 0 then id else id + 1) []

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem lexNode_eq : @lexNode = @lexNodeByLoop := by
  funext strict pos t id
  cases t with
  | absent => rw [lexNode]; rfl
  | leaf => rw [lexNode]; rfl
  | node alt args ks =>
    rw [lexNodeByLoop, lexLoop_all, lexNode, List.reverse_nil, List.nil_append]
    unfold closed
    split <;> rfl

/-- `lexNodes` with each tree in the loop, behind the finished nodes `done`, the last one first. -/
def lexNodesLoop (strict : Bool) (pos : Nat) : (ks : List Raw) → (done : List ParseNode) → (id : Nat) → List ParseNode × Nat
  | [], done, id => (done.reverse, id)
  | k :: ks, done, id => match lexNodeByLoop strict pos k id with
    | (n, id) => lexNodesLoop strict pos ks (n :: done) id

theorem lexNodesLoop_eq (strict : Bool) (pos : Nat) : ∀ (ks : List Raw) (done : List ParseNode) (id : Nat),
    lexNodesLoop strict pos ks done id = (done.reverse ++ (lexNodes strict pos ks id).1, (lexNodes strict pos ks id).2)
  | [], done, id => by rw [lexNodesLoop, lexNodes, List.append_nil]
  | k :: ks, done, id => by
    rw [lexNodesLoop, ← lexNode_eq]
    show lexNodesLoop strict pos ks (_ :: done) _ = _
    rw [lexNodesLoop_eq strict pos ks, lexNodes, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `lexNodes`, in a loop. -/
def lexNodesByLoop (strict : Bool) (pos : Nat) (ks : List Raw) (id : Nat) : List ParseNode × Nat := lexNodesLoop strict pos ks [] id

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem lexNodes_eq : @lexNodes = @lexNodesByLoop := by
  funext strict pos ks id
  rw [lexNodesByLoop, lexNodesLoop_eq, List.reverse_nil, List.nil_append]

/-- A Parse Node with what it covers. -/
def withCover (c : ParseNode) : ParseNode → ParseNode
  | .node id alt args strict start stop kids _ =>
    .node id alt args strict start stop kids [c]
  | n => n

/-! ## Blocks that the text does not have (§B.3.3) -/

/-- The nodes `as` around `n`, the outermost first and with the parameters `mask`, numbered from `id`; and the
next number. They match the text that `n` matches: the braces have none. -/
def wrap (n : ParseNode) : List Around → (mask id : Nat) → ParseNode × Nat
  | [], _, id => (n, id)
  | a :: as, mask, id =>
    match wrap n as (a.pass.mask mask) (id + 1) with
    | (m, id') =>
      (.node id a.alt mask false n.start n.stop
        (if a.braces then [.term n.start n.start, m, .term n.stop n.stop] else [m]) [], id')

/-- Put each |FunctionDeclaration| among some children in a block. -/
def inBlocks (b : Block) (args : Nat) : List ParseNode → (id : Nat) → List ParseNode × Nat
  | [], id => ([], id)
  | n :: ns, id =>
    match n.isInstance n%"FunctionDeclaration" with
    | true => match wrap n b.around (b.pass.mask args) id with
      | (m, id) => match inBlocks b args ns id with
        | (ms, id) => (m :: ms, id)
    | false => match inBlocks b args ns id with
      | (ms, id) => (n :: ms, id)

/-- Where the first |FunctionDeclaration| among some children starts. -/
def functionStart (d : Nat) : List ParseNode → Nat
  | [] => d
  | n :: ns => match n.isInstance n%"FunctionDeclaration" with
    | true => n.start
    | false => functionStart d ns

section
variable (P : Parser) (R : Roles)
  (covered : (strict : Bool) → Raw → At → Except ParseFailure (ParseNode × At))

/-- The alternative that a tree matches at its root; 0 for a terminal. -/
def altOf : Raw → Name
  | .node alt _ _ => alt
  | _ => 0

/-- The Parse Node `n` of the tree `k`, which starts at `a`, with the |N| that it covers; `mask` has the
parameters of |N| and `id` is the next number. -/
def cover (c : Cover) (mask : Nat) (strict : Bool) (k : Raw) (n : ParseNode) (a : At) (id : Nat) :
    Except ParseFailure (ParseNode × Nat) :=
  match c.same.find? fun s => Nat.beq s.1 (altOf k) && Nat.beq (lhs (altOf k)) c.child with
  | some (_, alt) =>
    -- the same right-hand side, so the same children
    .ok (withCover (.node id alt mask strict n.start n.stop n.kids []) n, id + 1)
  | none =>
    match P.again c.nt mask (if a.first then P.goals.hashbang else P.goals.div) a.rest
        (a.ts.take k.tokens) with
    | none => .error (.unsupported c.nt)
    | some .ambiguous => .error (.unsupported n%"ambiguous")
    | some .limit => .error .limit
    -- “Otherwise (if the parse fails), it is an early Syntax Error.” (§5.1.4)
    | some (.ok none) => .error (.syntaxError n.start)
    | some (.ok (some t)) =>
      match covered strict t { a with id } with
      | .ok (m, a') => .ok (withCover m n, a'.id)
      | .error e => .error e

mutual
/-- The Parse Node of a tree of the syntactic grammar whose tokens come next. -/
def node (strict : Bool) : Raw → At → Except ParseFailure (ParseNode × At)
  | .absent, a => .ok (.absent, a)
  | .leaf s e _, a => .ok (.term s e, a.pass)
  | .node alt args ks, a =>
    if Nat.beq alt 0 then
      -- a token of the lexical grammar
      match lexNodes strict a.pos ks a.id with
      | (n :: _, id) => .ok (n, { a.pass with id })
      | ([], _) => .ok (.absent, a.pass)
    else
      let r := R.role alt
      match nodes (outer r strict) (inner r strict ks) r.cover 0 r.code ks { a with id := a.id + 1 } with
      | .error e => .error e
      | .ok (ns, a') =>
        match r.block with
        | none => .ok (.node a.id alt args (outer r strict) (startOf a.pos ns) (stopOf a.pos ns) ns [], a')
        | some b =>
          -- “This production only applies when parsing non-strict code.” (§B.3.3)
          match outer r strict with
          | true => .error (.syntaxError (functionStart a.pos ns))
          | false =>
            match inBlocks b args ns a'.id with
            | (ms, id) =>
              .ok (.node a.id b.alt args false (startOf a.pos ns) (stopOf a.pos ns) ms [], { a' with id })
/-- `node` for the children from number `i` on. Function code, which `code` marks, is strict when
`inner` is set, and other children when `outer` is. -/
def nodes (outer inner : Bool) (c : Option Cover) (i : Nat) (code : List Bool) :
    List Raw → At → Except ParseFailure (List ParseNode × At)
  | [], a => .ok ([], a)
  | k :: ks, a =>
    let strict := kidStrict outer inner code
    match node strict k a with
    | .error e => .error e
    | .ok (n, a') =>
      let r := match need c i k with
        | some (c, mask) => cover P covered c mask strict k n a a'.id
        | none => .ok (n, a'.id)
      match r with
      | .error e => .error e
      | .ok (n, id) =>
        match nodes outer inner c (i + 1) code.tail ks { a' with id } with
        | .ok (ns, a'') => .ok (n :: ns, a'')
        | .error e => .error e
end
end

/-- `node`, for covers nested at most `f` deep. -/
def nodeTo (P : Parser) (R : Roles) : (f : Nat) → (strict : Bool) → Raw → At →
    Except ParseFailure (ParseNode × At)
  | 0 => fun _ _ _ => .error .limit
  | f + 1 => node P R (nodeTo P R f)

end Finish

/-- The Parse Node of the parse tree `t` of the source `src`, whose tokens are `ts`, or `limit` when nodes that cover others are
nested in one another more than `depth` times. -/
def Parser.nodes (P : Parser) (R : Roles) (depth : Nat) (nt : Name) (strict : Bool) (src : List Ch) (ts : List Token) (t : Raw) :
    Except ParseFailure ParseNode :=
  match Finish.nodeTo P R depth (Finish.sourceStrict nt strict t) t
      { ts, rest := src, first := startsScript nt, pos := 0, id := 0 } with
  | .ok (n, _) => .ok n
  | .error e => .error e

/-- The Parse Node of the source `src`, as an instance of `nt` with the parameters `mask`, inside
strict mode code or not. -/
def Parser.parse (P : Parser) (R : Roles) (nt : Name) (mask : Nat) (strict : Bool) (src : List Ch) :
    Except ParseFailure ParseNode :=
  match P.run nt mask src with
  | none => .error (.unsupported nt)
  | some .ambiguous => .error (.unsupported n%"ambiguous")
  | some .limit => .error .limit
  | some (.syntaxError n) => .error (.syntaxError n)
  | some (.tree ts t) =>
    -- A node that covers another has more tokens than one inside of what it covers, so this is as deep as they can be nested
    -- (`Parse.answers`).
    P.nodes R (ts.length + 1) nt strict src ts t

end EcmaParse
