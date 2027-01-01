import EcmaParse.Lex.Apart
import EcmaParse.Syntax.Meaning

/-!
# The parser

`Parser.run` reads source text as tokens and parses them as it goes: the engine's state says which
lexical goal symbol comes next and whether a token is allowed, and one procedure inserts semicolons.
`Correct.lean` proves it against `Meaning.lean`.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- A key for the text of a token. Two texts may have the same. -/
def textKey (cs : List Nat) : Nat := cs.foldl mix 3 % 1024

/-- The key of an element that is fixed text. -/
def Elem.word? : Nat × Elem → Option Nat
  | (_, .word w) => some (textKey w)
  | _ => none

/-- The set of the keys of some texts. -/
def keysOf : List (List Nat) → Nat
  | [] => 0
  | text :: texts => keysOf texts ||| 1 <<< textKey text

/-- An element that is a token of the lexical grammar: its number, the texts it excludes, the set of their
keys, and the number of its nonterminal in the lexer. -/
structure TokElem where
  id : Nat
  excluded : List (List Nat)
  keys : Nat
  nt : Nat
deriving Repr, Inhabited

/-- Does the element exclude the text `text`, whose key is `key`? For most texts the key tells that it does
not. -/
def TokElem.excludes (e : TokElem) (key : Nat) (text : List Nat) : Bool :=
  match hasBit e.keys key with
  | true => decide (text ∈ e.excluded)
  | false => false

/-- The numbers, in the lexer, of the nonterminals that the parser asks for. -/
structure LexIds where
  div : Nat
  regExp : Nat
  regExpOrTail : Nat
  tail : Nat
  hashbang : Nat
  trivia : List Nat
  /-- |NumericLiteral|, and what must not come right after one. -/
  numeric : Nat
  afterNumber : List Nat
deriving Repr, Inhabited

/-- The goal symbols of the lexical grammar (§12), made ready for the lexer. A match answers for what is not
a token, for |NumericLiteral|, and for each token that the goal symbol can read. -/
structure Goals where
  div : Lexer.Goal
  regExp : Lexer.Goal
  regExpOrTail : Lexer.Goal
  tail : Lexer.Goal
  hashbang : Lexer.Goal
  /-- What must not come right after a |NumericLiteral|. -/
  afterNumber : List Lexer.Goal
deriving Repr, Inhabited

/-- The compiled grammars, with the elements of the syntactic one sorted for lookup. -/
structure Parser where
  L : Lexer
  X : Tables
  C : CG
  words : Tab (List (Nat × Elem))
  semis : List (Nat × Semi)
  toks : List TokElem
  ids : LexIds
  /-- The elements |RegularExpressionLiteral|, and |TemplateMiddle| and |TemplateTail|. -/
  regExp : List Nat
  tail : List Nat
  goals : Goals
  /-- The restrictions, with their numbers. -/
  checks : List (Nat × Check)

/-- The next input element that matters: the end of the source, a token, or neither. -/
inductive Next where
  /-- No token is left. -/
  | fin (nl : Bool)
  /-- A token at the start of `src`, after a line terminator or not. `any` tells that every goal symbol
  reads the source like this up to and with the token. -/
  | tok (nl : Bool) (src : List Ch) (m : Lexer.Match) (any : Bool)
  /-- The source goes on with something that is no input element, or no token where it stands. -/
  | bad (src : List Ch)

/-- How a parse ends. -/
inductive Outcome where
  | tree (ts : List Token) (t : Raw)
  /-- The source is not in the language; `at` is the offset of what is not allowed. -/
  | syntaxError (at_ : Nat)
  | ambiguous
  | limit

/-- The parse so far. -/
structure Work where
  st : St
  /-- The tokens, latest first. -/
  ts : List Token
  /-- The source after them. -/
  rest : List Ch
  /-- What `rest` goes on with under the goal symbol |InputElementDiv| (and that of the first input
  element of a |Script| or |Module|), for the restrictions; its match also answers for the tokens that
  this goal symbol can read. -/
  ahead : Next

/-- Where the last token ends. -/
def Work.lastStop (w : Work) : Nat :=
  match w.ts with
  | [] => 0
  | k :: _ => k.stop

namespace Parser

/-- The elements of a list that are semicolons, with their numbers. -/
def semiElems : List (Nat × Elem) → List (Nat × Semi)
  | [] => []
  | (a, .semi s) :: es => (a, s) :: semiElems es
  | _ :: es => semiElems es

/-- The elements of a list that are tokens of the lexical grammar. -/
def tokElems (L : Lexer) : List (Nat × Elem) → Option (List TokElem)
  | [] => some []
  | (a, .token nt excluded) :: es =>
    match L.X.instId nt 0, tokElems L es with
    | some A, some ts => some (⟨a, excluded, keysOf excluded, A⟩ :: ts)
    | _, _ => none
  | _ :: es => tokElems L es

/-- The numbers of the elements that are the nonterminal `nt` of the lexical grammar. -/
def elemsOf (nt : Name) (es : List (Nat × Elem)) : List Nat :=
  (es.filter fun e => decide (e.2 = .token nt [])).map (·.1)

/-- The numbers of the lexer's nonterminals. -/
def lexIds (L : Lexer) : Option LexIds :=
  match L.X.instId n%"InputElementDiv" 0, L.X.instId n%"InputElementRegExp" 0,
    L.X.instId n%"InputElementRegExpOrTemplateTail" 0, L.X.instId n%"InputElementTemplateTail" 0,
    L.X.instId n%"InputElementHashbangOrRegExp" 0,
    L.X.instId n%"NumericLiteral" 0,
    allSome (fun nt => L.X.instId nt 0) EcmaParse.afterNumber with
  | some div, some regExp, some regExpOrTail, some tail, some hashbang, some numeric,
    some afterNumber =>
    some {
      div, regExp, regExpOrTail, tail, hashbang, numeric, afterNumber
      trivia := triviaNames.filterMap fun nt => L.X.instId nt 0 }
  | _, _, _, _, _, _, _ => none

/-- The nonterminals of the elements `toks`, but for those among `skip`. -/
def readable (toks : List TokElem) (skip : List Nat) : List Nat :=
  (toks.filter fun e => !skip.contains e.id).map (·.nt)

/-- The goal symbols, for the elements `toks`. Only some goal symbols can read `regExp` and `tail`. -/
def goalsOf (L : Lexer) (ids : LexIds) (toks : List TokElem) (regExp tail : List Nat) : Goals :=
  let goal (id : Nat) (skip : List Nat) := L.goal id (ids.trivia ++ ids.numeric :: readable toks skip)
  { div := goal ids.div (regExp ++ tail)
    regExp := goal ids.regExp tail
    regExpOrTail := goal ids.regExpOrTail []
    tail := goal ids.tail regExp
    hashbang := goal ids.hashbang []
    afterNumber := ids.afterNumber.map fun A => L.goal A [] }

/-- The parser of the compiled grammars: a lexer, and the tables and productions of a syntactic
grammar. -/
def ofTables (L : Lexer) (X : Tables) (C : CG) : Option Parser :=
  let es := number 0 X.elems
  match lexIds L, tokElems L es with
  | some ids, some toks =>
    let regExp := elemsOf n%"RegularExpressionLiteral" es
    let tail := elemsOf n%"TemplateMiddle" es ++ elemsOf n%"TemplateTail" es
    some {
      L, X, C, ids, toks, regExp, tail
      words := .file Elem.word? es
      semis := semiElems es
      goals := goalsOf L ids toks regExp tail
      checks := number 0 X.checks }
  | _, _ => none

variable (P : Parser)

/-- Does the source start with one of these? -/
def startsAny (L : Lexer) : List Lexer.Goal → List Ch → Res Bool
  | [], _ => .ok false
  | g :: gs, cs =>
    match L.longest g cs with
    | .ok (some _) => .ok true
    | .ok none => startsAny L gs cs
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- Go to the next token. The goal symbol is `c` for the first input element and `g` for the ones
after it. `any` tells whether every goal symbol reads what came before `cs` alike. Every input element has a code
point, so as many steps as `cs` has code points are enough (`next_ends`): the first argument is the fuel, and `cs`
itself will do. -/
def next (g : Lexer.Goal) : List Ch → Lexer.Goal → List Ch → (nl any : Bool) → Res Next
  | _, _, [], nl, _ => .ok (.fin nl)
  | [], _, _ :: _, _, _ => .limit
  | _ :: f, c, x :: cs, nl, any =>
    match P.L.longest c (x :: cs) with
    | .ok none => .ok (.bad (x :: cs))
    | .ok (some m) =>
      let any := any && !isApart x.cp
      if P.ids.trivia.any m.st.has then
        next g f g m.rest (nl || hasLineTerminator (x :: cs) m.st.i) any
      else if m.st.has P.ids.numeric then
        match startsAny P.L P.goals.afterNumber m.rest with
        | .ok true => .ok (.bad (x :: cs))
        | .ok false => .ok (.tok nl (x :: cs) m any)
        | .ambiguous => .ambiguous
        | .limit => .limit
      else .ok (.tok nl (x :: cs) m any)
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- Does the source go on with a sequence of tokens, the first of which is `x`? -/
def goesOn : List Ahead → Next → Res Bool
  | [], _ => .ok true
  | .noLineTerminator :: s, x =>
    match x with
    | .tok true _ _ _ => .ok false
    | _ => goesOn s x
  | .elem (.word w) :: s, x =>
    match x with
    | .tok _ src m _ =>
      if (Token.source src m.st.i).text = w then
        if s.isEmpty then .ok true
        else
          match P.next P.goals.div m.rest P.goals.div m.rest false true with
          | .ok x => goesOn s x
          | .ambiguous => .ambiguous
          | .limit => .limit
      else .ok false
    | _ => .ok false
  | .elem _ :: _, _ => .ok false

/-- Does the source go on with one of these sequences? -/
def goesOnAny : List (List Ahead) → Next → Res Bool
  | [], _ => .ok false
  | s :: ss, x =>
    match P.goesOn s x with
    | .ok true => .ok true
    | .ok false => goesOnAny ss x
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- The numbers, among the restrictions `cs`, of those that hold where the next token is `x`. -/
def holding (x : Next) : List (Nat × Check) → Res (List Nat)
  | [] => .ok []
  | (c, k) :: cs =>
    match holding x cs with
    | .ok held =>
      match k with
      | .noLineTerminator =>
        match P.goesOn [.noLineTerminator] x with
        | .ok b => .ok (if b then c :: held else held)
        | .ambiguous => .ambiguous
        | .limit => .limit
      | .lookahead must seqs =>
        match P.goesOnAny seqs x with
        | .ok b => .ok (if b == must then c :: held else held)
        | .ambiguous => .ambiguous
        | .limit => .limit
      | _ => .ok held
    | r => r

/-- What the source goes on with where it is `rest`, and the numbers of the restrictions that hold
there. `c` is the goal symbol of the first input element. -/
def look (c : Lexer.Goal) (rest : List Ch) : Res (Next × List Nat) :=
  match P.next P.goals.div rest c rest false true with
  | .ok x =>
    match P.holding x P.checks with
    | .ok held => .ok (x, held)
    | .ambiguous => .ambiguous
    | .limit => .limit
  | .ambiguous => .ambiguous
  | .limit => .limit

/-- The elements of the grammar that the token at the start of `src` is, with their trees. `s` is the
lexer's state after it, which answers for the nonterminals of the elements `toks`. -/
def tokenTerms (toks : List TokElem) (src : List Ch) (s : St) : Tok :=
  let k := Token.source src s.i
  let text := k.text
  let key := textKey text
  let leaf := .leaf k.start k.stop 0
  ⟨((P.words.list key).filter fun e => decide (e.2 = .word text)).map (fun e => (e.1, leaf)) ++
    ((if text = [0x3B] then P.semis.map fun e => (e.1, leaf) else []) ++
      toks.filterMap fun e =>
        match s.has e.nt with
        | false => none
        | true => match e.excludes key text with
          | true => none
          | false => (s.result e.nt).map fun t => (e.id, Token.tokenTree t))⟩

/-- The elements that a semicolon inserted at `pos` is. -/
def semiTerms (doWhile : Bool) (pos : Nat) : Tok :=
  ⟨(P.semis.filter fun e => decide (e.2 = .doWhile) || (decide (e.2 = .free) && !doWhile)).map
    fun e => (e.1, .leaf pos pos 0)⟩

/-- Read one more token: `none` when it is not allowed. -/
def push (w : Work) (k : Token) (terms : Tok) : Option (Res Work) :=
  match P.look P.goals.div k.rest with
  | .ok (ahead, held) =>
    match w.st.feed P.C terms fun c _ => held.contains c with
    | none => none
    | some (.ok st) => some (.ok { st, ts := k :: w.ts, rest := k.rest, ahead })
    | some .ambiguous => some .ambiguous
    | some .limit => some .limit
  | .ambiguous => some .ambiguous
  | .limit => some .limit

/-- The tree of all the tokens as an instance of `A`. -/
def finish (A : Nat) (w : Work) : Option Raw :=
  match w.ts with
  | [] => P.X.empties.get? A
  | _ => w.st.result A

/-- The goal symbol of the first input element after the tokens so far, where `g` is that of the ones
after it. `start` tells whether the parse is for a |Script| or |Module|. -/
def firstGoalOf (start : Bool) (w : Work) (g : Lexer.Goal) : Lexer.Goal :=
  if w.ts.isEmpty && start then P.goals.hashbang else g

/-- The next token of the source, under the goal symbol that the grammar asks for. It is not read again when
every goal symbol reads what `w.ahead` has. -/
def nextToken (start : Bool) (w : Work) : Res Next :=
  match w.ahead with
  | .tok _ _ _ true => .ok w.ahead
  | _ =>
    let read g := P.next g w.rest (P.firstGoalOf start w g) w.rest false true
    match P.regExp.any (w.st.permits P.C), P.tail.any (w.st.permits P.C) with
    | true, true => read P.goals.regExpOrTail
    | true, false => read P.goals.regExp
    | false, true => read P.goals.tail
    | false, false => .ok w.ahead

/-- Does the grammar permit the text `text` next? -/
def permitsWord (w : Work) (text : List Nat) : Bool :=
  (P.words.list (textKey text)).any fun e => decide (e.2 = .word text) && w.st.permits P.C e.1

/-- Does the source go on with `/` at `src`, where division or an assignment with `/=` may follow? No semicolon is inserted there
(`Divides`). -/
def divides (w : Work) : List Ch → Bool
  | [] => false
  | x :: _ => Nat.beq x.cp 0x2F && (P.permitsWord w [0x2F] || P.permitsWord w [0x2F, 0x3D])

/-- Read the rest of the source, as an instance of `A`. -/
def loop (A : Nat) (start : Bool) : Nat → Work → Outcome
  | 0, _ => .limit
  | f + 1, w =>
    match P.nextToken start w with
    | .ambiguous => .ambiguous
    | .limit => .limit
    | .ok (.bad src) => .syntaxError (Token.source src 0).start
    | .ok (.fin _) =>
      match P.finish A w with
      | some t => .tree w.ts.reverse t
      | none =>
        let pos := w.lastStop
        match P.push w (.semicolon false pos []) (P.semiTerms false pos) with
        | some (.ok w') =>
          match P.finish A w' with
          | some t => .tree w'.ts.reverse t
          | none => .syntaxError pos
        | some .ambiguous => .ambiguous
        | some .limit => .limit
        | none => .syntaxError pos
    | .ok (.tok nl src m _) =>
      let k := Token.source src m.st.i
      match P.push w k (P.tokenTerms P.toks src m.st) with
      | some (.ok w') => loop A start f w'
      | some .ambiguous => .ambiguous
      | some .limit => .limit
      | none =>
        let anywhere := nl && !P.divides w src || decide (k.text = [0x7D])
        if anywhere || decide (w.ts.head?.map Token.text = some [0x29]) then
          let pos := w.lastStop
          match P.push w (.semicolon (!anywhere) pos src) (P.semiTerms (!anywhere) pos) with
          | some (.ok w') => loop A start f w'
          | some .ambiguous => .ambiguous
          | some .limit => .limit
          | none => .syntaxError k.start
        else .syntaxError k.start

/-! ### One token at a time in memory

A token is read under the goal symbol of a restriction first, and often again under the one that the grammar asks for. Its tree can be as long as the source, when that is one literal. So the code that runs lets go of
the first one before it reads the second. -/

/-- `nextToken`, where nothing else has `ahead`: it is gone when the token is read again. -/
def nextLetting (start : Bool) (st : St) (ts : List Token) (rest : List Ch) (ahead : Next) : Res Next :=
  match ahead with
  | .tok nl src m true => .ok (.tok nl src m true)
  | ahead =>
    match P.regExp.any (st.permits P.C), P.tail.any (st.permits P.C) with
    | true, true => P.next P.goals.regExpOrTail rest (if ts.isEmpty && start then P.goals.hashbang else P.goals.regExpOrTail) rest false true
    | true, false => P.next P.goals.regExp rest (if ts.isEmpty && start then P.goals.hashbang else P.goals.regExp) rest false true
    | false, true => P.next P.goals.tail rest (if ts.isEmpty && start then P.goals.hashbang else P.goals.tail) rest false true
    | false, false => .ok ahead

theorem nextLetting_eq (start : Bool) (w : Work) : P.nextLetting start w.st w.ts w.rest w.ahead = P.nextToken start w := by
  obtain ⟨st, ts, rest, ahead⟩ := w
  cases ahead with
  | tok nl src m any => cases any <;> rfl
  | _ => rfl

/-- `loop`, with the parts of a `Work` by themselves. -/
def loopLetting (A : Nat) (start : Bool) : Nat → St → List Token → List Ch → Next → Outcome
  | 0, _, _, _, _ => .limit
  | f + 1, st, ts, rest, ahead =>
    match P.nextLetting start st ts rest ahead with
    | .ambiguous => .ambiguous
    | .limit => .limit
    | .ok (.bad src) => .syntaxError (Token.source src 0).start
    | .ok (.fin _) =>
      let w : Work := ⟨st, ts, rest, .fin false⟩
      match P.finish A w with
      | some t => .tree w.ts.reverse t
      | none =>
        let pos := w.lastStop
        match P.push w (.semicolon false pos []) (P.semiTerms false pos) with
        | some (.ok w') =>
          match P.finish A w' with
          | some t => .tree w'.ts.reverse t
          | none => .syntaxError pos
        | some .ambiguous => .ambiguous
        | some .limit => .limit
        | none => .syntaxError pos
    | .ok (.tok nl src m _) =>
      let w : Work := ⟨st, ts, rest, .fin false⟩
      let k := Token.source src m.st.i
      match P.push w k (P.tokenTerms P.toks src m.st) with
      | some (.ok ⟨st, ts, rest, ahead⟩) => loopLetting A start f st ts rest ahead
      | some .ambiguous => .ambiguous
      | some .limit => .limit
      | none =>
        let anywhere := nl && !P.divides w src || decide (k.text = [0x7D])
        if anywhere || decide (w.ts.head?.map Token.text = some [0x29]) then
          let pos := w.lastStop
          match P.push w (.semicolon (!anywhere) pos src) (P.semiTerms (!anywhere) pos) with
          | some (.ok ⟨st, ts, rest, ahead⟩) => loopLetting A start f st ts rest ahead
          | some .ambiguous => .ambiguous
          | some .limit => .limit
          | none => .syntaxError k.start
        else .syntaxError k.start

theorem loopLetting_eq (A : Nat) (start : Bool) : ∀ (f : Nat) (w : Work), P.loopLetting A start f w.st w.ts w.rest w.ahead = P.loop A start f w
  | 0, _ => rfl
  | f + 1, w => by
    have ih := loopLetting_eq A start f
    unfold loopLetting loop
    rw [nextLetting_eq]
    cases P.nextToken start w with
    | ambiguous | limit => rfl
    | ok x => cases x with
      | bad | fin => rfl
      | tok nl src m any =>
        show (match P.push w (Token.source src m.st.i) (P.tokenTerms P.toks src m.st) with
          | some (.ok ⟨st, ts, rest, ahead⟩) => P.loopLetting A start f st ts rest ahead
          | some .ambiguous => .ambiguous
          | some .limit => .limit
          | none => _) = (match P.push w (Token.source src m.st.i) (P.tokenTerms P.toks src m.st) with
          | some (.ok w') => P.loop A start f w'
          | some .ambiguous => .ambiguous
          | some .limit => .limit
          | none => _)
        cases P.push w (Token.source src m.st.i) (P.tokenTerms P.toks src m.st) with
        | some r => cases r with
          | ok w' => exact ih w'
          | ambiguous | limit => rfl
        | none =>
          simp only
          have hd : P.divides ⟨w.st, w.ts, w.rest, .fin false⟩ src = P.divides w src := by cases src <;> rfl
          rw [hd]
          split
          · show (match P.push w (.semicolon _ w.lastStop src) (P.semiTerms _ w.lastStop) with
              | some (.ok ⟨st, ts, rest, ahead⟩) => P.loopLetting A start f st ts rest ahead
              | some .ambiguous => .ambiguous
              | some .limit => .limit
              | none => _) = _
            cases P.push w (.semicolon (!(nl && !P.divides w src || decide ((Token.source src m.st.i).text = [0x7D]))) w.lastStop src)
              (P.semiTerms (!(nl && !P.divides w src || decide ((Token.source src m.st.i).text = [0x7D]))) w.lastStop) with
            | some r => cases r with
              | ok w' => exact ih w'
              | ambiguous | limit => rfl
            | none => rfl
          · rfl

/-- `loop`, as compiled code does it. -/
def loopByParts (A : Nat) (start : Bool) (f : Nat) : Work → Outcome
  | ⟨st, ts, rest, ahead⟩ => P.loopLetting A start f st ts rest ahead

/-- spec 011 FR19, spec 015 FR17: the loop that lets go of a token before it reads it again is the definition. -/
@[csimp] theorem loop_eq : @loop = @loopByParts := by
  funext P A start f w
  exact (P.loopLetting_eq A start f w).symm

/-- Is a parse for `nt` one of a whole |Script| or |Module|? -/
def startsScript (nt : Name) : Bool := Nat.beq nt n%"Script" || Nat.beq nt n%"Module"

/-- The start of a parse of `src` as an instance of `A`. `c` is the goal symbol of the first input
element, for the restrictions there. -/
def start? (A : Nat) (c : Lexer.Goal) (src : List Ch) : Res Work :=
  match P.look c src with
  | .ambiguous => .ambiguous
  | .limit => .limit
  | .ok (ahead, held) =>
    match St.init P.C [A] fun c _ => held.contains c with
    | .ambiguous => .ambiguous
    | .limit => .limit
    | .ok st => .ok { st, ts := [], rest := src, ahead }

/-- Parse the source `src` as an instance of `nt` with the parameters `mask`. `none` when the
grammar has no such goal. -/
def run (nt : Name) (mask : Nat) (src : List Ch) : Option Outcome :=
  match P.X.instId nt mask with
  | none => none
  | some A =>
    some <| match P.start? A (if startsScript nt then P.goals.hashbang else P.goals.div) src with
      | .ambiguous => .ambiguous
      | .limit => .limit
      | .ok w => P.loop A (startsScript nt) (2 * src.length + 2) w

end Parser
end EcmaParse
