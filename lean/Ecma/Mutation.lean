import Ecma.Lower.Program
import Ecma.Meta.Constructors

/-!
# Single changes of a standard's program

A text is read right when a program that said something else would be noticed. So `cargo xtask mutate` makes each single change that spec 004 FR13 names, and asks the tests whether they notice. Here is which
changes there are in a program of the notation, and the program with one of them. They are made before linking and lowering: what one line of the text says is one place, whatever the machine makes of it, and
that is the same for every standard that is written in the notation.

One walk goes through a definition in the order of the text (`Walk`). It counts the places, or changes the one with a number. So what is counted is what can be changed. What gives the same program, or one that no run can
tell from it, is no place, and is counted apart (`Met.same`): a note and an assertion that is left out, since what is asserted is true; `?` in place of `!`, which asserts that the completion is normal (§5.2.4.3);
and two sides of "is" or "+" exchanged where neither calls anything.
-/

namespace Ecma.Mutation

open Notation

/-- What spec 004 FR13 changes. -/
inductive Change where
  /-- A step left out. -/
  | step
  /-- A condition turned around. -/
  | condition
  /-- Two operands or two arguments exchanged. -/
  | exchange
  /-- A constant replaced by its neighbor. -/
  | neighbor
  /-- `!` for `?`. The other way round nothing can tell the two apart. -/
  | bang
  /-- A return moved before the step before it. -/
  | return_
  /-- A restriction taken out of a production. -/
  | production
  /-- An early error rule left out. -/
  | early
deriving DecidableEq, Repr, Inhabited

/-- Its word in `places.jsonl` (spec 004, Annex B). -/
def Change.word : Change → String
  | .step => "step" | .condition => "condition" | .exchange => "exchange" | .neighbor => "neighbor" | .bang => "bang" | .return_ => "return"
  | .production => "production" | .early => "early"

/-- A place in a definition. -/
structure Place where
  change : Change
  /-- The step that it is in. -/
  «at» : StepPath
  /-- The step that a run has come to when the change can make a difference: for a return that is moved, the one that it comes before. -/
  reached : StepPath
  /-- What is there, and what comes there. -/
  was : Unit → String
  now : Unit → String
  /-- Whether only a run can tell in which an abrupt completion comes to the step: so it is for `!` in place of `?`. -/
  asksForAbrupt : Bool := false
  /-- Whether it is the parser that does what stands there, and no step. A run comes to it when the parser with the change reads one of its texts otherwise (`Run.Texts`). -/
  isOfParser : Bool := false
  /-- For what the parser does: terminals that every text has which it reads otherwise with the change. -/
  words : List (List Nat) := []

/-! ## In words -/

def nameText (n : Name) : String := Name.toString n
def commas (ts : List String) : String := String.intercalate ", " ts

def litText : Lit → String
  | .undefined => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .string s => s!"\"{String.ofList ((Utf16.unpack s.length s.bits).map Char.ofNat)}\""
  | .number .nan => "NaN"
  | .number (.infinity n) => if n then "-∞𝔽" else "+∞𝔽"
  | .number .negativeZero => "-0𝔽"
  | .number (.rational n d) => if d == 1 then s!"{n}𝔽" else s!"{n}/{d}𝔽"
  | .bigint n => s!"{n}ℤ"
  | .math n d => if d == 1 then s!"{n}" else s!"{n}/{d}"
  | .infinity n => if n then "-∞" else "+∞"
  | .enum n => s!"~{nameText n}~"
  | .intrinsic n | .symbol n => s!"%{nameText n}%"
  | .codeUnit u => s!"the code unit {u}"
  | .codePoint u => s!"the code point {u}"
  | .text cps => s!"the text {cps}"
  | .nonterminal n => s!"|{nameText n}|"
  | .goal n args => s!"|{nameText n}|[{args}]"
  | .terminal cps => s!"the terminal {cps}"
  | .algorithm n => nameText n
  | .field n => s!"[[{nameText n}]]"

/-- The names of primitives, predicates, actions and comparisons, as the notation has them: `add` for `Ecma.Notation.Prim.add`. -/
def primText (p : Prim) : String := (constructors_of% Prim).getD p.ctorIdx ""
def predText (p : Pred) : String := (constructors_of% Pred).getD p.ctorIdx ""
def actionText (a : Action) : String := (constructors_of% Action).getD a.ctorIdx ""
def compareText (op : Compare) : String := (constructors_of% Compare).getD op.ctorIdx ""

mutual
/-- An expression. A closure says how many parameters it has, and not its steps. -/
def exprText : Expr → String
  | .var x => nameText x
  | .lit v => litText v
  | .thisValue => "this value"
  | .newTarget => "NewTarget"
  | .thisNode => "this node"
  | .child nt n => s!"|{nameText nt}|{if n == 0 then "" else toString (n + 1)}"
  | .list items => s!"« {commas (exprsText items)} »"
  | .record schema fields values => s!"{nameText schema} [{commas (fields.map nameText)}: {commas (exprsText values)}]"
  | .field e f => s!"{exprText e}.[[{nameText f}]]"
  | .index e i => s!"{exprText e}[{exprText i}]"
  | .call a args => s!"{nameText a}({commas (exprsText args)})"
  | .method r m args => s!"{exprText r}.{nameText m}({commas (exprsText args)})"
  | .internalMethod o m args => s!"{exprText o}.[[{nameText m}]]({commas (exprsText args)})"
  | .apply f args => s!"{exprText f}({commas (exprsText args)})"
  | .sdo op n args => s!"{nameText op} of {exprText n} ({commas (exprsText args)})"
  | .prim p args => s!"{primText p}({commas (exprsText args)})"
  | .find x xs c => s!"the {nameText x} of {exprText xs} with {condText c}"
  | .returnIfAbrupt e => s!"? {exprText e}"
  | .mustBeNormal e => s!"! {exprText e}"
  | .closure _ params _ _ => s!"a closure of {params.length}"

def exprsText : List Expr → List String
  | [] => []
  | e :: es => exprText e :: exprsText es

def condText : Cond → String
  | .is a b => s!"{exprText a} is {exprText b}"
  | .isOneOf a bs => s!"{exprText a} is one of {commas (exprsText bs)}"
  | .isA a _ => s!"{exprText a} is of the type"
  | .compare op a b => s!"{exprText a} {compareText op} {exprText b}"
  | .not c => s!"not ({condText c})"
  | .and cs => s!"all of ({"; ".intercalate (condsText cs)})"
  | .or cs => s!"any of ({"; ".intercalate (condsText cs)})"
  | .implies c d => s!"if {condText c} then {condText d}"
  | .isPresent e => s!"{exprText e} is present"
  | .hasField e f | .hasSlot e f | .hasInternalMethod e f => s!"{exprText e} has [[{nameText f}]]"
  | .contains xs x => s!"{exprText xs} contains {exprText x}"
  | .exists_ x xs c => s!"some {nameText x} of {exprText xs} with {condText c}"
  | .forall_ x xs c => s!"every {nameText x} of {exprText xs} with {condText c}"
  | .existsOne x xs c => s!"exactly one {nameText x} of {exprText xs} with {condText c}"
  | .isInstanceOf n alts => s!"{exprText n} is {commas (alts.map fun a => nameText a.alt)}"
  | .pred p args => s!"{predText p}({commas (exprsText args)})"

def condsText : List Cond → List String
  | [] => []
  | c :: cs => condText c :: condsText cs
end

/-- The words of a step up to its substeps. -/
def stepText : Step → String
  | .let_ _ x e => s!"Let {nameText x} be {exprText e}."
  | .lets _ xs e => s!"Let {commas (xs.map nameText)} be {exprText e}."
  | .set _ t e => s!"Set {exprText t} to {exprText e}."
  | .if_ _ c _ _ => s!"If {condText c}, …"
  | .while_ _ c _ => s!"Repeat, while {condText c}, …"
  | .until_ _ c _ => s!"Repeat, until {condText c}, …"
  | .repeat_ .. => "Repeat, …"
  | .forEach _ x xs _ => s!"For each {nameText x} of {exprText xs}, …"
  | .return_ _ e => s!"Return {exprText e}."
  | .throw_ _ e => s!"Throw a {nameText e} exception."
  | .assert _ c => s!"Assert: {condText c}."
  | .claim _ => "Assert: …"
  | .perform _ e => s!"Perform {exprText e}."
  | .break_ _ => "Break."
  | .continue_ _ => "Continue."
  | .act _ a args => s!"{actionText a}({commas (exprsText args)})."
  | .note _ => "NOTE: …"

def pathOf : Step → StepPath
  | .let_ p .. | .lets p .. | .set p .. | .if_ p .. | .while_ p .. | .until_ p .. | .repeat_ p .. | .forEach p .. | .return_ p .. | .throw_ p .. | .assert p .. | .claim p | .perform p .. |
    .break_ p | .continue_ p | .act p .. | .note p => p

def ruleText : EarlyRule → String
  | .syntaxErrorIf c => s!"It is a Syntax Error if {condText c}."
  | .mustCover n nt => s!"{exprText n} must cover |{nameText nt}|."
  | .when c r => s!"If {condText c}, {ruleText r}"
  | .untranscribed => "not transcribed"

/-! ## Whether anything is called

The order in which two sides are evaluated can only be seen when both call something. -/

mutual
def calls : Expr → Bool
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child .. | .closure .. => false
  | .list items | .record _ _ items | .prim _ items => callsAny items
  | .field e _ => calls e
  | .index e i => calls e || calls i
  | .find .. | .call .. | .method .. | .internalMethod .. | .apply .. | .sdo .. | .returnIfAbrupt _ | .mustBeNormal _ => true

def callsAny : List Expr → Bool
  | [] => false
  | e :: es => calls e || callsAny es
end

/-- Whether the operator gives the same for its operands the other way round (§5.2.6, §22.2.2.1). -/
def commutes : Prim → Bool
  | .add | .mul | .min | .max | .bitAnd | .bitXor | .bitOr | .charSetUnion | .charSetIntersection => true
  | _ => false

/-- The neighbor of a constant: 0 and 1, *true* and *false*, *null* and *undefined*, the two infinities, *+0* for *-0*, and the next number of every other one. -/
def neighbor : Lit → Option Lit
  | .undefined => some .null
  | .null => some .undefined
  | .bool b => some (.bool !b)
  | .number (.rational 1 1) => some (.number (.rational 0 1))
  | .number (.rational n 1) => some (.number (.rational (n + 1) 1))
  | .number .negativeZero => some (.number (.rational 0 1))
  | .number (.infinity n) => some (.number (.infinity !n))
  | .bigint 1 => some (.bigint 0)
  | .bigint n => some (.bigint (n + 1))
  | .math 1 1 => some (.math 0 1)
  | .math n 1 => some (.math (n + 1) 1)
  | .infinity n => some (.infinity !n)
  | .codeUnit u => some (.codeUnit (u + 1))
  | .codePoint u => some (.codePoint (u + 1))
  | _ => none

/-! ## The walk -/

structure Met where
  /-- How many places come before the one to change; `none` when it's behind, or when nothing is to be changed. -/
  left : Option Nat := none
  /-- The places so far, the last one first. -/
  places : List Place := []
  /-- The kinds of those that nothing can tell from the original. -/
  same : List Change := []
  /-- Whether the walk is in what the parser does. -/
  isOfParser : Bool := false

abbrev Walk := StateM Met

/-- A place: `old` is there, and `new` when it is the one to change. -/
def place {α : Type} (change : Change) («at» reached : StepPath) (was now : Unit → String) (old new : α) (asksForAbrupt : Bool := false) (words : List (List Nat) := []) : Walk α := fun m =>
  let places := { change, «at», reached, was, now, asksForAbrupt, isOfParser := m.isOfParser, words } :: m.places
  match m.left with
  | some 0 => (new, { m with left := none, places })
  | some (n + 1) => (old, { m with left := some n, places })
  | none => (old, { m with places })

/-- A walk through something that the parser does, when `is` says so. -/
def ofParser {α : Type} (is : Bool) (walk : Walk α) : Walk α := fun m =>
  let (found, n) := walk { m with isOfParser := is }
  (found, { n with isOfParser := m.isOfParser })

/-- A change that nothing can tell from the original. -/
def noPlace (change : Change) : Walk Unit := modify fun m => { m with same := change :: m.same }

def lit (p : StepPath) (v : Lit) : Walk Lit := match neighbor v with
  | some w => place .neighbor p p (fun _ => litText v) (fun _ => litText w) v w
  | none => pure v

/-- A list with the elements `i` and `i + 1` exchanged. -/
def swapAt {α : Type} : Nat → List α → List α
  | 0, a :: b :: as => b :: a :: as
  | n + 1, a :: as => a :: swapAt n as
  | _, as => as

/-- Two arguments beside each other exchanged. `free` says that their order means nothing. -/
def swaps (p : StepPath) (free : Bool) (all : List Expr) (words : List Expr → String) : (i : Nat) → List Expr → Walk (List Expr)
  | i, a :: b :: rest => do
    if exprText a == exprText b || (free && !(calls a && calls b)) then
      noPlace .exchange
      swaps p free all words (i + 1) (b :: rest)
    else
      let other := swapAt i all
      let there ← place .exchange p p (fun _ => words all) (fun _ => words other) false true
      if there then return other
      swaps p free all words (i + 1) (b :: rest)
  | _, _ => return all

/-- Two sides of an operator exchanged. -/
def sides {α : Type} (p : StepPath) (free : Bool) (make : Expr → Expr → α) (words : α → String) (a b : Expr) : Walk α := do
  if exprText a == exprText b || (free && !(calls a && calls b)) then
    noPlace .exchange
    return make a b
  place .exchange p p (fun _ => words (make a b)) (fun _ => words (make b a)) (make a b) (make b a)

def turned (p : StepPath) (c : Cond) : Walk Cond := place .condition p p (fun _ => condText c) (fun _ => condText (.not c)) c (.not c)

mutual
def ty (p : StepPath) : Ty → Walk Ty
  | .lit v => return .lit (← lit p v)
  | .interval t lo hi => return .interval (← ty p t) (← lit p lo) (← lit p hi)
  | .listOf t => return .listOf (← ty p t)
  | .nonEmptyListOf t => return .nonEmptyListOf (← ty p t)
  | .completion k t => return .completion k (← ty p t)
  | .either ts => return .either (← tys p ts)
  | .butNot t u => return .butNot (← ty p t) (← ty p u)
  | t => return t

def tys (p : StepPath) : List Ty → Walk (List Ty)
  | [] => return []
  | t :: ts => return (← ty p t) :: (← tys p ts)
end

mutual
def expr (p : StepPath) : Expr → Walk Expr
  | .lit v => return .lit (← lit p v)
  | .list items => return .list (← exprs p items)
  | .record schema fields values => return .record schema fields (← exprs p values)
  | .field e f => return .field (← expr p e) f
  | .index e i => return .index (← expr p e) (← expr p i)
  | .call a args => do return .call a (← swaps p false (← exprs p args) (fun es => exprText (.call a es)) 0 args)
  | .method r m args => do
    let r ← expr p r
    return .method r m (← swaps p false (← exprs p args) (fun es => exprText (.method r m es)) 0 args)
  | .internalMethod o m args => do
    let o ← expr p o
    return .internalMethod o m (← swaps p false (← exprs p args) (fun es => exprText (.internalMethod o m es)) 0 args)
  | .apply f args => do
    let f ← expr p f
    return .apply f (← swaps p false (← exprs p args) (fun es => exprText (.apply f es)) 0 args)
  | .sdo op n args => do
    let n ← expr p n
    return .sdo op n (← swaps p false (← exprs p args) (fun es => exprText (.sdo op n es)) 0 args)
  | .prim q args => do return .prim q (← swaps p (commutes q) (← exprs p args) (fun es => exprText (.prim q es)) 0 args)
  | .find x xs c => return .find x (← expr p xs) (← cond p c)
  | .returnIfAbrupt e => do
    let mark ← place .bang p p (fun _ => exprText (.returnIfAbrupt e)) (fun _ => exprText (.mustBeNormal e)) Expr.returnIfAbrupt .mustBeNormal (asksForAbrupt := true)
    return mark (← expr p e)
  | .mustBeNormal e => do
    noPlace .bang
    return .mustBeNormal (← expr p e)
  | .closure job params captures body => return .closure job params captures (← steps body)
  | .var x => return .var x
  | .thisValue => return .thisValue
  | .newTarget => return .newTarget
  | .thisNode => return .thisNode
  | .child nt n => return .child nt n

def exprs (p : StepPath) : List Expr → Walk (List Expr)
  | [] => return []
  | e :: es => return (← expr p e) :: (← exprs p es)

/-- A condition, each part of it, and what it asks about. "not `c`" turned around is `c`, and so is what comes of `c` turned around. -/
def cond (p : StepPath) : Cond → Walk Cond
  | .not c => return .not (← cond p c)
  | .is a b => do turned p (← sides p true .is condText (← expr p a) (← expr p b))
  | .isOneOf a bs => do turned p (.isOneOf (← expr p a) (← exprs p bs))
  | .isA a t => do turned p (.isA (← expr p a) (← ty p t))
  | .compare op a b => do turned p (← sides p (op == .eq || op == .ne) (.compare op) condText (← expr p a) (← expr p b))
  | .and cs => do turned p (.and (← conds p cs))
  | .or cs => do turned p (.or (← conds p cs))
  | .implies c d => do turned p (.implies (← cond p c) (← cond p d))
  | .isPresent e => do turned p (.isPresent (← expr p e))
  | .hasField e f => do turned p (.hasField (← expr p e) f)
  | .hasSlot e f => do turned p (.hasSlot (← expr p e) f)
  | .hasInternalMethod e m => do turned p (.hasInternalMethod (← expr p e) m)
  | .contains xs x => do turned p (.contains (← expr p xs) (← expr p x))
  | .exists_ x xs c => do turned p (.exists_ x (← expr p xs) (← cond p c))
  | .forall_ x xs c => do turned p (.forall_ x (← expr p xs) (← cond p c))
  | .existsOne x xs c => do turned p (.existsOne x (← expr p xs) (← cond p c))
  | .isInstanceOf n alts => do turned p (.isInstanceOf (← expr p n) alts)
  | .pred q args => do turned p (.pred q (← swaps p false (← exprs p args) (fun es => condText (.pred q es)) 0 args))

def conds (p : StepPath) : List Cond → Walk (List Cond)
  | [] => return []
  | c :: cs => return (← cond p c) :: (← conds p cs)

def step : Step → Walk Step
  | .let_ p x e => return .let_ p x (← expr p e)
  | .lets p xs e => return .lets p xs (← expr p e)
  | .set p t e => return .set p (← expr p t) (← expr p e)
  | .if_ p c yes no => return .if_ p (← cond p c) (← steps yes) (← steps no)
  | .while_ p c body => return .while_ p (← cond p c) (← steps body)
  | .until_ p c body => return .until_ p (← cond p c) (← steps body)
  | .repeat_ p body => return .repeat_ p (← steps body)
  | .forEach p x xs body => return .forEach p x (← expr p xs) (← steps body)
  | .return_ p e => return .return_ p (← expr p e)
  | .assert p c => return .assert p (← cond p c)
  | .perform p e => return .perform p (← expr p e)
  | .act p a args => do return .act p a (← swaps p false (← exprs p args) (fun es => stepText (.act p a es)) 0 args)
  | .throw_ p e => return .throw_ p e
  | .claim p => return .claim p
  | .break_ p => return .break_ p
  | .continue_ p => return .continue_ p
  | .note p => return .note p

def steps : List Step → Walk (List Step)
  | [] => return []
  | d :: ds => do
    let silent := match d with | .note _ | .claim _ | .assert .. => true | _ => false
    let kept ← if silent then do noPlace .step; pure true else
      place .step (pathOf d) (pathOf d) (fun _ => stepText d) (fun _ => "") true false
    let moved ← match ds with
      | r :: _ => match r with
        | .return_ .. | .throw_ .. => if silent then do noPlace .return_; pure false else
            place .return_ (pathOf r) (pathOf d) (fun _ => s!"{stepText d} {stepText r}") (fun _ => s!"{stepText r} {stepText d}") false true
        | _ => pure false
      | [] => pure false
    let d ← step d
    let ds ← steps ds
    return match kept, moved, ds with
      | false, _, ds => ds
      | true, true, r :: rest => r :: d :: rest
      | true, _, ds => d :: ds
end

def rule (i : Nat) : EarlyRule → Walk EarlyRule
  | .syntaxErrorIf c => return .syntaxErrorIf (← cond i c)
  | .mustCover n nt => return .mustCover n nt
  | .when c r => return .when (← cond i c) (← rule i r)
  | .untranscribed => return .untranscribed

/-- Whether a rule says what a node must cover, or in which case: the parser finds these errors, for it parses again what is covered (`Lower.ruleStep`). -/
def isOfCover : EarlyRule → Bool
  | .mustCover _ _ => true
  | .when _ r => isOfCover r
  | _ => false

/-- The rules from number `i` on. -/
def rules : (i : Nat) → List EarlyRule → Walk (List EarlyRule)
  | _, [] => return []
  | i, r :: rs => do
    let (kept, r) ← ofParser (isOfCover r) do return (← place .early i i (fun _ => ruleText r) (fun _ => "") true false, ← rule i r)
    let rs ← rules (i + 1) rs
    return if kept then r :: rs else rs

def body : Body → Walk Body
  | .steps ds => return .steps (← steps ds)
  | .hostDefault ds => return .hostDefault (← steps ds)
  | b => return b

/-! ## Productions -/

def descriptiveText : Descriptive → String
  | .anyCodePoint => "any Unicode code point"
  | .idStart => "any Unicode code point with the Unicode property ID_Start"
  | .idContinue => "any Unicode code point with the Unicode property ID_Continue"
  | .spaceSeparator => "any code point in general category Space_Separator"
  | .interval lo hi => s!"any Unicode code point in the inclusive interval from {lo} to {hi}"

def onlyIfText : OnlyIf → String
  | .valueAtMost nt n => s!"the MV of |{nameText nt}| ≤ {n}"
  | .valueAbove nt n => s!"the MV of |{nameText nt}| > {n}"
  | .valueIn nt lo hi => s!"the MV of |{nameText nt}| is in the inclusive interval from {lo} to {hi}"
  | .valueNotIn nt lo hi => s!"the MV of |{nameText nt}| is not in the inclusive interval from {lo} to {hi}"
  | .groupExists nt => s!"the group of |{nameText nt}| exists"

mutual
def symbolText : Symbol → String
  | .terminal cps => s!"`{String.ofList (cps.map Char.ofNat)}`"
  | .nonterminal nt args => s!"{nameText nt}{if args.isEmpty then "" else s!"[{commas (args.map fun a => (match a.mode with | .set => "+" | .unset => "~" | .same => "?") ++ nameText a.param)}]"}"
  | .opt s => s!"{symbolText s} opt"
  | .butNot s excluded => s!"{symbolText s} but not {" or ".intercalate (symbolsText excluded)}"
  | .descriptive d => s!"> {descriptiveText d}"
  | .noLineTerminator => "[no LineTerminator here]"
  | .lookahead b sequences => s!"[lookahead {if b then "∈" else "∉"} \{ {commas (sequencesText sequences)} }]"
  | .lookaheadNonterminal b nt => s!"[lookahead {if b then "∈" else "∉"} {nameText nt}]"
  | .onlyIf c => s!"[but only if {onlyIfText c}]"

def symbolsText : List Symbol → List String
  | [] => []
  | s :: ss => symbolText s :: symbolsText ss

def sequencesText : List (List Symbol) → List String
  | [] => []
  | s :: ss => " ".intercalate (symbolsText s) :: sequencesText ss
end

/-- A symbol without what it leaves out, and a restriction left out. -/
def without? : Symbol → Option (List Symbol)
  | .noLineTerminator | .lookahead .. | .lookaheadNonterminal .. | .onlyIf _ => some []
  | .butNot s _ => some [s]
  | .opt (.butNot s _) => some [.opt s]
  | _ => none

/-- The terminal that some symbols begin with, when they do: a text has it where a parser goes on with them. A semicolon can be inserted instead (§12.10). -/
def next : List Symbol → List (List Nat)
  | .terminal cps :: _ => if cps == [0x3B] then [] else [cps]
  | _ => []

/-- The restrictions of a right-hand side, one after the other. `before` are the terminals in front of these symbols. Up to a restriction a parser goes the same way with and without it, so a text that it makes a difference for has
all of them. Without it the parser goes on with what stands right behind, and with it it doesn't; what comes after that can be missing, where the text is an error then and was none. -/
def symbols (i : Nat) (before : List (List Nat)) : List Symbol → Walk (List Symbol)
  | [] => return []
  | s :: ss => do
    let s ← match without? s with
      | some rest => place .production i i (fun _ => symbolText s) (fun _ => " ".intercalate (symbolsText rest)) [s] rest (words := before ++ if rest.isEmpty then next ss else [])
      | none => pure [s]
    return s ++ (← symbols i (before ++ next s) ss)

/-- The parameters that an alternative asks for, `[+Default]`, are a restriction as well. `words` is what it begins with. -/
def guards (i : Nat) (words : List (List Nat)) : List (Bool × Name) → Walk (List (Bool × Name))
  | [] => return []
  | g :: gs => do
    let kept ← place .production i i (fun _ => s!"[{if g.1 then "+" else "~"}{nameText g.2}]") (fun _ => "") true false (words := words)
    let gs ← guards i words gs
    return if kept then g :: gs else gs

def alternatives : (i : Nat) → List Alternative → Walk (List Alternative)
  | _, [] => return []
  | i, a :: as => do
    let gs ← guards i (next a.symbols) a.guards
    let ss ← symbols i [] a.symbols
    return { a with guards := gs, symbols := ss } :: (← alternatives (i + 1) as)

/-! ## A program -/

/-- What has places: an algorithm that is called by name or that a syntax-directed operation has for some alternatives, or the early error rules of a clause for some alternatives. -/
inductive Part where
  | alg (a : Alg)
  | rule (a : Alg)
  | early (ids : List AlgId) (c : EarlyCase)
  /-- The right-hand sides of a production. -/
  | production (p : Production)

/-- Algorithms that a run goes through under another name: see `known`, and MakeDay (`Lower.everyDay`). -/
def others : List (Name × Name) :=
  [(n%"SameType", n%"SameType, by its steps"), (n%"SameValue", n%"SameValue, by its steps"), (n%"SameValueZero", n%"SameValueZero, by its steps"), (n%"IsStrictlyEqual", n%"IsStrictlyEqual, by its steps"),
    (n%"MakeDay", Lower.everyDay)]

/-- What a run goes through when it comes to a part: algorithms of the machine. The rules for early errors are one for each alternative that they are for. -/
def Part.ids : Part → List AlgId
  | .alg a => a.id :: (others.lookup a.id).toList
  | .rule a => [a.id]
  | .early ids _ => ids
  | .production p => [p.nt]

/-- Whether the parser has to be made again when a part has changed. -/
def Part.isOfParser : Part → Bool
  | .production _ => true
  | .early _ c => c.rules.any isOfCover
  | _ => false

/-- The clause; a production has none of its own here. -/
def Part.clause : Part → ClauseId
  | .alg a | .rule a => a.clause
  | .early _ c => c.clause
  | .production _ => n%"production"

/-- Its name in the record: the clause and the algorithm. -/
def Part.name (part : Part) : String := s!"{nameText part.clause} {nameText (part.ids.headD 0)}"

/-- Two cases that say the same in one clause are one text, which stands for several alternatives. -/
def EarlyCase.isLike (c d : EarlyCase) : Bool := Nat.beq c.clause d.clause && c.rules.map ruleText == d.rules.map ruleText

/-- The parts of a program, each once, in the order of their names. -/
def parts (p : Program) : List Part :=
  let ofRules := NameMap.ofEntries (p.sdos.toList.flatMap fun (_, o) =>
    (o.rules.toList.flatMap fun (_, cases) => cases.map fun c => (c.alg.id, c.alg)) ++ o.otherwise.toList.map fun a => (a.id, a))
  let early := p.earlyErrors.toList.flatMap fun (alt, cases) => cases.zipIdx.map fun (c, i) => (Lower.earlyId alt (i + 1), c)
  p.algs.toList.map (.alg ·.2) ++ ofRules.toList.map (.rule ·.2) ++ (gather early).map (fun (ids, c) => .early ids c) ++ p.productions.toList.map (.production ·.2)
where
  gather (all : List (AlgId × EarlyCase)) : List (List AlgId × EarlyCase) :=
    (all.foldl (fun done (id, c) => if done.any fun x : List AlgId × EarlyCase => EarlyCase.isLike x.2 c then done.map fun (ids, d) => if EarlyCase.isLike d c then (ids ++ [id], d) else (ids, d)
      else ([id], c) :: done) []).reverse

/-- The walk over a part gives the program with that part as the walk has left it. -/
def Part.walk (p : Program) : Part → Walk Program
  | .alg a => do
    let b ← body a.body
    return { p with algs := p.algs.modify (fun a => { a with body := b }) a.id }
  | .rule a => do
    let b ← body a.body
    let change (x : Alg) : Alg := if Nat.beq x.id a.id then { x with body := b } else x
    return { p with sdos := p.sdos.mapWith fun _ o => { o with
      rules := o.rules.mapWith fun _ cases => cases.map fun c => { c with alg := change c.alg }
      otherwise := o.otherwise.map change } }
  | .early _ c => do
    let rs ← rules 1 c.rules
    return { p with earlyErrors := p.earlyErrors.mapWith fun _ cases => cases.map fun d => if EarlyCase.isLike d c then { d with rules := rs } else d }
  | .production q => do
    let alts ← ofParser true (alternatives 1 q.alternatives)
    return { p with productions := p.productions.modify (fun q => { q with alternatives := alts }) q.nt }

/-- The places of a part, in the order of the text, and the kinds of the changes that nothing can tell from the original. -/
def Part.places (part : Part) : List Place × List Change :=
  let m := (part.walk {} {}).2
  (m.places.reverse, m.same)

/-- All that a part says at its places. -/
def Part.words (part : Part) : List String := part.places.1.map fun x => x.was ()

/-- The parts of a program that another one, whose text it adds to, has not, or not so. -/
def partsBeyond (before p : Program) : List Part :=
  let known := NameMap.ofEntries ((parts before).map fun part => (part.ids.headD 0, part.words))
  (parts p).filter fun part => known.find? (part.ids.headD 0) != some part.words

/-- The program with the change number `n`, from 0 on, among those of these parts, with its place and the part that this is in. -/
def mutateIn (p : Program) : List Part → Nat → Option (Program × Part × Place)
  | [], _ => none
  | part :: rest, n =>
    let places := part.places.1
    match places[n]? with
    | some x => some ((part.walk p { left := some n }).1, part, x)
    | none => mutateIn p rest (n - places.length)

/-! ## Steps that lowering knows the result of

A call of SameValue is an expression of the machine (`Lower.sameness?`), so no run comes to the steps of that operation, and a change of them would change nothing. Under another name they are called as every other. -/

/-- The operations that lowering has an expression for, each with the name that it gets. -/
def known : List (Name × Name) :=
  [(n%"SameType", n%"SameType, by its steps"), (n%"SameValue", n%"SameValue, by its steps"), (n%"SameValueZero", n%"SameValueZero, by its steps"), (n%"IsStrictlyEqual", n%"IsStrictlyEqual, by its steps")]

def otherName (f : Name) : Name := (known.lookup f).getD f

mutual
def callsIn : Expr → Expr
  | .call a args => .call (otherName a) (callsInAll args)
  | .list items => .list (callsInAll items)
  | .record schema fields values => .record schema fields (callsInAll values)
  | .field e f => .field (callsIn e) f
  | .index e i => .index (callsIn e) (callsIn i)
  | .method r m args => .method (callsIn r) m (callsInAll args)
  | .internalMethod o m args => .internalMethod (callsIn o) m (callsInAll args)
  | .apply f args => .apply (callsIn f) (callsInAll args)
  | .sdo op n args => .sdo op (callsIn n) (callsInAll args)
  | .prim p args => .prim p (callsInAll args)
  | .find x xs c => .find x (callsIn xs) (callsInCond c)
  | .returnIfAbrupt e => .returnIfAbrupt (callsIn e)
  | .mustBeNormal e => .mustBeNormal (callsIn e)
  | .closure job params captures body => .closure job params captures (callsInSteps body)
  | .var x => .var x
  | .lit v => .lit v
  | .thisValue => .thisValue
  | .newTarget => .newTarget
  | .thisNode => .thisNode
  | .child nt n => .child nt n

def callsInAll : List Expr → List Expr
  | [] => []
  | e :: es => callsIn e :: callsInAll es

def callsInCond : Cond → Cond
  | .is a b => .is (callsIn a) (callsIn b)
  | .isOneOf a bs => .isOneOf (callsIn a) (callsInAll bs)
  | .isA a t => .isA (callsIn a) t
  | .compare op a b => .compare op (callsIn a) (callsIn b)
  | .not c => .not (callsInCond c)
  | .and cs => .and (callsInConds cs)
  | .or cs => .or (callsInConds cs)
  | .implies c d => .implies (callsInCond c) (callsInCond d)
  | .isPresent e => .isPresent (callsIn e)
  | .hasField e f => .hasField (callsIn e) f
  | .hasSlot e f => .hasSlot (callsIn e) f
  | .hasInternalMethod e m => .hasInternalMethod (callsIn e) m
  | .contains xs x => .contains (callsIn xs) (callsIn x)
  | .exists_ x xs c => .exists_ x (callsIn xs) (callsInCond c)
  | .forall_ x xs c => .forall_ x (callsIn xs) (callsInCond c)
  | .existsOne x xs c => .existsOne x (callsIn xs) (callsInCond c)
  | .isInstanceOf n alts => .isInstanceOf (callsIn n) alts
  | .pred p args => .pred p (callsInAll args)

def callsInConds : List Cond → List Cond
  | [] => []
  | c :: cs => callsInCond c :: callsInConds cs

def callsInStep : Step → Step
  | .let_ p x e => .let_ p x (callsIn e)
  | .lets p xs e => .lets p xs (callsIn e)
  | .set p t e => .set p (callsIn t) (callsIn e)
  | .if_ p c yes no => .if_ p (callsInCond c) (callsInSteps yes) (callsInSteps no)
  | .while_ p c body => .while_ p (callsInCond c) (callsInSteps body)
  | .until_ p c body => .until_ p (callsInCond c) (callsInSteps body)
  | .repeat_ p body => .repeat_ p (callsInSteps body)
  | .forEach p x xs body => .forEach p x (callsIn xs) (callsInSteps body)
  | .return_ p e => .return_ p (callsIn e)
  | .assert p c => .assert p (callsInCond c)
  | .perform p e => .perform p (callsIn e)
  | .act p a args => .act p a (callsInAll args)
  | .throw_ p e => .throw_ p e
  | .claim p => .claim p
  | .break_ p => .break_ p
  | .continue_ p => .continue_ p
  | .note p => .note p

def callsInSteps : List Step → List Step
  | [] => []
  | d :: ds => callsInStep d :: callsInSteps ds
end

/-- A program that calls all operations by their steps. -/
def bySteps (p : Program) : Program :=
  let ofAlg (a : Alg) : Alg := match a.body with
    | .steps ds => { a with body := .steps (callsInSteps ds) }
    | .hostDefault ds => { a with body := .hostDefault (callsInSteps ds) }
    | _ => a
  let rec ofRule : EarlyRule → EarlyRule
    | .syntaxErrorIf c => .syntaxErrorIf (callsInCond c)
    | .when c r => .when (callsInCond c) (ofRule r)
    | r => r
  { p with
    algs := NameMap.ofEntries (p.algs.toList.flatMap fun (id, a) => match known.lookup id with
      | some other => [(id, a), (other, { ofAlg a with id := other })]
      | none => [(id, ofAlg a)])
    sdos := p.sdos.mapWith fun _ o => { o with rules := o.rules.mapWith fun _ cases => cases.map fun c => { c with alg := ofAlg c.alg }, otherwise := o.otherwise.map ofAlg }
    earlyErrors := p.earlyErrors.mapWith fun _ cases => cases.map fun c => { c with rules := c.rules.map ofRule } }

/-! ## A number for each step

What the text puts into one step can be many of the program: "the sequence of code points associated with _assignmentOpText_ in the following table" is a question for each row. They have one place in the text, and to know which of
them a run comes to each gets a number of its own here: the number of the step that it is in, and behind it, in 16 bits, which one it is in the algorithm. -/

/-- The bits of a step's number that say which one it is. -/
def numberBits : Nat := 65536

abbrev Numbering := StateM Nat

mutual
def numberExpr (above : Nat) : Expr → Numbering Expr
  | .closure job params captures body => return .closure job params captures (← numberSteps above body)
  | .call a args => return .call a (← numberExprs above args)
  | .list items => return .list (← numberExprs above items)
  | .record schema fields values => return .record schema fields (← numberExprs above values)
  | .field e f => return .field (← numberExpr above e) f
  | .index e i => return .index (← numberExpr above e) (← numberExpr above i)
  | .method r m args => return .method (← numberExpr above r) m (← numberExprs above args)
  | .internalMethod o m args => return .internalMethod (← numberExpr above o) m (← numberExprs above args)
  | .apply f args => return .apply (← numberExpr above f) (← numberExprs above args)
  | .sdo op n args => return .sdo op (← numberExpr above n) (← numberExprs above args)
  | .prim p args => return .prim p (← numberExprs above args)
  | .find x xs c => return .find x (← numberExpr above xs) (← numberCond above c)
  | .returnIfAbrupt e => return .returnIfAbrupt (← numberExpr above e)
  | .mustBeNormal e => return .mustBeNormal (← numberExpr above e)
  | .var x => return .var x
  | .lit v => return .lit v
  | .thisValue => return .thisValue
  | .newTarget => return .newTarget
  | .thisNode => return .thisNode
  | .child nt n => return .child nt n

def numberExprs (above : Nat) : List Expr → Numbering (List Expr)
  | [] => return []
  | e :: es => return (← numberExpr above e) :: (← numberExprs above es)

def numberCond (above : Nat) : Cond → Numbering Cond
  | .is a b => return .is (← numberExpr above a) (← numberExpr above b)
  | .isOneOf a bs => return .isOneOf (← numberExpr above a) (← numberExprs above bs)
  | .isA a t => return .isA (← numberExpr above a) t
  | .compare op a b => return .compare op (← numberExpr above a) (← numberExpr above b)
  | .not c => return .not (← numberCond above c)
  | .and cs => return .and (← numberConds above cs)
  | .or cs => return .or (← numberConds above cs)
  | .implies c d => return .implies (← numberCond above c) (← numberCond above d)
  | .isPresent e => return .isPresent (← numberExpr above e)
  | .hasField e f => return .hasField (← numberExpr above e) f
  | .hasSlot e f => return .hasSlot (← numberExpr above e) f
  | .hasInternalMethod e m => return .hasInternalMethod (← numberExpr above e) m
  | .contains xs x => return .contains (← numberExpr above xs) (← numberExpr above x)
  | .exists_ x xs c => return .exists_ x (← numberExpr above xs) (← numberCond above c)
  | .forall_ x xs c => return .forall_ x (← numberExpr above xs) (← numberCond above c)
  | .existsOne x xs c => return .existsOne x (← numberExpr above xs) (← numberCond above c)
  | .isInstanceOf n alts => return .isInstanceOf (← numberExpr above n) alts
  | .pred p args => return .pred p (← numberExprs above args)

def numberConds (above : Nat) : List Cond → Numbering (List Cond)
  | [] => return []
  | c :: cs => return (← numberCond above c) :: (← numberConds above cs)

def numberStep (above : Nat) (d : Step) : Numbering Step := do
  let n := (← get) + 1
  set n
  let p := above * numberBits + n
  match d with
  | .let_ _ x e => return .let_ p x (← numberExpr p e)
  | .lets _ xs e => return .lets p xs (← numberExpr p e)
  | .set _ t e => return .set p (← numberExpr p t) (← numberExpr p e)
  | .if_ _ c yes no => return .if_ p (← numberCond p c) (← numberSteps p yes) (← numberSteps p no)
  | .while_ _ c body => return .while_ p (← numberCond p c) (← numberSteps p body)
  | .until_ _ c body => return .until_ p (← numberCond p c) (← numberSteps p body)
  | .repeat_ _ body => return .repeat_ p (← numberSteps p body)
  | .forEach _ x xs body => return .forEach p x (← numberExpr p xs) (← numberSteps p body)
  | .return_ _ e => return .return_ p (← numberExpr p e)
  | .assert _ c => return .assert p (← numberCond p c)
  | .perform _ e => return .perform p (← numberExpr p e)
  | .act _ a args => return .act p a (← numberExprs p args)
  | .throw_ _ e => return .throw_ p e
  | .claim _ => return .claim p
  | .break_ _ => return .break_ p
  | .continue_ _ => return .continue_ p
  | .note _ => return .note p

def numberSteps (above : Nat) : List Step → Numbering (List Step)
  | [] => return []
  | d :: ds => return (← numberStep above d) :: (← numberSteps above ds)
end

/-- An algorithm whose steps have their numbers in place of their places in the text. -/
def numberAlg (a : Alg) : Alg := match a.body with
  | .steps ds => { a with body := .steps ((numberSteps 0 ds).run' 0) }
  | .hostDefault ds => { a with body := .hostDefault ((numberSteps 0 ds).run' 0) }
  | _ => a

/-- A program with such algorithms. It has the same places as the one of the text, in the same order. -/
def numbered (p : Program) : Program := { p with
  algs := p.algs.mapWith fun _ a => numberAlg a
  sdos := p.sdos.mapWith fun _ o => { o with rules := o.rules.mapWith fun _ cases => cases.map fun c => { c with alg := numberAlg c.alg }, otherwise := o.otherwise.map numberAlg } }

/-- The step that a numbered one is in, 0 for none. -/
def stepAbove (n : StepPath) : StepPath := n / numberBits

end Ecma.Mutation
