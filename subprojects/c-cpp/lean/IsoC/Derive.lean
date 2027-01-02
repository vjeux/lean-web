import Std.Data.HashMap
import Std.Data.HashSet
import IsoC.Text

/-!
# Reading by the productions of a grammar

Both languages say what a program looks like by productions: which characters are a token, and which tokens are a declaration (C23 6.1p1, C++23 [syntax]). This is what reads by them, for
any grammar that is given as data, as `Gen/Grammar.lean` has those of the two texts. Of several ways to read on it takes the one that goes on the longest: that's what the text asks for tokens
(C23 6.4.1p4), it gives an `else` to the nearest `if` (C23 6.8.5.2p3), and where neither is meant only one way goes on at all, once one knows which names stand for types. That is no matter of a
production, so a language can keep a context while it is read, and refuse a way by it.

What comes out is a tree, and `Reading.spells` says what it is for a tree to be one by the productions. `Reading.parse` gives no other (`Reading.parse_spells`).
-/

namespace IsoC

/-- What is read by the productions of a grammar. Places count what stands in the input: characters, or tokens. -/
inductive Tree (Rule : Type) where
  /-- What a sign that stands for itself reads, a kind of token, or what the text says in words. -/
  | part (start stop : Nat)
  | node (rule : Rule) (way : Nat) (children : List (Tree Rule))
  /-- Something that can be left out, and is. -/
  | missing
deriving Repr, Inhabited

/-- What a context says of a step. -/
inductive Change (Context : Type) where
  | keep
  | to (context : Context)
  /-- As it was when the rule began. -/
  | back
  | refuse

/-- With what a way can begin: the numbers of its first signs, or with anything. -/
structure Starts where
  keys : Std.HashSet UInt64 := {}
  any : Bool := false
deriving Inhabited

/-- What either of two can begin with. -/
def Starts.union (a b : Starts) : Starts :=
  { keys := b.keys.fold (·.insert ·) a.keys, any := a.any || b.any }

/-- Whether something can begin with a token. -/
def Starts.has (starts : Starts) (key : UInt64) : Bool :=
  starts.any || starts.keys.contains key

/-- What is worked out once for a grammar, by the numbers of its rules. -/
structure Tables where
  starts : Array (Array Starts) := #[]
  /-- Whether nothing at all can be read by a rule. -/
  isEmpty : Array Bool := #[]
  /-- The rules with which each one can begin, each as a bit. -/
  first : Array Nat := #[]
deriving Inhabited

structure Grammar (Rule : Type) where
  rules : Array Rule
  /-- The place of a rule in this list. -/
  number : Rule → Nat
  ways : Rule → List (List (Sign Rule))
  /-- The number of the first thing that a sign reads, by which ways are left out that can't be here. -/
  keyOfWord : String → UInt64
  /-- The same for a rule that is read as one token, whose productions are for its characters. -/
  keyOfToken : Rule → Option UInt64 := fun _ => none

namespace Grammar

variable {Rule : Type}

/-- Whether a sign can be left out or reads nothing. -/
def isEmptySign (isEmpty : Array Bool) (grammar : Grammar Rule) : Sign Rule → Bool
  | .word _ | .prose _ => false
  | .optional _ => true
  | .rule rule => (grammar.keyOfToken rule).isNone && isEmpty.getD (grammar.number rule) false

/-- What a sign of a production can begin with. -/
def startsOfSign (starts : Array Starts) (grammar : Grammar Rule) : Sign Rule → Starts
  | .word text => { keys := Std.HashSet.ofList [grammar.keyOfWord text] }
  | .prose _ => { any := true }
  | .optional inner => startsOfSign starts grammar inner
  | .rule rule =>
    match grammar.keyOfToken rule with
    | some key => { keys := Std.HashSet.ofList [key] }
    | none => starts.getD (grammar.number rule) {}

/-- What a way of a production can begin with: its signs up to the first one that can't be empty. -/
def startsOfWay (isEmpty : Array Bool) (starts : Array Starts) (grammar : Grammar Rule) : List (Sign Rule) → Starts
  | [] => { any := true }
  | sign :: signs =>
    let own := grammar.startsOfSign starts sign
    if grammar.isEmptySign isEmpty sign then own.union (startsOfWay isEmpty starts grammar signs) else own

/-- The rules with which a way can begin, without any other sign in front. -/
def firstOfWay (isEmpty : Array Bool) (grammar : Grammar Rule) : List (Sign Rule) → Nat
  | [] => 0
  | sign :: signs =>
    let rec own : Sign Rule → Nat
      | .rule rule => if (grammar.keyOfToken rule).isSome then 0 else 1 <<< grammar.number rule
      | .optional inner => own inner
      | _ => 0
    if grammar.isEmptySign isEmpty sign then own sign ||| firstOfWay isEmpty grammar signs else own sign

/-- As often as there are rules, or until nothing changes. -/
def settle {α : Type} (same : α → α → Bool) (next : α → α) : Nat → α → α
  | 0, now => now
  | n + 1, now =>
    let new := next now
    if same now new then now else settle same next n new

/-- The tables of a grammar. -/
def tables (grammar : Grammar Rule) : Tables :=
  let count := grammar.rules.size
  let ways := grammar.rules.map grammar.ways
  let isEmpty := settle (· == ·) (fun now => ways.map (·.any (·.all (grammar.isEmptySign now)))) count (.replicate count false)
  let sizes (all : Array Starts) := all.map fun own => (own.keys.size, own.any)
  let starts := settle (fun a b => sizes a == sizes b)
    (fun now => ways.map fun own => own.foldl (fun all way => all.union (grammar.startsOfWay isEmpty now way)) {}) count (.replicate count {})
  let direct := ways.map fun own => own.foldl (fun all way => all ||| grammar.firstOfWay isEmpty way) 0
  let first := settle (· == ·)
    (fun now => now.map fun own => (List.range count).foldl (fun all rule => if own.testBit rule then all ||| now.getD rule 0 else all) own) count direct
  { starts := ways.map fun own => (own.map (grammar.startsOfWay isEmpty starts)).toArray, isEmpty, first }

end Grammar

/-- Something that is read by a grammar. -/
structure Reading (Rule Context : Type) extends Grammar Rule where
  tables : Tables
  /-- How much there is to read. -/
  size : Nat
  key : Nat → UInt64
  /-- Where a sign that stands for itself ends, when it is here. -/
  word : String → Nat → Option Nat
  /-- Where what the text says in words ends, when it is here. -/
  prose : Nat → Nat → Option Nat
  /-- Where a token of this kind ends, when one is here. -/
  token : Rule → Nat → Option Nat := fun _ _ => none
  enter : Rule → Context → Nat → Change Context := fun _ _ _ => .keep
  /-- Behind the sign with this place in a way, which has read this tree. -/
  after : Rule → Nat → Nat → Tree Rule → Context → Nat → Change Context := fun _ _ _ _ _ _ => .keep
  /-- Behind a way that is read, with the context in front of it and the one behind it. -/
  leave : Rule → Nat → List (Tree Rule) → Context → Context → Nat → Change Context := fun _ _ _ _ _ _ => .keep

namespace Reading

variable {Rule Context : Type}

mutual

/-- Where a tree ends that begins at a place, when it is one by the productions for this sign. -/
def spells (lang : Reading Rule Context) [DecidableEq Rule] (sign : Sign Rule) (tree : Tree Rule) (start : Nat) : Option Nat :=
  match sign, tree with
  | .optional _, .missing => some start
  | .optional inner, tree => lang.spells inner tree start
  | .word text, .part begin_ stop => if begin_ = start ∧ lang.word text start = some stop then some stop else none
  | .prose number, .part begin_ stop => if begin_ = start ∧ lang.prose number start = some stop then some stop else none
  | .rule rule, .part begin_ stop =>
    if begin_ = start ∧ (lang.keyOfToken rule).isSome ∧ lang.token rule start = some stop then some stop else none
  | .rule rule, .node own way children =>
    if own = rule ∧ (lang.keyOfToken rule).isNone then
      match (lang.ways rule)[way]? with
      | some signs => lang.spellsAll signs children start
      | none => none
    else none
  | _, _ => none
termination_by (sizeOf tree, sizeOf sign)

/-- The same for the signs of a way. -/
def spellsAll (lang : Reading Rule Context) [DecidableEq Rule] (signs : List (Sign Rule)) (trees : List (Tree Rule)) (start : Nat) : Option Nat :=
  match signs, trees with
  | [], [] => some start
  | sign :: signs, tree :: trees =>
    match lang.spells sign tree start with
    | some next => lang.spellsAll signs trees next
    | none => none
  | _, _ => none
termination_by (sizeOf trees, 0)

end

/-- What was read, and the context behind it with its number: the same number is the same context. -/
structure Found (Rule Context : Type) where
  tree : Tree Rule
  stop : Nat
  context : Context
  version : Nat

structure Memo (Rule Context : Type) where
  /-- By the number of a rule, its place and the number of its context. -/
  found : Std.HashMap (Nat × Nat × Nat) (Option (Found Rule Context)) := {}
  version : Nat := 1
  /-- Rules that can begin with themselves, and are being read at a place. -/
  growing : List (Nat × Nat) := []
  /-- The last place at which something was asked for and not there, and by which rule. -/
  furthest : Nat := 0
  asked : Option Rule := none

/-- Reading, with what has been found so far. -/
abbrev ReadM (Rule Context : Type) := StateM (Memo Rule Context)

/-- The context behind a step; none when it refuses it. -/
def change (begun now : Context × Nat) : Change Context → ReadM Rule Context (Option (Context × Nat))
  | .keep => pure (some now)
  | .back => pure (some begun)
  | .refuse => pure none
  | .to context => modifyGet fun memo => (some (context, memo.version), { memo with version := memo.version + 1 })

/-- Nothing can be read here. The furthest such place is the one that a message names. -/
def miss {α : Type} (rule : Rule) (at_ : Nat) : ReadM Rule Context (Option α) :=
  modifyGet fun memo => (none, if memo.furthest < at_ ∨ memo.asked.isNone then { memo with furthest := at_, asked := some rule } else memo)

mutual

/-- The longest that a rule can read here. -/
def readRule (lang : Reading Rule Context) (fuel : Nat) (rule : Rule) (at_ : Nat) (context : Context) (version : Nat) : ReadM Rule Context (Option (Found Rule Context)) :=
  match fuel with
  | 0 => pure none
  | fuel + 1 => do
    if (lang.keyOfToken rule).isSome then
      match lang.token rule at_ with
      | some stop => return some ⟨.part at_ stop, stop, context, version⟩
      | none => miss rule at_
    else
      let number := lang.number rule
      let key := (number, at_, version)
      if let some known := (← get).found[key]? then
        return known
      let first := lang.tables.first.getD number 0
      -- Rules that are growing here, and with which this one can begin: what it reads is another thing the next time, so that nobody keeps it.
      let growing := (← get).growing.filter fun (other, place) => place == at_ && first.testBit other
      let isInside := growing.any fun (other, _) => (lang.tables.first.getD other 0).testBit number
      if first.testBit number && !isInside then
        -- It can begin with itself: first without that, and then again with what was read, as long as there is more.
        modify fun memo => { memo with found := memo.found.insert key none, growing := (number, at_) :: memo.growing }
        let found ← lang.grow fuel rule at_ context version none
        modify fun memo => { memo with growing := memo.growing.tail }
        return found
      let found ← lang.readWays fuel rule at_ context version 0 (lang.ways rule) none
      if growing.isEmpty then
        modify fun memo => { memo with found := memo.found.insert key found }
      return found

/-- A rule that begins with itself is read again with the longest that was found so far as its beginning, as long as that gets longer. -/
def grow (lang : Reading Rule Context) (fuel : Nat) (rule : Rule) (at_ : Nat) (context : Context) (version : Nat) (before : Option (Found Rule Context)) :
    ReadM Rule Context (Option (Found Rule Context)) :=
  match fuel with
  | 0 => pure before
  | fuel + 1 => do
    let found ← lang.readWays fuel rule at_ context version 0 (lang.ways rule) none
    match found, before with
    | none, _ => return before
    | some new, some old =>
      if new.stop ≤ old.stop then return before
      modify fun memo => { memo with found := memo.found.insert (lang.number rule, at_, version) (some new) }
      lang.grow fuel rule at_ context version (some new)
    | some new, none =>
      modify fun memo => { memo with found := memo.found.insert (lang.number rule, at_, version) (some new) }
      lang.grow fuel rule at_ context version (some new)

/-- The longest of these ways; the first one of several that are as long. -/
def readWays (lang : Reading Rule Context) (fuel : Nat) (rule : Rule) (at_ : Nat) (context : Context) (version way : Nat) (ways : List (List (Sign Rule))) (best : Option (Found Rule Context)) :
    ReadM Rule Context (Option (Found Rule Context)) :=
  match fuel, ways with
  | 0, _ | _, [] => pure best
  | fuel + 1, signs :: ways => do
    let starts := (lang.tables.starts.getD (lang.number rule) #[]).getD way {}
    if !starts.has (lang.key at_) then
      let _ ← (miss rule at_ : ReadM Rule Context (Option Unit))
      lang.readWays fuel rule at_ context version (way + 1) ways best
    else
      let found ←
        match ← change (context, version) (context, version) (lang.enter rule context at_) with
        | none => pure none
        | some now => lang.readSigns fuel rule way 0 signs at_ (context, version) now []
      let isLonger : Bool := match found, best with
        | some new, some old => old.stop < new.stop
        | some _, none => true
        | none, _ => false
      lang.readWays fuel rule at_ context version (way + 1) ways (if isLonger then found else best)

/-- The signs of a way one behind the other. -/
def readSigns (lang : Reading Rule Context) (fuel : Nat) (rule : Rule) (way index : Nat) (signs : List (Sign Rule)) (at_ : Nat) (begun now : Context × Nat) (before : List (Tree Rule)) :
    ReadM Rule Context (Option (Found Rule Context)) :=
  match fuel, signs with
  | 0, _ => pure none
  | _, [] => do
    let children := before.reverse
    match ← change begun now (lang.leave rule way children begun.1 now.1 at_) with
    | none => miss rule at_
    | some (context, version) => return some ⟨.node rule way children, at_, context, version⟩
  | fuel + 1, sign :: signs => do
    let goOn (tree : Tree Rule) (stop : Nat) (now : Context × Nat) : ReadM Rule Context (Option (Found Rule Context)) := do
      match ← change begun now (lang.after rule way index tree now.1 stop) with
      | none => miss rule at_
      | some now => lang.readSigns fuel rule way (index + 1) signs stop begun now (tree :: before)
    match sign with
    | .optional inner =>
      if let some own ← lang.readSign fuel rule inner at_ now then
        if let some found ← goOn own.tree own.stop (own.context, own.version) then
          return some found
      goOn .missing at_ now
    | sign =>
      match ← lang.readSign fuel rule sign at_ now with
      | some own => goOn own.tree own.stop (own.context, own.version)
      | none => return none

/-- One sign of a way. -/
def readSign (lang : Reading Rule Context) (fuel : Nat) (rule : Rule) (sign : Sign Rule) (at_ : Nat) (now : Context × Nat) : ReadM Rule Context (Option (Found Rule Context)) :=
  match fuel with
  | 0 => pure none
  | fuel + 1 =>
    let part (stop : Option Nat) : ReadM Rule Context (Option (Found Rule Context)) :=
      match stop with
      | some stop => pure (some ⟨.part at_ stop, stop, now.1, now.2⟩)
      | none => miss rule at_
    match sign with
    | .word text => part (lang.word text at_)
    | .prose number => part (lang.prose number at_)
    | .rule own => lang.readRule fuel own at_ now.1 now.2
    | .optional inner => lang.readSign fuel rule inner at_ now

end

/-- Why something can't be read: the last place at which something else was asked for, and the rule that did. -/
structure Mistake (Rule : Type) where
  place : Nat
  rule : Option Rule

/-- The longest that a rule can read from a place on, with the context behind it. -/
def parseFrom (lang : Reading Rule Context) [DecidableEq Rule] (rule : Rule) (start : Nat) (context : Context) : Except (Mistake Rule) (Tree Rule × Nat × Context) :=
  let (found, memo) := lang.readRule (256 * (lang.size + 8)) rule start context 0 {}
  match found with
  | some own => if lang.spells (.rule rule) own.tree start = some own.stop then .ok (own.tree, own.stop, own.context) else .error ⟨memo.furthest, memo.asked⟩
  | none => .error ⟨memo.furthest, memo.asked⟩

/-- All of the input by a rule. -/
def parse (lang : Reading Rule Context) [DecidableEq Rule] (rule : Rule) (context : Context) : Except (Mistake Rule) (Tree Rule × Context) :=
  let (found, memo) := lang.readRule (256 * (lang.size + 8)) rule 0 context 0 {}
  match found with
  | some own => if lang.spells (.rule rule) own.tree 0 = some lang.size then .ok (own.tree, own.context) else .error ⟨memo.furthest, memo.asked⟩
  | none => .error ⟨memo.furthest, memo.asked⟩

/-- spec 072 FR8: what is read is a tree by the productions, and has all of the input. -/
theorem parse_spells [DecidableEq Rule] {lang : Reading Rule Context} {rule : Rule} {context after : Context} {tree : Tree Rule}
    (read : lang.parse rule context = .ok (tree, after)) : lang.spells (.rule rule) tree 0 = some lang.size := by
  unfold parse at read
  split at read
  split at read
  · split at read
    · simp only [Except.ok.injEq, Prod.mk.injEq] at read
      rename_i spelled
      exact read.1 ▸ spelled
    · simp at read
  · simp at read

end Reading

end IsoC
