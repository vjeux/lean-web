import EcmaParse.Engine.Items
import EcmaParse.Engine.Tables

/-!
# The engine

Earley's algorithm over a compiled grammar. At each boundary it keeps the items of `Items.lean`,
except the ones that a production has when nothing of it is matched yet: those are the productions
of a set of nonterminals (`mask`), which `CG.preOf` adds in one step. `Exact.lean` proves that the
items kept are the right ones.

An item goes back to the boundary where it began, and from there to those where what waits there began. The others are dropped now and then
(`St.tidy`, `St.tidy_right`): a text of a million digits has a million boundaries, and a number in it goes back to two.

Everything is a structural recursion on lists, or on fuel (spec 011 FR14). `close` has as much fuel as the
work at its boundary can take (`fuel`), so it never runs out: `St.feed_ends` in `Ends.lean` says that the engine
only stops when the input is longer than the tables can index.
-/

namespace EcmaParse

/-- An answer, or why there is none. -/
inductive Res (α : Type) where
  | ok (a : α)
  /-- A nonterminal has two derivations over the same span. -/
  | ambiguous
  /-- More input than the tables can index, which is 2 ^ 63 elements. -/
  | limit
deriving Repr

/-- What later boundaries need of an earlier one: the nonterminals predicted there, and the items
that wait for a nonterminal that begins there. -/
structure Col where
  mask : Nat
  wait : List Thread
deriving Repr, Inhabited

/-- A complete instance of `nt`, begun at boundary `org`. -/
structure Done where
  org  : Nat
  nt   : Nat
  tree : Kid
deriving Repr

/-- For each boundary where an instance of `Cur.done` begins, the set of their nonterminals. -/
abbrev Seen := List (Nat × Nat)

/-- The items at the current boundary, by what they are about to match. -/
structure Cur extends Col where
  scan : List Thread
  done : List Done
  /-- What `done` holds, without the trees. -/
  seen : Seen
deriving Repr, Inhabited

/-- A boundary where the nonterminals in `mask` are predicted and nothing else is known yet. -/
def Cur.start (mask : Nat) : Cur := { mask, wait := [], scan := [], done := [], seen := [] }

namespace Engine

/-- The nonterminals of the instances begun at boundary `org`. -/
def seenAt (org : Nat) : Seen → Nat
  | [] => 0
  | (o, m) :: ss => match Nat.beq org o with
    | true => m
    | false => seenAt org ss

/-- Add an instance of `A` begun at boundary `org`; `none` when there is one already. -/
def mark (org A : Nat) : Seen → Option Seen
  | [] => some [(org, 1 <<< A)]
  | (o, m) :: ss => match Nat.beq org o with
    | true => match hasBit m A with
      | true => none
      | false => some ((o, m ||| 1 <<< A) :: ss)
    | false => match mark org A ss with
      | none => none
      | some ss => some ((o, m) :: ss)

/-- The items of a list that stand before the nonterminal `A`, gone past it, in front of `acc`. -/
def pastN (A : Nat) (t : Kid) : List Thread → List Thread → List Thread
  | [], acc => acc
  | θ :: θs, acc =>
    match θ.rest with
    | .n B :: rest => match Nat.beq A B with
      | true => pastN A t θs (θ.step rest t :: acc)
      | false => pastN A t θs acc
    | _ => pastN A t θs acc

/-- The items of a list that stand before the terminal `a`, gone past it, in front of `acc`. -/
def pastT (a : Nat) (t : Kid) : List Thread → List Thread → List Thread
  | [], acc => acc
  | θ :: θs, acc =>
    match θ.rest with
    | .t b :: rest => match Nat.beq a b with
      | true => pastT a t θs (θ.step rest t :: acc)
      | false => pastT a t θs acc
    | _ => pastT a t θs acc

/-- The productions of a list that are predicted at boundary `org`, gone past their first symbol,
in front of `acc`. -/
def pastFirst (mask org : Nat) (t : Kid) : List Prod → List Thread → List Thread
  | [], acc => acc
  | q :: qs, acc => match hasBit mask q.lhs with
    | true => pastFirst mask org t qs ((fresh q q.lhs org).step q.rhs.tail t :: acc)
    | false => pastFirst mask org t qs acc

/-- The first items of the productions of a list whose nonterminals are not in `old`, in front of
`acc`. -/
def start (old i : Nat) : List Prod → List Thread → List Thread
  | [], acc => acc
  | q :: qs, acc => match hasBit old q.lhs with
    | true => start old i qs acc
    | false => start old i qs (fresh q q.lhs i :: acc)

/-- Every production of a list as the last child of `θ`, in front of `acc`. -/
def startInto (θ : Thread) : List Prod → List Thread → List Thread
  | [], acc => acc
  | q :: qs, acc => startInto θ qs (θ.into q :: acc)

/-- The items that go on when `t`, an instance of `A` begun at boundary `org`, is complete. -/
def returns (C : CG) (cols : Tab Col) (org A : Nat) (t : Kid) (acc : List Thread) : List Thread :=
  match cols.get? org with
  | none => acc
  | some c => pastN A t c.wait (pastFirst c.mask org t (C.startsN A) acc)

/-- Work off the items `todo` at boundary `i`: file each, and add what follows from it without
reading more input. `cols` are the earlier boundaries and `zw` answers the checks at this one. -/
def close (C : CG) (cols : Tab Col) (zw : Nat → List Kid → Bool) (i : Nat) :
    Nat → List Thread → Cur → Res Cur
  | 0, _, _ => .limit
  | _ + 1, [], s => .ok s
  | f + 1, θ :: todo, s =>
    match θ.rest with
    | [] =>
      match mark θ.org θ.nt s.seen with
      | none => .ambiguous
      | some seen =>
        close C cols zw i f (returns C cols θ.org θ.nt θ.tree todo)
          { s with done := ⟨θ.org, θ.nt, θ.tree⟩ :: s.done, seen }
    | .t _ :: _ => close C cols zw i f todo { s with scan := θ :: s.scan }
    | .e r :: rest => close C cols zw i f (θ.step rest (.raw r) :: todo) s
    | .z c :: rest =>
      match zw c θ.kids with
      | true => close C cols zw i f (θ.skip rest :: todo) s
      | false => close C cols zw i f todo s
    | .n A :: rest =>
      match θ.isTail C A rest with
      | true => close C cols zw i f (startInto θ (C.prodsOf A) todo) s
      | false =>
        close C cols zw i f (start s.mask i (C.specOf A) todo)
          { s with wait := θ :: s.wait, mask := s.mask ||| C.preOf A }

/-- The items that go past an input element. -/
def shift (C : CG) (i : Nat) (s : Cur) : List (Nat × Raw) → List Thread
  | [] => []
  | (a, t) :: ts =>
    pastT a (.raw t) s.scan (pastFirst s.mask i (.raw t) (C.startsT a) (shift C i s ts))

/-- The boundaries where the items of a list began, without `i`, in front of `acc`. -/
def orgs (i : Nat) : List Thread → List Nat → List Nat
  | [], acc => acc
  | θ :: θs, acc => match Nat.beq θ.org i with
    | true => orgs i θs acc
    | false => orgs i θs (θ.org :: acc)

/-- Put the boundaries `todo` of `cols` into `kept`, which has `n` of them, with those where what waits there began, and so on. `none`: the
fuel is used up, or one of them is not there. -/
def keep (cols : Tab Col) : Nat → List Nat → Tab Col → Nat → Option (Tab Col × Nat)
  | _, [], kept, n => some (kept, n)
  | 0, _ :: _, _, _ => none
  | f + 1, j :: todo, kept, n =>
    match kept.get? j with
    | some _ => keep cols f todo kept n
    | none => match Tab.fits j, cols.get? j with
      | true, some c => keep cols f (orgs j c.wait todo) (kept.set j c) (n + 1)
      | _, _ => none

/-- The sum of `f` over the numbers below `n`. -/
def sumTo (f : Nat → Nat) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- What an instance that began at boundary `j` leads to when it is complete: at most so many items. -/
def weight (C : CG) (cols : Tab Col) (j : Nat) : Nat :=
  match cols.get? j with
  | none => 0
  | some c => c.wait.length + C.most

/-- More steps than the work at a boundary takes when it begins with `n` items (`close_ends`). `load` is the sum of `weight` over
the boundaries before it: each nonterminal is complete at most once from each of these, and is predicted at most once. -/
def fuel (C : CG) (load n : Nat) : Nat := C.most * (n + C.size * (C.most + load)) + 1

end Engine

/-- The state of a parse after some input: the current boundary, the earlier ones and the items. -/
structure St where
  i    : Nat
  /-- The boundaries before this one that an item can go back to, and others that `tidy` has not dropped yet. -/
  cols : Tab Col
  /-- At least the sum of `Engine.weight` over the boundaries before this one. -/
  load : Nat
  cur  : Cur
  /-- The boundary where `tidy` drops some of `cols` the next time. -/
  next : Nat
deriving Repr, Inhabited

namespace St
open Engine

/-- How many boundaries there can be that nothing goes back to any more, at least. -/
def period : Nat := 1024

/-- Drop the boundaries that no item can go back to any more, now and then. A text of a million digits has as many boundaries, and at each
position a number goes back to two of them. It takes as many steps as boundaries are left, so it is done again when as many more are there. -/
def tidy (s : St) : St :=
  match Nat.blt s.i s.next with
  | true => s
  | false =>
    let todo := orgs s.i s.cur.scan (orgs s.i s.cur.wait [])
    match keep s.cols (todo.length + s.load) todo .nil 0 with
    | some (cols, n) => { s with cols, next := s.i + n + period }
    | none => { s with next := s.i + s.i + period }

/-- The first items for the goals. -/
def goals (C : CG) : List Nat → List Thread × Nat
  | [] => ([], 0)
  | A :: As =>
    let r := goals C As
    (start r.2 0 (C.specOf A) r.1, r.2 ||| C.preOf A)

/-- Begin a parse from the first items `r` for its goals. `zw` answers the checks at the first boundary. -/
def initFrom (C : CG) (r : List Thread × Nat) (zw : Nat → List Kid → Bool) : Res St :=
  match close C .nil zw 0 (fuel C 0 r.1.length) r.1 (.start r.2) with
  | .ok cur => .ok { i := 0, cols := .nil, load := 0, cur, next := period }
  | .ambiguous => .ambiguous
  | .limit => .limit

/-- Begin a parse of any of the nonterminals `As`. -/
def init (C : CG) (As : List Nat) (zw : Nat → List Kid → Bool) : Res St := initFrom C (goals C As) zw

/-- Read one input element. `none`: no production allows it here. `zw` answers the checks at the
boundary after it. -/
def feed (C : CG) (s : St) (k : Tok) (zw : Nat → List Kid → Bool) : Option (Res St) :=
  match shift C s.i s.cur k.terms with
  | [] => none
  | θ :: θs =>
    if Tab.fits s.i then
      let cols := s.cols.set s.i s.cur.toCol
      let load := s.load + (s.cur.wait.length + C.most)
      match close C cols zw (s.i + 1) (fuel C load (θ :: θs).length) (θ :: θs) (.start 0) with
      | .ok cur => some (.ok (tidy { i := s.i + 1, cols, load, cur, next := s.next }))
      | .ambiguous => some .ambiguous
      | .limit => some .limit
    else some .limit

/-- Read a sequence of input elements. `none`: one of them is not allowed. `zw` answers the checks
at each boundary. -/
def feedAll (C : CG) (zw : Nat → Nat → List Kid → Bool) : List Tok → St → Option (Res St)
  | [], s => some (.ok s)
  | k :: ks, s =>
    match feed C s k (zw (s.i + 1)) with
    | some (.ok s') => feedAll C zw ks s'
    | r => r

/-- Is there an instance of `A` over all the input so far? -/
def has (s : St) (A : Nat) : Bool := hasBit (seenAt 0 s.cur.seen) A

/-- The tree of an instance of `A` over all the input so far. -/
def result (s : St) (A : Nat) : Option Raw := find s.cur.done
where
  find : List Done → Option Raw
    | [] => none
    | d :: ds => if Nat.beq d.org 0 && Nat.beq A d.nt then some d.tree.full else find ds

/-- May the terminal `a` come next? -/
def permits (C : CG) (s : St) (a : Nat) : Bool :=
  s.cur.scan.any (fun θ => match θ.rest with | .t b :: _ => Nat.beq a b | _ => false) ||
    (C.startsT a).any fun q => hasBit s.cur.mask q.lhs

end St
end EcmaParse
