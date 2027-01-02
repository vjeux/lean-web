import Codecs.Notation.State
import Codecs.Notation.Tree

/-!
# Code: a program whose names are resolved

`Codecs.Notation.Link` turns the trees of a text into this, and `Num.eval`, `Ref.eval` and `Cmd.run` say what it means (spec 068 FR21). A variable is a place in
the state and no longer a name, and a number that is only looked up or calculated is apart from what changes the state: a function that an
expression calls runs before it, and leaves what it gives in a variable of its own. A decoder goes through this code for each sample, and nothing of
it is made while it runs.

Everything ends: code is run by its structure, a function that is called may call others one level less deep, and a loop ends at the latest after `turns` turns.
-/

namespace Codecs.Notation

/-- A calculation with one number. -/
inductive One where
  | minus | not | flip | abs
deriving Repr, DecidableEq

/-- A calculation with two. -/
inductive Two where
  | times | over | mod | plus | minus | left | right
  | lt | le | gt | ge | eq | ne
  | bitAnd | bitXor | bitOr
  | min | max
deriving Repr, DecidableEq

/-- [H.264: 5.2/5; VP9: 4.2/3; 4.4/3] -/
@[inline] def One.op : One → Int → Int
  | .minus, a => - a
  | .not, a => truth (a == 0)
  | .flip, a => ~~~ a
  | .abs, a => if a < 0 then - a else a

/-- [H.264: 5.1/2, 3; 5.3/2 to 7; VP9: 4.1/1 to 3; 4.3/1 to 6] -/
@[inline] def Two.op : Two → Int → Int → Int
  | .times, a, b => a * b
  | .over, a, b => quotient a b
  | .mod, a, b => remainder a b
  | .plus, a, b => a + b
  | .minus, a, b => a - b
  | .left, a, b => shiftLeft a b
  | .right, a, b => shiftRight a b
  | .lt, a, b => truth (a < b)
  | .le, a, b => truth (a ≤ b)
  | .gt, a, b => truth (a > b)
  | .ge, a, b => truth (a ≥ b)
  | .eq, a, b => truth (a = b)
  | .ne, a, b => truth (a ≠ b)
  | .bitAnd, a, b => andBits a b
  | .bitXor, a, b => xorBits a b
  | .bitOr, a, b => orBits a b
  | .min, a, b => if a ≤ b then a else b
  | .max, a, b => if a ≥ b then a else b

/-- What is calculated with something that is not there: nothing, but for zero times it, for that is zero whatever number it is. Filters look at samples
beside a block that are not decoded yet, and take them zero times (AV1 §7.11.3.4 for a copy inside of a frame). -/
def Two.without (op : Two) (a b : Int) : Int := if op = .times && (a = 0 || b = 0) then 0 else nothing

/-- An array that is a variable: of the function that runs, or of all functions. -/
inductive Home where
  | own (x : Nat)
  | shared (x : Nat)
deriving Repr, DecidableEq, Inhabited

mutual
/-- A number that is looked up or calculated, and changes nothing. -/
inductive Num where
  | constant (n : Int)
  /-- A variable of the function that runs, or one of all functions. -/
  | own (x : Nat)
  | shared (x : Nat)
  | one (op : One) (a : Num)
  | two (op : Two) (a b : Num)
  /-- `a && b` and `a || b`: the second one is only looked at when the first one does not decide. -/
  | and (a b : Num)
  | or (a b : Num)
  /-- `c ? a : b` -/
  | choice (c a b : Num)
  /-- A number of an array. -/
  | item (a : Ref) (i : Num)
  /-- Whether two arrays have the same numbers. -/
  | same (a b : Ref)
  /-- Whether a number is there: what is written has it, and what is not is nothing. -/
  | there (a : Num)
  /-- The number of the next bit of the input. -/
  | position
  /-- The bit with this number. -/
  | bitAt (a : Num)
  /-- How many items an array has. -/
  | length (a : Ref)
  /-- Numbers of arrays that are variables or tables, without looking up the arrays above them one by one. -/
  | ownItem (x : Nat) (i : Num)
  | sharedItem (x : Nat) (i : Num)
  | sharedItem2 (x : Nat) (i j : Num)
  | sharedItem3 (x : Nat) (i j k : Num)
  | tableItem (a : Arr) (i : Num)
  | tableItem2 (a : Arr) (i j : Num)
/-- An array that is looked up. -/
inductive Ref where
  | own (x : Nat)
  | shared (x : Nat)
  | table (a : Arr)
  | item (a : Ref) (i : Num)
  | choice (c : Num) (a b : Ref)
  /-- `{ a, b }` -/
  | numbers (all : List Num)
  | arrays (all : List Ref)
  /-- The array with zero in the last place of each array of numbers: the counts of probabilities. -/
  | withoutCounts (a : Ref)
  /-- This number in all places. -/
  | every (a : Num)
end

instance : Inhabited Num := ⟨.constant 0⟩
instance : Inhabited Ref := ⟨.own 0⟩

/-- Whether two arrays have the same numbers; nothing when one of them lacks one. [VP9: 4/2/1 to 5] -/
def sameNumbers (a b : Arr) : Int :=
  let (low, items, _) := a.allNumbers
  let (other, others, _) := b.allNumbers
  if items.isEmpty || others.isEmpty || items.contains nothing || others.contains nothing then nothing
  else truth (low == other && items == others)

mutual
/-- [H.264: 5.2/2, 3, 6; VP9: 4.2/1, 2] -/
def Num.eval (s : @& State) : (@& Num) → Int
  | .constant n => n
  | .own x => if h : x < s.numbers.size then s.numbers[x] else nothing
  | .shared x => if h : x < s.sharedNumbers.size then s.sharedNumbers[x] else nothing
  | .one op a =>
    let a := a.eval s
    if a = nothing then nothing else op.op a
  | .two op a b =>
    let a := a.eval s
    let b := b.eval s
    if a = nothing then op.without a b else if b = nothing then op.without a b else op.op a b
  | .and a b =>
    let a := a.eval s
    if a = nothing then nothing else if a = 0 then 0
    else
      let b := b.eval s
      if b = nothing then nothing else truth (b != 0)
  | .or a b =>
    let a := a.eval s
    if a = nothing then nothing else if a = 0 then
      let b := b.eval s
      if b = nothing then nothing else truth (b != 0)
    else 1
  | .choice c a b =>
    let c := c.eval s
    if c = nothing then nothing else if c = 0 then b.eval s else a.eval s
  | .item a i =>
    let a := a.eval s
    let i := i.eval s
    if i = nothing then nothing else a.number i
  | .same a b => sameNumbers (a.eval s) (b.eval s)
  | .there a => truth (a.eval s != nothing)
  | .position => s.position
  | .bitAt a =>
    let a := a.eval s
    if a = nothing || a < 0 then nothing else s.bitAt a.toNat
  | .length a => (a.eval s).length
  | .ownItem x i =>
    let i := i.eval s
    if i = nothing then nothing else if h : x < s.arrays.size then s.arrays[x].number i else nothing
  | .sharedItem x i =>
    let i := i.eval s
    if i = nothing then nothing else if h : x < s.sharedArrays.size then s.sharedArrays[x].number i else nothing
  | .sharedItem2 x i j =>
    let i := i.eval s
    let j := j.eval s
    if i = nothing then nothing else if j = nothing then nothing
    else if h : x < s.sharedArrays.size then (s.sharedArrays[x].array i).number j else nothing
  | .sharedItem3 x i j k =>
    let i := i.eval s
    let j := j.eval s
    let k := k.eval s
    if i = nothing then nothing else if j = nothing then nothing else if k = nothing then nothing
    else if h : x < s.sharedArrays.size then ((s.sharedArrays[x].array i).array j).number k else nothing
  | .tableItem a i =>
    let i := i.eval s
    if i = nothing then nothing else a.number i
  | .tableItem2 a i j =>
    let i := i.eval s
    let j := j.eval s
    if i = nothing then nothing else if j = nothing then nothing else (a.array i).number j
def Ref.eval (s : @& State) : (@& Ref) → Arr
  | .own x => if h : x < s.arrays.size then s.arrays[x] else .empty
  | .shared x => if h : x < s.sharedArrays.size then s.sharedArrays[x] else .empty
  | .table a => a
  | .item a i =>
    let a := a.eval s
    let i := i.eval s
    if i = nothing then .empty else a.array i
  | .choice c a b =>
    let c := c.eval s
    if c = nothing then .empty else if c = 0 then b.eval s else a.eval s
  | .numbers all =>
    let all := evalAll s all
    if all.contains nothing then .empty else .numbers 0 all.toArray nothing
  | .arrays all => .arrays 0 (refsAll s all).toArray .empty
  | .withoutCounts a => (a.eval s).withoutCounts
  | .every a =>
    let a := a.eval s
    if a = nothing then .empty else .every a
/-- The numbers of several, each of which may be nothing. -/
def evalAll (s : @& State) : (@& List Num) → List Int
  | [] => []
  | a :: all => a.eval s :: evalAll s all
/-- Several arrays, each of which may be empty. -/
def refsAll (s : @& State) : (@& List Ref) → List Arr
  | [] => []
  | a :: all => a.eval s :: refsAll s all
end

/-- Where in the text something is. -/
structure Site where
  function : String
  statement : Stmt
deriving Inhabited

/-- What a function is called with. -/
inductive Arg where
  | number (a : Num)
  | array (a : Ref)
  /-- An array that the function may change: it is out of its place while the function runs, and what is left of it goes back. -/
  | reference (home : Home) (indices : List Num)
deriving Inhabited

/-- Where something that a function leaves goes: always to a variable `x` of the function that calls, which is nothing when that is nothing. -/
inductive Target where
  /-- What it gives back, a number or an array. -/
  | number (x : Nat)
  | array (x : Nat)
  /-- Its own variable `y`, an output of the process. -/
  | output (y x : Nat)
  | outputArray (y x : Nat)
deriving Repr, DecidableEq, Inhabited

/-- What changes the state. -/
inductive Cmd where
  | skip
  | seq (a b : Cmd)
  /-- A variable of the function becomes what may be nothing: an output of a process, or what another place has. -/
  | copy (x : Nat) (a : Num)
  | copyArray (x : Nat) (a : Ref)
  /-- A variable becomes what was calculated. -/
  | put (x : Nat) (a : Num) (site : Site)
  | putShared (x : Nat) (a : Num) (site : Site)
  /-- A place of an array becomes what may be nothing when `isCopy`, and else what was calculated. -/
  | putItem (home : Home) (indices : List Num) (a : Num) (isCopy : Bool) (site : Site)
  | copyArrayTo (home : Home) (indices : List Num) (a : Ref) (site : Site)
  | copyShared (x : Nat) (a : Num)
  | putSharedItem (x : Nat) (i a : Num) (isCopy : Bool) (site : Site)
  | putSharedItem2 (x : Nat) (i j a : Num) (isCopy : Bool) (site : Site)
  | putSharedItem3 (x : Nat) (i j k a : Num) (isCopy : Bool) (site : Site)
  | putArray (home : Home) (indices : List Num) (a : Ref) (site : Site)
  /-- Only what the array has goes there. -/
  | putMerged (home : Home) (indices : List Num) (a : Ref) (site : Site)
  /-- Nothing is there any more. -/
  | forget (x : Nat)
  | forgetShared (x : Nat)
  | forgetArray (home : Home) (indices : List Num) (site : Site)
  | require (c : Num) (site : Site)
  | branch (c : Num) (yes no : Cmd) (site : Site)
  /-- `before` runs before each time that the condition is asked. -/
  | loop (before : Cmd) (c : Num) (body next : Cmd) (site : Site)
  /-- The same, but that the first turn asks nothing. -/
  | doLoop (body before : Cmd) (c : Num) (site : Site)
  /-- A function by its number. -/
  | call (f : Nat) (all : List Arg) (targets : List Target)
  | leave
  | give
  | giveNumber (a : Num) (isCopy : Bool) (site : Site)
  | giveArray (a : Ref) (isCopy : Bool) (site : Site)
  /-- The next bit of the input into a variable. -/
  | readBit (x : Nat)
  /-- Go on in the input by so many bits. -/
  | advance (a : Num) (site : Site)
  /-- A frame is shown: these numbers and arrays. -/
  | «show» (numbers : List Num) (arrays : List Ref)
  /-- A number may not be larger than another one, which is a limit of who asks and has this name. -/
  | limit (a most : Num) (name : String) (site : Site)
  | stop (why : Stop)
deriving Inhabited

/-- How often a loop may turn: more often than any input needs. -/
def turns : Nat := 2 ^ 40

/-- Whether an array may have something there. No text needs more places on either side, and an array grows as far as what is written: a number of a damaged
stream does not make it larger than any memory. Nothing is no place. -/
@[inline] def isPlace (i : Int) : Bool := -16777216 < i && i < 16777216

namespace State

def missing (s : State) (site : @& Site) : State := s.stop (.nothing site.function site.statement)

/-- The run ends at an index that no array has: nothing, or one that is out of every reach. -/
def misplaced (s : State) (i : Int) (site : @& Site) : State := if i = nothing then s.missing site else s.stop (.limit "places of an array")

@[inline] def change (s : State) (home : Home) (f : Arr → Arr) : State := match home with
  | .own x => { s with arrays := s.arrays.modify x f }
  | .shared x => { s with sharedArrays := s.sharedArrays.modify x f }

@[inline] def home (s : @& State) : Home → Arr
  | .own x => if h : x < s.arrays.size then s.arrays[x] else .empty
  | .shared x => if h : x < s.sharedArrays.size then s.sharedArrays[x] else .empty

end State

/-- A loop. -/
@[specialize] def turning (question : State → State) (c : @& Num) (body : State → State) (site : @& Site) : (turns : Nat) → State → State
  | 0, s => s.stop (.limit "turns of a loop")
  | n + 1, s =>
    let s := question s
    if s.signal != .on then s
    else
      let v := c.eval s
      if v = nothing then s.missing site
      else if v = 0 then s
      else
        let s := body s
        match s.signal with
        | .on => turning question c body site n s
        | .left => { s with signal := .on }
        | _ => s

/-- The numbers and the arrays that a function is called with, the last ones first, and where its references belong. -/
def arguments : (@& List Arg) → State → List Int → List Arr → List (Nat × Home × List Int) →
    List Int × List Arr × List (Nat × Home × List Int) × State
  | [], s, numbers, arrays, back => (numbers, arrays, back, s)
  | .number a :: all, s, numbers, arrays, back =>
    let v := a.eval s
    arguments all s (v :: numbers) arrays back
  | .array a :: all, s, numbers, arrays, back =>
    let v := a.eval s
    arguments all s numbers (v :: arrays) back
  | .reference home indices :: all, s, numbers, arrays, back =>
    let place := evalAll s indices
    if place.all isPlace then
      let own := (s.home home).arrayAt place
      let s := s.change home (·.changeAt (fun _ => .empty) place)
      arguments all s numbers (own :: arrays) ((arrays.length, home, place) :: back)
    else (numbers, arrays, back, s.stop (.limit "places of an array"))

/-- Put what a function left in its references to where they belong. -/
def giveBack (own : Array Arr) : List (Nat × Home × List Int) → State → State
  | [], s => s
  | (x, home, place) :: all, s => giveBack own all (s.change home (·.changeAt (fun _ => own.getD x .empty) place))

/-- What a function leaves, to the variables that are waiting for it. -/
def receive (value : Int) (array : Arr) (numbers : Array Int) (arrays : Array Arr) : (@& List Target) → State → State
  | [], s => s
  | target :: all, s => receive value array numbers arrays all (match target with
    | .number x => { s with numbers := s.numbers.set! x value }
    | .array x => { s with arrays := s.arrays.set! x array }
    | .output y x => { s with numbers := s.numbers.set! x (numbers.getD y nothing) }
    | .outputArray y x => { s with arrays := s.arrays.set! x (arrays.getD y .empty) })

/-- Run a function with these arguments, its first variables, and then go on with the variables that were there. An argument that is nothing stays that,
and ends the run where the function uses it. -/
def framed (run : State → State) (all : @& List Arg) (targets : @& List Target) (s : State) : State :=
  let (ownNumbers, ownArrays, back, s) := arguments all s [] [] []
  if s.signal = .stopped then s
  else
    let outer := s.numbers
    let outerArrays := s.arrays
    let s := run { s with numbers := ownNumbers.reverse.toArray, arrays := ownArrays.reverse.toArray }
    if s.signal = .stopped then s
    else
      let left := s.arrays
      let leftNumbers := s.numbers
      let value := s.value
      let array := s.array
      let s := giveBack left back
        { s with numbers := outer, arrays := outerArrays, signal := .on, value := nothing, array := .empty }
      receive value array leftNumbers left targets s

/-- What code does. `call` runs a function by its number. -/
def Cmd.run (call : Nat → State → State) : (@& Cmd) → State → State
  | .skip, s => s
  | .seq a b, s =>
    let s := a.run call s
    if s.signal = .on then b.run call s else s
  | .copy x a, s =>
    let v := a.eval s
    { s with numbers := s.numbers.set! x v }
  | .copyArray x a, s =>
    let v := a.eval s
    { s with arrays := s.arrays.set! x v }
  | .put x a site, s =>
    let v := a.eval s
    if v = nothing then s.missing site else { s with numbers := s.numbers.set! x v }
  | .putShared x a site, s =>
    let v := a.eval s
    if v = nothing then s.missing site else { s with sharedNumbers := s.sharedNumbers.set! x v }
  | .putItem home indices a isCopy site, s =>
    let place := evalAll s indices
    let v := a.eval s
    if v = nothing && !isCopy then s.missing site
    else match place.find? (!isPlace ·) with
      | some i => s.misplaced i site
      | none => s.change home (·.putNumberAt v place)
  | .copyArrayTo home indices a site, s =>
    let place := evalAll s indices
    let v := a.eval s
    match place.find? (!isPlace ·) with
    | some i => s.misplaced i site
    | none => s.change home (·.changeAt (fun _ => v) place)
  | .copyShared x a, s =>
    let v := a.eval s
    { s with sharedNumbers := s.sharedNumbers.set! x v }
  | .putSharedItem x i a isCopy site, s =>
    let i := i.eval s
    let v := a.eval s
    if v = nothing && !isCopy then s.missing site
    else if !isPlace i then s.misplaced i site
    else { s with sharedArrays := s.sharedArrays.modify x (·.putNumber i v) }
  | .putSharedItem2 x i j a isCopy site, s =>
    let i := i.eval s
    let j := j.eval s
    let v := a.eval s
    if v = nothing && !isCopy then s.missing site
    else if !isPlace i then s.misplaced i site
    else if !isPlace j then s.misplaced j site
    else { s with sharedArrays := s.sharedArrays.modify x (·.change i (·.putNumber j v)) }
  | .putSharedItem3 x i j k a isCopy site, s =>
    let i := i.eval s
    let j := j.eval s
    let k := k.eval s
    let v := a.eval s
    if v = nothing && !isCopy then s.missing site
    else if !isPlace i then s.misplaced i site
    else if !isPlace j then s.misplaced j site
    else if !isPlace k then s.misplaced k site
    else { s with sharedArrays := s.sharedArrays.modify x (·.change i (·.change j (·.putNumber k v))) }
  | .putArray home indices a site, s =>
    let place := evalAll s indices
    let v := a.eval s
    match v, place.find? (!isPlace ·) with
    | .empty, _ => s.missing site
    | _, some i => s.misplaced i site
    | v, none => s.change home (·.changeAt (fun _ => v) place)
  | .putMerged home indices a site, s =>
    let place := evalAll s indices
    let v := a.eval s
    match place.find? (!isPlace ·) with
    | some i => s.misplaced i site
    | none => s.change home (·.changeAt (·.merge v) place)
  | .forget x, s => { s with numbers := s.numbers.set! x nothing }
  | .forgetShared x, s => { s with sharedNumbers := s.sharedNumbers.set! x nothing }
  | .forgetArray home indices site, s =>
    let place := evalAll s indices
    match place.find? (!isPlace ·) with
    | some i => s.misplaced i site
    | none => s.change home (·.changeAt (fun _ => .empty) place)
  | .require c site, s =>
    let v := c.eval s
    if v = nothing then s.missing site else if v = 0 then s.stop (.refused site.function site.statement) else s
  | .branch c yes no site, s =>
    let v := c.eval s
    if v = nothing then s.missing site else if v = 0 then no.run call s else yes.run call s
  | .loop before c body next site, s =>
    turning (before.run call ·) c (fun s =>
      let s := body.run call s
      if s.signal = .on then next.run call s else s) site turns s
  | .doLoop body before c site, s =>
    let s := body.run call s
    match s.signal with
    | .on => turning (before.run call ·) c (body.run call ·) site turns s
    | .left => { s with signal := .on }
    | _ => s
  | .call f all targets, s => framed (call f) all targets s
  | .leave, s => { s with signal := .left }
  | .give, s => { s with signal := .given }
  | .giveNumber a isCopy site, s =>
    let v := a.eval s
    if v = nothing && !isCopy then s.missing site else { s with signal := .given, value := v }
  | .giveArray a isCopy site, s =>
    let v := a.eval s
    match v, isCopy with
    | .empty, false => s.missing site
    | v, _ => { s with signal := .given, array := v }
  | .readBit x, s => s.readBit x
  | .advance a site, s =>
    let v := a.eval s
    -- A number below 0 goes back, for a decoder that reads ahead (H.264 §9.3.3.2.4).
    if v = nothing || s.position + v < 0 then s.missing site
    else if (s.position + v).toNat > 8 * s.input.size then s.stop .input
    else { s with position := (s.position + v).toNat }
  | .show numbers arrays, s =>
    let numbers := evalAll s numbers
    let arrays := refsAll s arrays
    { s with shown := s.shown.push (numbers, arrays) }
  | .limit a most name site, s =>
    let v := a.eval s
    let most := most.eval s
    if v = nothing || most = nothing then s.missing site else if v > most then s.stop (.limit name) else s
  | .stop why, s => s.stop why

/-- What a function does, and how many numbers and arrays its variables are. -/
structure Body where
  name : String
  numbers : Nat
  arrays : Nat
  run : Cmd
deriving Inhabited

/-- Run a function of a program by its number, which may call others so many levels deep. The state has its arguments; its other variables are nothing
at first. -/
def runs (bodies : Array Body) : (depth : Nat) → (f : Nat) → State → State
  | 0, _, s => s.stop (.limit "functions that call each other")
  | depth + 1, f, s =>
    if h : f < bodies.size then
      let own := bodies[f]
      let more := own.numbers - s.numbers.size
      let moreArrays := own.arrays - s.arrays.size
      own.run.run (runs bodies depth) { s with
        numbers := s.numbers ++ Array.replicate more nothing
        arrays := s.arrays ++ Array.replicate moreArrays Arr.empty }
    else s.stop (.unsupported "a function without a number")

end Codecs.Notation
