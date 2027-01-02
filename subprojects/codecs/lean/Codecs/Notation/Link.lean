import Codecs.Notation.Code
import Codecs.Notation.Program
import Codecs.Notation.Signs
import Std.Data.HashMap

/-!
# From trees to code

What the names of a text stand for, and what its statements do (spec 068 FR21).

- **Operands go from the left to the right.** A function that an expression calls runs before the expression is calculated. So what stands to the left of the call and can
  change is looked up before it, into a variable of its own.
- **`&&`, `||` and `? :`** run what they need alone.
- **A function that only gives back a value**, such as `Clip3`, is calculated where it is called.
- **A name that is nothing** is an error with the function that has it. A function that is called and that nobody has ends the run, as `unsupported`.
-/

namespace Codecs.Notation

/-- What a name stands for. -/
inductive Slot where
  | number (x : Nat)
  | array (x levels : Nat)
  | sharedNumber (x : Nat)
  | sharedArray (x levels : Nat)
  | table (own : Arr) (levels : Nat)
  | constant (own : Int)
deriving Inhabited

/-- A function as others call it. -/
structure Callee where
  number : Nat
  parameters : List Parameter
  gives : Option Nat
  /-- The outputs of a process: each is one of its own variables, or one that is shared. -/
  outputs : List (String × Slot) := []
  /-- What it gives, when that is all that it does: its parameters are its first variables. -/
  value : Option Num := none
deriving Inhabited

structure Names where
  /-- The function that has them. -/
  function : String := ""
  slots : Std.HashMap String Slot := {}
  callees : Std.HashMap String Callee := {}
  /-- `Program.forgets` -/
  forgets : Bool := false

/-- What an expression is. -/
inductive Value where
  | number (a : Num)
  | array (levels : Nat) (a : Ref)
  | none

/-- What is made of a function so far. -/
structure Making where
  /-- What runs before the expression that is read, the last one first. -/
  before : List Cmd := []
  /-- How many variables are in use, and the most that were. -/
  numbers : Nat
  arrays : Nat
  mostNumbers : Nat := numbers
  mostArrays : Nat := arrays
  /-- The variables that the function has by name. The others are written once, and stay as they are. -/
  named : Nat := numbers

abbrev Make := StateT Making (Except String)

namespace Make

def emit (c : Cmd) : Make Unit := modify fun m => { m with before := c :: m.before }

def newNumber : Make Nat := do
  let m ← get
  set { m with numbers := m.numbers + 1, mostNumbers := max m.mostNumbers (m.numbers + 1) }
  return m.numbers

def newArray : Make Nat := do
  let m ← get
  set { m with arrays := m.arrays + 1, mostArrays := max m.mostArrays (m.arrays + 1) }
  return m.arrays

/-- What this makes, with what has to run before it apart. -/
def apart {α : Type} (own : Make α) : Make (α × List Cmd) := do
  let before := (← get).before
  modify ({ · with before := [] })
  let a ← own
  let new := (← get).before
  modify ({ · with before })
  return (a, new)

/-- The statement that this makes. The variables of its expressions are free again behind it. -/
def statement (own : Make Cmd) : Make Cmd := do
  let m ← get
  let (c, before) ← apart own
  modify ({ · with numbers := m.numbers, arrays := m.arrays })
  return before.foldl (fun later one => .seq one later) c

end Make

/-- Commands one after the other; `all` has the last one first. -/
def inTurn (all : List Cmd) (last : Cmd) : Cmd := all.foldl (fun later one => .seq one later) last

open Make

/-- A number that no function changes: it need not be looked up before one runs. -/
def isFixed (a : Num) : Make Bool := do
  let m ← get
  return match a with
    | .constant _ => true
    | .own x => x ≥ m.named
    | _ => false

/-- A number in a variable of its own. -/
def saved (a : Num) : Make Num := do
  if ← isFixed a then return a
  let x ← newNumber
  emit (.copy x a)
  return .own x

def savedArray (a : Ref) : Make Ref := do
  let x ← newArray
  emit (.copyArray x a)
  return .own x

def Value.saved : Value → Make Value
  | .number a => .number <$> Notation.saved a
  | .array n a => .array n <$> savedArray a
  | .none => pure .none

/-- What `b` makes, behind `a`: when `b` calls a function, `a` is looked up before that. -/
def behind {α : Type} (a : Value) (b : Make α) : Make (Value × α) := do
  let (b, own) ← apart b
  if own.isEmpty then return (a, b)
  let a ← a.saved
  modify fun m => { m with before := own ++ m.before }
  return (a, b)

def Value.number! : Value → Make Num
  | .number a => pure a
  | .array .. => throw "an array where a number has to be"
  | .none => throw "a function that gives nothing where a number has to be"

/-! ## Numbers and items -/

def Num.oneOf (op : One) : Num → Num
  | .constant n => .constant (op.op n)
  | a => .one op a

def Num.twoOf (op : Two) : Num → Num → Num
  | .constant m, .constant n => .constant (op.op m n)
  | a, b => .two op a b

/-- A number of an array; the usual ones have a shorter way. -/
def Ref.number (a : Ref) (i : Num) : Num := match a with
  | .own x => .ownItem x i
  | .shared x => .sharedItem x i
  | .item (.shared x) h => .sharedItem2 x h i
  | .item (.item (.shared x) g) h => .sharedItem3 x g h i
  | .table a => .tableItem a i
  | .item (.table a) h => .tableItem2 a h i
  | a => .item a i

/-- Whether a value is only looked up, and not calculated. To store such a one is no more than to say it again: nothing stays nothing, and the run goes on
until something is made of it. AV1 looks up samples beside a frame that it then does not need (§7.14.6.2). -/
def Value.isThere : Value → Bool
  | .number a => match a with
    | .own _ | .shared _ | .item .. | .ownItem .. | .sharedItem .. | .sharedItem2 .. | .sharedItem3 .. => true
    | _ => false
  | .array _ _ => true
  | .none => false

/-- What is at `i` of a value. -/
def Value.at (a : Value) (i : Num) : Make Value := match a with
  | .array 0 _ | .number _ | .none => throw "an index of something that is no array"
  | .array 1 a => pure (.number (a.number i))
  | .array (n + 2) a => pure (.array (n + 1) (.item a i))

mutual
/-- A number with these in the place of the variables of its function. -/
def Num.with (all : Array Num) : Num → Num
  | .constant n => .constant n
  | .own x => all.getD x (.own x)
  | .shared x => .shared x
  | .one op a => .one op (a.with all)
  | .two op a b => .two op (a.with all) (b.with all)
  | .and a b => .and (a.with all) (b.with all)
  | .or a b => .or (a.with all) (b.with all)
  | .choice c a b => .choice (c.with all) (a.with all) (b.with all)
  | .item a i => .item (a.with all) (i.with all)
  | .same a b => .same (a.with all) (b.with all)
  | .there a => .there (a.with all)
  | .position => .position
  | .bitAt a => .bitAt (a.with all)
  | .length a => .length (a.with all)
  | .ownItem x i => .ownItem x (i.with all)
  | .sharedItem x i => .sharedItem x (i.with all)
  | .sharedItem2 x i j => .sharedItem2 x (i.with all) (j.with all)
  | .sharedItem3 x i j k => .sharedItem3 x (i.with all) (j.with all) (k.with all)
  | .tableItem a i => .tableItem a (i.with all)
  | .tableItem2 a i j => .tableItem2 a (i.with all) (j.with all)
def Ref.with (all : Array Num) : Ref → Ref
  | .own x => .own x
  | .shared x => .shared x
  | .table a => .table a
  | .item a i => .item (a.with all) (i.with all)
  | .choice c a b => .choice (c.with all) (a.with all) (b.with all)
  | .numbers own => .numbers (Num.withAll all own)
  | .arrays own => .arrays (Ref.withAll all own)
  | .withoutCounts a => .withoutCounts (a.with all)
  | .every a => .every (a.with all)
def Num.withAll (all : Array Num) : List Num → List Num
  | [] => []
  | a :: rest => a.with all :: Num.withAll all rest
def Ref.withAll (all : Array Num) : List Ref → List Ref
  | [] => []
  | a :: rest => a.with all :: Ref.withAll all rest
end

/-! ## Marks -/

def Between.op : Between → Option Two
  | .times => some .times
  | .over => some .over
  | .mod => some .mod
  | .plus => some .plus
  | .minus => some .minus
  | .left => some .left
  | .right => some .right
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .eq => some .eq
  | .ne => some .ne
  | .bitAnd => some .bitAnd
  | .bitXor => some .bitXor
  | .bitOr => some .bitOr
  | .real | .and | .or => none

/-- [H.264: 5.5/2, 5, 6; VP9: 4.5/1, 4, 5] -/
def Assign.op : Assign → Option Two
  | .is => none
  | .plus => some .plus
  | .minus => some .minus
  | .times => some .times
  | .bitOr => some .bitOr
  | .bitAnd => some .bitAnd
  | .bitXor => some .bitXor
  | .left => some .left
  | .right => some .right

def Before.op : Before → One
  | .minus => .minus
  | .not => .not
  | .flip => .flip

/-- `a mark b` for two values. -/
def Between.code (mark : Between) : Value → Value → Make Value
  | .array m a, .array n b =>
    if m != 1 || n != 1 then throw "arrays of several levels are compared" else
    match mark with
    | .eq => pure (.number (.same a b))
    | .ne => pure (.number (.one .not (.same a b)))
    | _ => throw "a calculation with arrays"
  | a, b => do
    let a ← a.number!
    let b ← b.number!
    match mark.op with
    | some op => pure (.number (Num.twoOf op a b))
    | none => throw "`÷`, which no process of a decoder has"

/-! ## Places -/

/-- A variable, or a place in an array. -/
structure Place where
  slot : Slot
  indices : List Num
  /-- `Program.forgets` -/
  forgets : Bool := false
deriving Inhabited

namespace Place

def value (p : Place) : Make Value := do
  let own : Value := match p.slot with
    | .number x => .number (.own x)
    | .sharedNumber x => .number (.shared x)
    | .constant n => .number (.constant n)
    | .array x n => .array n (.own x)
    | .sharedArray x n => .array n (.shared x)
    | .table own n => .array n (.table own)
  p.indices.foldlM (·.at ·) own

/-- The array that has the place, with the indices of it. -/
def home (p : Place) : Make (Home × Nat) := match p.slot with
  | .array x n => pure (.own x, n - p.indices.length)
  | .sharedArray x n => pure (.shared x, n - p.indices.length)
  | .table .. | .constant _ => throw "a table or a constant is written"
  | _ => throw (if p.indices.isEmpty then "a number where an array has to be" else "an index of a number")

/-- Put a value there. A copy may be nothing. -/
def put (p : Place) (v : Value) (site : Site) (isCopy : Bool := false) : Make Cmd := do
  match v, p.slot, p.indices with
  | .none, _, _ => throw "a function that gives nothing is stored"
  | .number a, .number x, [] => return if isCopy then .copy x a else .put x a site
  | .number a, .sharedNumber x, [] => return if isCopy then .copyShared x a else .putShared x a site
  | .number a, .sharedArray x 1, [i] => return .putSharedItem x i a isCopy site
  | .number a, .sharedArray x 2, [i, j] => return .putSharedItem2 x i j a isCopy site
  | .number a, .sharedArray x 3, [i, j, k] => return .putSharedItem3 x i j k a isCopy site
  | .number a, _, _ => do
    let (home, levels) ← p.home
    if levels != 0 then throw "a number is stored where an array is"
    return .putItem home p.indices a isCopy site
  | .array n a, _, _ => do
    let (home, levels) ← p.home
    if levels != n then throw "an array is stored where one with other levels is"
    return if isCopy then .copyArrayTo home p.indices a site else .putArray home p.indices a site

/-- Nothing is there any more. -/
def forget (p : Place) (site : Site) : Make Cmd := do
  match p.slot, p.indices with
  | .number x, [] => return .forget x
  | .sharedNumber x, [] => return .forgetShared x
  | _, _ => do
    let (home, levels) ← p.home
    if levels = 0 then
      if !p.forgets then throw "one number of an array is forgotten"
      return .putItem home p.indices (.constant nothing) true site
    return .forgetArray home p.indices site

end Place

/-- How a name of a syntax element is called as the function that reads it by its symbols: `S()` stands beside it. -/
def symbolOf (element : String) : String := "S " ++ element

/-- The name that an expression begins with. -/
def Expr.base? : Expr → Option String
  | .name x => some x
  | .at a _ => a.base?
  | _ => none

/-! ## Expressions -/

/-- What a function leaves, in new variables: what it gives back, or an output of a process. -/
def Callee.left (callee : Callee) (output : Option String) : Make (Value × List Target) := do
  match output with
  | none => match callee.gives with
    | none => return (.none, [])
    | some 0 => do
      let x ← newNumber
      return (.number (.own x), [.number x])
    | some n => do
      let x ← newArray
      return (.array n (.own x), [.array x])
  | some name => match callee.outputs.lookup name with
    | some (.number y) => do
      let x ← newNumber
      return (.number (.own x), [.output y x])
    | some (.array y n) => do
      let x ← newArray
      return (.array n (.own x), [.outputArray y x])
    | some (.sharedNumber y) => return (.number (.shared y), [])
    | some (.sharedArray y n) => return (.array n (.shared y), [])
    | _ => throw s!"a process has no output {name}"

/-- What a function gives, whose arguments are made. A process with one output gives that. -/
def called (names : Names) (f : String) (callee : Callee) (all : List Arg) : Make Value := do
  if let some value := callee.value then
    -- It is calculated here, and may look at an argument several times.
    let own ← all.mapM fun one => match one with
      | .number a => do
        match a with
        | .shared _ | .own _ | .constant _ => pure a
        | a => saved a
      | _ => throw s!"{names.function}: {f} takes numbers"
    return .number (value.with own.toArray)
  let (value, targets) ← callee.left (match callee.outputs with | [(name, _)] => some name | _ => none)
  emit (.call callee.number all targets)
  return value

/-- What is there without a function of a text: the input, and what the texts have as formulas. -/
def primitive (f : String) (all : List Value) (site : Site) : Make (Option Value) := do
  match f, all with
  | "read_bit", [] =>
    let x ← newNumber
    emit (.readBit x)
    return some (.number (.own x))
  | "get_position", [] => return some (.number .position)
  | "bit_at", [a] => return some (.number (.bitAt (← a.number!)))
  | "length", [.array _ a] => return some (.number (.length a))
  | "advance", [a] =>
    emit (.advance (← a.number!) site)
    return some .none
  | "without_counts", [.array n a] => return some (.array n (.withoutCounts a))
  | "show", all =>
    emit (.show (all.filterMap fun one => match one with | .number a => some a | _ => none)
      (all.filterMap fun one => match one with | .array _ a => some a | _ => none))
    return some .none
  | "Abs", [a] => return some (.number (Num.oneOf .abs (← a.number!)))
  | "Min", [a, b] => return some (.number (Num.twoOf .min (← a.number!) (← b.number!)))
  | "Max", [a, b] => return some (.number (Num.twoOf .max (← a.number!) (← b.number!)))
  | _, _ => return none

/-- Whether `primitive` has it. -/
def isPrimitive (f : String) : Bool :=
  f ∈ ["read_bit", "get_position", "bit_at", "length", "advance", "without_counts", "show", "Abs", "Min", "Max"]

mutual
/-- [H.264: 5.5/3, 4; VP9: 4.5/2/1, 2; 4.5/3/1, 2] -/
def Expr.code (names : Names) (site : Site) : Expr → Make Value
  | .num n => pure (.number (.constant n))
  | .decimal .. => throw "a number with a point, which no process of a decoder has"
  | .paren e => e.code names site
  | .before mark e => do
    let a ← (← e.code names site).number!
    return .number (Num.oneOf mark.op a)
  | .between .and a b => do
    let a ← (← a.code names site).number!
    let (b, own) ← apart (do (← b.code names site).number!)
    if own.isEmpty then return .number (.and a b)
    let x ← newNumber
    emit (.put x (.two .ne a (.constant 0)) site)
    emit (.branch (.own x) (inTurn own (.put x (.two .ne b (.constant 0)) site)) .skip site)
    return .number (.own x)
  | .between .or a b => do
    let a ← (← a.code names site).number!
    let (b, own) ← apart (do (← b.code names site).number!)
    if own.isEmpty then return .number (.or a b)
    let x ← newNumber
    emit (.put x (.two .ne a (.constant 0)) site)
    emit (.branch (.own x) .skip (inTurn own (.put x (.two .ne b (.constant 0)) site)) site)
    return .number (.own x)
  | .between mark a b => do
    let a ← a.code names site
    let (a, b) ← behind a (b.code names site)
    mark.code a b
  | .there e => do
    let a ← (← e.code names site).number!
    return .number (.there a)
  | .every _ => throw "an array that is the same everywhere in the middle of an expression"
  | .choice c a b => do
    let c ← (← c.code names site).number!
    let (a, ownA) ← apart (a.code names site)
    let (b, ownB) ← apart (b.code names site)
    match a, b with
    | .number a, .number b =>
      if ownA.isEmpty && ownB.isEmpty then return .number (.choice c a b)
      let x ← newNumber
      emit (.branch c (inTurn ownA (.put x a site)) (inTurn ownB (.put x b site)) site)
      return .number (.own x)
    | .array m a, .array n b =>
      if m != n then throw "a choice between arrays with other levels"
      if ownA.isEmpty && ownB.isEmpty then return .array n (.choice c a b)
      let x ← newArray
      emit (.branch c (inTurn ownA (.putArray (.own x) [] a site)) (inTurn ownB (.putArray (.own x) [] b site)) site)
      return .array n (.own x)
    | _, _ => throw "a choice between values of other kinds"
  | .name x => match names.slots[x]? with
    | some slot => Place.value { slot, indices := [] }
    | none => throw s!"nobody says what {x} is"
  | .at a i => do
    let a ← a.code names site
    let (a, i) ← behind a (do (← i.code names site).number!)
    a.at i
  | .after e up => do
    let p ← Expr.place names site e
    let x ← newNumber
    emit (.put x (← (← p.value).number!) site)
    emit (← p.put (.number (.two (if up then .plus else .minus) (.own x) (.constant 1))) site)
    return .number (.own x)
  | .set a b => do
    let v ← b.code names site
    let v ← v.saved
    emit (← (← Expr.place names site a).put v site)
    return v
  | .list all => do
    let own ← Expr.codes names site all
    match own with
    | .array n _ :: _ =>
      let own ← own.mapM fun one => match one with
        | .array m a => if m = n then pure a else throw "a list with things of other levels"
        | _ => throw "a list with a number beside an array"
      return .array (n + 1) (.arrays own)
    | _ => return .array 1 (.numbers (← own.mapM (·.number!)))
  | .call f all => do
    if isPrimitive f then
      let own ← Expr.codes names site all
      let some value ← primitive f own site | throw s!"{f} with {all.length} arguments"
      return value
    if f = "limit" then
      let [a, most] ← Expr.codes names site all | throw "a limit is of one number"
      emit (.limit (← a.number!) (← most.number!) (((all.getLast?).bind Expr.base?).getD f) site)
      return .none
    match names.callees[f]? with
    | none =>
      emit (.stop (.unsupported f))
      -- Nobody knows what it gives; nothing behind it runs.
      return .number (.constant 0)
    | some callee =>
      if all.length != callee.parameters.length then throw s!"{f} takes {callee.parameters.length} arguments"
      let own ← Expr.arguments names site f callee.parameters all
      called names f callee own
def Expr.codes (names : Names) (site : Site) : List Expr → Make (List Value)
  | [] => pure []
  | e :: all => do
    let a ← e.code names site
    let (a, all) ← behind a (Expr.codes names site all)
    return a :: all
/-- The place that an expression is. -/
def Expr.place (names : Names) (site : Site) : Expr → Make Place
  | .name x => match names.slots[x]? with
    | some slot => pure { slot, indices := [], forgets := names.forgets }
    | none => throw s!"nobody says what {x} is"
  | .at a i => do
    let p ← Expr.place names site a
    let i ← (← i.code names site).number!
    return { p with indices := p.indices ++ [i] }
  | _ => throw "a value in the place of a variable"
def Expr.arguments (names : Names) (site : Site) (f : String) : List Parameter → List Expr → Make (List Arg)
  | parameter :: parameters, e :: all => do
    if parameter.isReference then
      let p ← Expr.place names site e
      let (home, levels) ← p.home
      if levels != parameter.levels then throw s!"an argument of {f} has other levels"
      return .reference home p.indices :: (← Expr.arguments names site f parameters all)
    let a ← e.code names site
    let (a, all) ← behind a (Expr.arguments names site f parameters all)
    match a, parameter.levels with
    | .number a, 0 => return .number a :: all
    | .array m a, n => if m = n then return .array a :: all else throw s!"an argument of {f} has other levels"
    | _, _ => throw s!"an argument of {f} is of another kind"
  | _, _ => pure []
end

/-! ## Statements -/

/-- Where the outputs of a process go. What goes to a variable of the function that invokes it goes there at once, and stays nothing if it is. -/
def outputs (names : Names) (site : Site) (callee : Callee) : List Output → Make (List Target × List Cmd)
  | [] => return ([], [])
  | o :: all => do
    let (value, targets) ← callee.left o.name
    let p ← Expr.place names site o.to
    let store ← match value, p.slot, p.indices, o.merged with
      | .number a, .number x, [], _ => pure (.copy x a)
      | .array n a, .array x m, [], false =>
        if n = m then pure (.copyArray x a) else throw "an output with other levels"
      | .array n a, _, _, true => do
        let (home, levels) ← p.home
        if levels != n then throw "an output with other levels"
        pure (.putMerged home p.indices a site)
      | .number a, _, _, _ => p.put (.number a) site (isCopy := p.forgets)
      | value, _, _, _ => p.put value site
    let (others, rest) ← outputs names site callee all
    return (targets ++ others, store :: rest)

mutual
/-- What a statement does, in a function that gives back such a value. -/
def Stmt.code (names : Names) (gives : Option Nat) : Stmt → Make Cmd
  | .skip => pure .skip
  | .step (.after e up) => statement do
    let site := { function := names.function, statement := .step (.after e up) }
    let p ← Expr.place names site e
    let v ← (← p.value).number!
    p.put (.number (.two (if up then .plus else .minus) v (.constant 1))) site
  | .step e => statement do
    let _ ← e.code names { function := names.function, statement := .step e }
    return .skip
  | .assign a .is (.every b) => statement do
    let site := { function := names.function, statement := .assign a .is (.every b) }
    let v ← (← b.code names site).number!
    let p ← Expr.place names site a
    let (home, levels) ← p.home
    if levels = 0 then throw "a number is the same everywhere"
    return .putArray home p.indices (.every v) site
  | .invoke process inputs own => statement do
    let site := { function := names.function, statement := .invoke process inputs own }
    let some callee := names.callees[process]? | throw s!"there is no {process}"
    if inputs.length != callee.parameters.length then throw s!"{process} takes {callee.parameters.length} inputs"
    let all ← Expr.arguments names site process callee.parameters inputs
    let (targets, stores) ← outputs names site callee own
    return .seq (.call callee.number all targets) (stores.foldr .seq .skip)
  | .require c => statement do
    let site := { function := names.function, statement := .require c }
    return .require (← (← c.code names site).number!) site
  | .copy a b => statement do
    let site := { function := names.function, statement := .copy a b }
    let v ← b.code names site
    let (v, p) ← behind v (Expr.place names site a)
    p.put v site (isCopy := true)
  | .forget e => statement do
    let site := { function := names.function, statement := .forget e }
    (← Expr.place names site e).forget site
  | .assign a mark b => statement do
    let site := { function := names.function, statement := .assign a mark b }
    let v ← b.code names site
    let (v, p) ← behind v (Expr.place names site a)
    match mark.op with
    | none => p.put v site (isCopy := v.isThere)
    | some op =>
      let old ← (← p.value).number!
      p.put (.number (Num.twoOf op old (← v.number!))) site
  -- How it is read is not said, and it is no more than the bytes that follow: whoever does not know them passes over them.
  | .read _ none => pure .skip
  | .read e (some how) => statement do
    let site := { function := names.function, statement := .read e (some how) }
    let v ← match how with
      | .call "S" [] =>
        let some x := e.base? | throw "a syntax element without a name"
        let f := symbolOf x
        match names.callees[f]? with
        | none =>
          emit (.stop (.unsupported f))
          pure (Value.number (.constant 0))
        | some callee =>
          -- What decides about a symbol are the variables of the function that reads it.
          let own ← callee.parameters.mapM fun one => do
            let some slot := names.slots[one.name]? | throw s!"{f} asks for {one.name}, which is not here"
            match ← Place.value { slot, indices := [] } with
            | .number a => pure (Arg.number a)
            | .array n a => if n = one.levels then pure (Arg.array a) else throw s!"{f} asks for {one.name} with other levels"
            | .none => throw "a variable that is none"
          called names f callee own
      | how => how.code names site
    let (v, p) ← behind v (Expr.place names site e)
    p.put v site
  | .block all => Stmt.codes names gives all
  | .said place all => Stmt.codes { names with function := place } gives all
  | .branch c yes no => do
    let site := { function := names.function, statement := .branch c .skip .skip }
    let yes ← yes.code names gives
    let no ← no.code names gives
    statement do return .branch (← (← c.code names site).number!) yes no site
  | .whileLoop c body => do
    let site := { function := names.function, statement := .whileLoop c .skip }
    let body ← body.code names gives
    let (c, before) ← apart (do (← c.code names site).number!)
    return .loop (inTurn before .skip) c body .skip site
  | .doLoop body c => do
    let site := { function := names.function, statement := .doLoop .skip c }
    let body ← body.code names gives
    let (c, before) ← apart (do (← c.code names site).number!)
    return .doLoop body (inTurn before .skip) c site
  | .forLoop first c next body => do
    let site := { function := names.function, statement := .forLoop .skip c .skip .skip }
    let first ← first.code names gives
    let next ← next.code names gives
    let body ← body.code names gives
    let (c, before) ← apart (do (← c.code names site).number!)
    return .seq first (.loop (inTurn before .skip) c body next site)
  | .leave => pure .leave
  | .give none => pure .give
  | .give (some e) => statement do
    let site := { function := names.function, statement := .give (some e) }
    match ← e.code names site, gives with
    | .number a, some 0 => return .giveNumber a false site
    | .array m a, some n =>
      if m = n then return .giveArray a false site else throw "it gives back an array with other levels"
    | _, _ => throw "it gives back another kind of value than it says"
def Stmt.codes (names : Names) (gives : Option Nat) : List Stmt → Make Cmd
  | [] => pure .skip
  | [one] => one.code names gives
  | one :: all => do return .seq (← one.code names gives) (← Stmt.codes names gives all)
end

/-- The code without what is asked at these places of the text: a run can go on behind a question that failed. -/
def Cmd.without (isOut : String → Bool) : Cmd → Cmd
  | .seq a b => .seq (a.without isOut) (b.without isOut)
  | .require c site => if isOut site.function then .skip else .require c site
  | .branch c yes no site => .branch c (yes.without isOut) (no.without isOut) site
  | .loop before c body next site => .loop (before.without isOut) c (body.without isOut) (next.without isOut) site
  | .doLoop body before c site => .doLoop (body.without isOut) (before.without isOut) c site
  | c => c

/-! ## Programs -/

/-- Where variables are, one after the other: the number of numbers and of arrays, and each name with its slot. -/
def placed (shared : Bool) : List Variable → (numbers arrays : Nat) → List (String × Slot) → Nat × Nat × List (String × Slot)
  | [], numbers, arrays, slots => (numbers, arrays, slots)
  | v :: rest, numbers, arrays, slots =>
    if v.levels = 0 then
      placed shared rest (numbers + 1) arrays ((v.name, if shared then .sharedNumber numbers else .number numbers) :: slots)
    else placed shared rest numbers (arrays + 1) ((v.name, if shared then .sharedArray arrays v.levels else .array arrays v.levels) :: slots)

/-- What an expression of constants is. -/
def constantValue (names : Names) (e : Expr) : Except String Int := do
  let (v, m) ← (e.code names default).run { numbers := 0, arrays := 0 }
  match v, m.before with
  | .number a, [] => return a.eval {}
  | _, _ => throw "it is no constant"

mutual
/-- What a list of constants is, with its levels. -/
def listed (names : Names) : Expr → Except String (Nat × Arr)
  | .list all => do
    let (levels, items) ← listedAll names all
    if levels = 0 then
      let numbers ← constants names all
      if numbers.contains nothing then throw "a table with nothing in it"
      pure (1, .numbers 0 numbers.toArray nothing)
    else pure (levels + 1, .arrays 0 items.toArray .empty)
  | _ => pure (0, .empty)
def listedAll (names : Names) : List Expr → Except String (Nat × List Arr)
  | [] => throw "an empty list"
  | [e] => do
    let (levels, own) ← listed names e
    pure (levels, [own])
  | e :: all => do
    let (levels, own) ← listed names e
    let (others, rest) ← listedAll names all
    if levels != others then throw "a table whose rows are not alike"
    pure (levels, own :: rest)
def constants (names : Names) : List Expr → Except String (List Int)
  | [] => pure []
  | e :: all => do return (← constantValue names e) :: (← constants names all)
end

/-- Rows of rows of numbers, by their sizes. -/
def rowsOf : (sizes : List Nat) → List Int → Arr
  | [], _ => .empty
  | [_], all => .numbers 0 all.toArray nothing
  | size :: sizes, all => .arrays 0 ((parts (sizes.foldl (· * ·) 1) size all).map (rowsOf sizes)).toArray .empty

/-- What a table holds, with its levels. -/
def Table.own (t : Table) (names : Names) : Except String (Nat × Arr) := match t.values with
  | .written e => listed names e
  | .numbers sizes bits least rows => pure (sizes.length, rowsOf sizes (unpackAll bits least (sizes.foldl (· * ·) 1) rows))

/-- The names of constants, tables and shared variables. -/
def Program.names (p : Program) : Except String Names := do
  let mut names : Names := { forgets := p.forgets }
  for c in p.constants do
    match constantValue names c.value with
    | .ok own => names := { names with slots := names.slots.insert c.name (.constant own) }
    | .error why => throw s!"{c.name}: {why}"
  for t in p.tables do
    match t.own names with
    | .ok (levels, own) => names := { names with slots := names.slots.insert t.name (.table own levels) }
    | .error why => throw s!"{t.name}: {why}"
  let (_, _, slots) := placed true p.shared 0 0 []
  for (name, slot) in slots do
    if names.slots.contains name then throw s!"{name} is two things"
    names := { names with slots := names.slots.insert name slot }
  return names

/-- The variables of a function, the parameters first. -/
def Routine.variables (r : Routine) : List Variable := r.parameters.map (·.toVariable) ++ r.locals

/-- What the names in a function are. Its variables hide others with the same name. -/
def Routine.slots (r : Routine) (names : Names) : Except String (Nat × Nat × Std.HashMap String Slot) := do
  let (numbers, arrays, slots) := placed false r.variables 0 0 []
  if slots.length != (Std.HashMap.ofList slots).size then throw s!"{r.function.name}: two variables have one name"
  let outer ← r.outer.mapM fun (own, everywhere) => match names.slots[everywhere]? with
    | some slot => pure (own, slot)
    | none => throw s!"{r.function.name}: {everywhere} is not shared"
  return (numbers, arrays, (slots ++ outer).foldl (fun all (name, slot) => all.insert name slot) names.slots)

/-- What a process does first with an input that the functions beside it see: it is put where they do. -/
def Routine.starts (r : Routine) (names : Names) : List Cmd :=
  let (_, _, own) := placed false r.variables 0 0 []
  r.outer.filterMap fun (name, everywhere) => match own.lookup name, names.slots[everywhere]? with
    | some (.number x), some (.sharedNumber y) => some (.putShared y (.own x) default)
    | some (.array x _), some (.sharedArray y _) => some (.putArray (.shared y) [] (.own x) default)
    | _, _ => none

/-- What a function does. -/
def Routine.code (r : Routine) (names : Names) : Except String Body := do
  let (numbers, arrays, slots) ← r.slots names
  match (Stmt.codes { names with function := r.function.name, slots } r.gives r.body).run { numbers, arrays } with
  | .ok (run, m) =>
    let run := (r.starts names).foldr .seq run
    pure { name := r.function.name, numbers := m.mostNumbers, arrays := m.mostArrays, run }
  | .error why => throw s!"{r.function.section} {r.function.name}: {why}"

/-- The value that is all that code gives, when it does nothing else and has no variable but its parameters. -/
def Cmd.value? : Cmd → Option Num
  | .giveNumber a _ _ => some a
  | .seq (.branch c yes .skip _) rest => do
    let a ← yes.value?
    let b ← rest.value?
    return .choice c a b
  | .branch c yes no _ => do
    let a ← yes.value?
    let b ← no.value?
    return .choice c a b
  | _ => none

/-- The functions as they are called. -/
def Program.callees (p : Program) (names : Names) : Except String (Std.HashMap String Callee) := do
  let mut all : Std.HashMap String Callee := {}
  for (r, number) in p.routines.zipIdx do
    let (_, _, slots) ← r.slots names
    let outputs ← r.outputs.mapM fun name => match slots[name]? with
      | some slot => pure (name, slot)
      | none => throw s!"{r.function.name}: nobody says what its output {name} is"
    if all.contains r.function.name then throw s!"{r.function.name} is there twice"
    all := all.insert r.function.name { number, parameters := r.parameters, gives := r.gives, outputs }
  for (name, process) in p.calls do
    match all[process]? with
    | some callee => all := all.insert name callee
    | none => throw s!"{name} starts {process}, which is not there"
  return all

/-- Those of them that only give back a value are known by that value from now on. Three times, since they can call each other. -/
def Program.withValues (p : Program) (names : Names) : Names :=
  (List.range 3).foldl (init := names) fun names _ => p.routines.foldl (init := names) fun names r =>
    match names.callees[r.function.name]? with
    | some callee =>
      if callee.value.isSome || !r.locals.isEmpty || !r.outputs.isEmpty || r.parameters.any (·.levels != 0) then names else
      match r.code names with
      | .ok body => match body.run.value? with
        | some value =>
          if body.numbers = r.parameters.length then
            { names with callees := names.callees.insert r.function.name { callee with value := some value } }
          else names
        | none => names
      | .error _ => names
    | none => names

/-- A text that can run. -/
structure Linked where
  bodies : Array Body
  names : Names
  start : State

/-- The state with another value in a shared variable, for an array in all its places; none when no such variable has this name. -/
def Linked.set (l : Linked) (x : String) (value : Int) (s : State) : Option State := match l.names.slots[x]? with
  | some (.sharedNumber x) => some { s with sharedNumbers := s.sharedNumbers.set! x value }
  | some (.sharedArray x _) => some { s with sharedArrays := s.sharedArrays.set! x (.every value) }
  | _ => none

/-- Everything that keeps a text from running: each function with why. -/
def Program.problems (p : Program) : List String := match p.names with
  | .error why => [why]
  | .ok names => match p.callees names with
    | .error why => [why]
    | .ok callees => p.routines.filterMap fun r => match r.code { names with callees } with
      | .ok _ => none
      | .error why => some why

/-- A program with its names resolved. -/
def Program.link (p : Program) : Except String Linked := do
  let names ← p.names
  let names := p.withValues { names with callees := ← p.callees names }
  let bodies ← p.routines.mapM (·.code names)
  let (numbers, arrays, _) := placed true p.shared 0 0 []
  let own : Linked := {
    bodies := bodies.toArray, names
    start := { sharedNumbers := Array.replicate numbers nothing, sharedArrays := Array.replicate arrays .empty } }
  let given ← p.given.foldlM (init := own.start) fun s (name, value) => match own.set name value s with
    | some s => pure s
    | none => throw s!"{name} is given a value, and no shared variable"
  return { own with start := given }

namespace Linked

/-- How deep functions may call each other: deeper than any input needs. -/
def depth : Nat := 200

/-- Call a function with numbers. -/
def call (l : Linked) (f : String) (all : List Int) (s : State) : State := match l.names.callees[f]? with
  | some callee =>
    if all.length = callee.parameters.length && callee.parameters.all (·.levels = 0) then
      framed (runs l.bodies depth callee.number) (all.map fun n => .number (.constant n)) [] s
    else s.stop (.unsupported f)
  | none => s.stop (.unsupported f)

/-- What a function of numbers gives back, and the state behind it; none when it gives nothing or does not come to its end. -/
def asked (l : Linked) (f : String) (all : List Int) (s : State) : Option Int × State := match l.names.callees[f]? with
  | some callee =>
    if all.length = callee.parameters.length && callee.parameters.all (·.levels = 0) then
      let own := s.numbers
      -- It leaves that in a variable of who calls it: here in one that is there for this alone.
      let s := framed (runs l.bodies depth callee.number) (all.map fun n => .number (.constant n)) [.number 0] { s with numbers := #[nothing] }
      let value := s.numbers.getD 0 nothing
      (if s.signal = .on && value != nothing then some value else none, { s with numbers := own })
    else (none, s.stop (.unsupported f))
  | none => (none, s.stop (.unsupported f))

/-- What a shared number is, if anything. -/
def number (l : Linked) (x : String) (s : State) : Option Int := match l.names.slots[x]? with
  | some (.sharedNumber x) => s.sharedNumbers[x]?.filter (· != nothing)
  | _ => none

def array (l : Linked) (x : String) (s : State) : Arr := match l.names.slots[x]? with
  | some (.sharedArray x _) => s.sharedArrays.getD x .empty
  | _ => .empty

/-- A shared array with nothing in it any more. -/
def clear (l : Linked) (x : String) (s : State) : State := match l.names.slots[x]? with
  | some (.sharedArray x _) => { s with sharedArrays := s.sharedArrays.set! x .empty }
  | _ => s

/-- spec 068 FR9: what is cleared has nothing in it. -/
theorem array_clear (l : Linked) (x : String) (s : State) : l.array x (l.clear x s) = .empty := by
  unfold array clear
  split
  · simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp only [↓reduceIte]
    split <;> rfl
  · rfl

/-- spec 068 FR9: and stays so when another array is cleared. -/
theorem array_clear_other (l : Linked) (x y : String) (s : State) (h : l.array x s = .empty) : l.array x (l.clear y s) = .empty := by
  unfold array clear at *
  split
  · rename_i a n hx
    simp only [hx] at h
    split
    · simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at *
      split
      · split <;> rfl
      · exact h
    · exact h
  · rfl

end Linked

end Codecs.Notation
