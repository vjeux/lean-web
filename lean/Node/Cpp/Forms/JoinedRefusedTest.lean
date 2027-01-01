import Node.Cpp.Std.All

/-! `crates/node-source/tests/joined/refused`, two files as one program, as `cargo run -p node-source -- forms` makes it: change these files or the calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.JoinedRefusedTest

open Node.Cpp

local instance : Surroundings := alone

/-- The place of `sample::Plugin::id`. -/
@[simp] abbrev at_sample_Plugin_id : Nat := 8

/-- How many bytes a `sample::Other` has. -/
@[simp] abbrev size_of_sample_Other : Nat := 16

/-- How many bytes a `sample::Plugin` has. -/
@[simp] abbrev size_of_sample_Plugin : Nat := 16

/-- What is called here and stands elsewhere, of `given`. -/
structure OutsideGiven where
  /-- `a function that others gave` -/
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32

/-- `sample::Plugin::Plugin` -/
def refused.sample_Plugin_Plugin : Ptr → Int32 → M Unit := fun _ _ => unsupported "sample::Plugin::Plugin"

/-- `sample::own` -/
def refused.sample_own : Int32 → M Int32 := fun _ => unsupported "sample::own"

/-- `sample::report` -/
def refused.sample_report : Int32 → M Int32 := fun _ => unsupported "sample::report"

/-- What is called here and stands elsewhere, by whose it is. -/
structure Outside where
  given : OutsideGiven

/-- The calls that a pointer or an object decides. -/
structure Through where
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32
  virtual_ZNK6sample6Plugin4lateEv : Ptr → M Int32

/-- The places from 0 on. -/
def cells_0 : List Object := [
  Node.Cpp.zeros 4]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `sample::log_of_reports`, joined/refused/two.cc:6 -/
def sample.log_of_reports : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :6
  return t1

/-- `sample::own`, joined/refused/two.cc:4 -/
def sample.own (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← mul n' (10 : Int32) -- :4
  return t1

/-- `sample::there`, joined/refused/two.cc:7 -/
def sample.there (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.own n' -- :7
  return t1

/-- `sample::Other::Other`, joined/refused/two.cc:10 -/
def sample.Other.Other_10 (this : Ptr) : M Unit := do
  refused.sample_Plugin_Plugin this (9 : Int32)
  store this (Ptr.code 3)

/-- `sample::Plugin::late`, joined/refused/two.cc:9 -/
def sample.Plugin.late (this : Ptr) : M Int32 := do
  return (3 : Int32) -- :9

/-- `sample::Plugin::ask`, joined/refused/shared.h:5 -/
def sample.Plugin.ask (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Plugin_id) -- :5
  return t1

/-- `sample::Plugin::~Plugin`, joined/refused/shared.h:5 -/
def sample.Plugin.end_Plugin (this : Ptr) : M Unit := do
  store this (Ptr.code 2)

/-- `sample::Other::late`, joined/refused/shared.h:6 -/
def sample.Other.late (this : Ptr) : M Int32 := do
  return (5 : Int32) -- :6

/-- `sample::Other::~Other`, joined/refused/shared.h:6 -/
def sample.Other.end_Other (this : Ptr) : M Unit := do
  store this (Ptr.code 3)
  sample.Plugin.end_Plugin this -- :6

/-- `before`, joined/refused/one.cc:13 -/
def before_ (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.there (1 : Int32) -- :13
  let mut a : Int32 := t1
  let mut t2 : Int32 := (default : Int32)
  if (decide (n' > (3 : Int32))) then
    let t3 : Int32 ← refused.sample_report n'
    let t4 : Int32 ← add a t3
    t2 := t4
  else
    let t5 : Int32 ← sample.log_of_reports
    let t6 : Int32 ← add a t5
    t2 := t6
  let t7 : Int32 := t2
  return t7

/-- `sample::late_of`, joined/refused/one.cc:4 -/
def sample.late_of (through : Through) (p : Ptr) : M Int32 := do
  let mut p' : Ptr := p
  let t1 : Int32 ← through.virtual_ZNK6sample6Plugin4lateEv p' -- :4
  return t1

/-- `decided`, joined/refused/one.cc:12 -/
def decided_2 (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut o : Ptr := Ptr.null -- :12
  if (decide (n' > (3 : Int32))) then
    let t1 : Ptr ← alloc size_of_sample_Other
    sample.Other.Other_10 t1
    let t2 : Ptr := t1
    o := t2
  let mut t3 : Int32 := (default : Int32)
  if (o != Ptr.null) then
    let t4 : Int32 ← sample.late_of through o
    t3 := t4
  else
    t3 := (6 : Int32)
  let t5 : Int32 := t3
  return t5

/-- `begun`, joined/refused/one.cc:11 -/
def begun (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  if (decide (n' > (3 : Int32))) then -- :11
    let p : Ptr ← alloc size_of_sample_Plugin
    refused.sample_Plugin_Plugin p n'
    let t1 : Int32 ← sample.Plugin.ask p
    let t2 : Int32 := t1
    sample.Plugin.end_Plugin p
    return t2
  return (4 : Int32)

/-- `own_there`, joined/refused/one.cc:10 -/
def own_there (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.there n' -- :10
  return t1

/-- `by_itself`, joined/refused/one.cc:9 -/
def by_itself (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut t1 : Int32 := (default : Int32) -- :9
  if (decide (n' > (3 : Int32))) then
    let t2 : Int32 ← refused.sample_own n'
    t1 := t2
  else
    t1 := (2 : Int32)
  let t3 : Int32 := t1
  return t3

/-- `pointed`, joined/refused/one.cc:8 -/
def pointed (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut s : Ptr := (if (decide (n' > (3 : Int32))) then (Ptr.code 0) else (Ptr.code 1)) -- :8
  let t2 : Int32 ← through.byPointer_Int32_Int32 s n'
  return t2

/-- `reported`, joined/refused/one.cc:7 -/
def reported (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut t1 : Int32 := (default : Int32) -- :7
  if (decide (n' > (3 : Int32))) then
    let t2 : Int32 ← refused.sample_report n'
    t1 := t2
  else
    t1 := n'
  let t3 : Int32 := t1
  return t3

/-- `a virtual call of `sample::Plugin::late``, made here -/
def called.virtual_ZNK6sample6Plugin4lateEv (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 2 then
    return (← sample.Plugin.late object)
  if t0 == Ptr.code 3 then
    return (← sample.Other.late object)
  undefined "a virtual function of an object that has none"

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) : M Int32 := do
  if f == Ptr.code 0 then
    return (← refused.sample_report a0)
  if f == Ptr.code 1 then
    return (← sample.there a0)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32 f a0)

/-- One that is too deep never ends. -/
def never : Through where
  byPointer_Int32_Int32 _ _ := stop .forever
  virtual_ZNK6sample6Plugin4lateEv _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (outside : Outside) (through : Thunk Through) : Through where
  byPointer_Int32_Int32 a0 a1 := called.byPointer_Int32_Int32 outside a0 a1
  virtual_ZNK6sample6Plugin4lateEv a0 := called.virtual_ZNK6sample6Plugin4lateEv a0

/-- The calls with so many of them one in the other. -/
def deep (outside : Outside) : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided outside (deep outside n)

def through (outside : Outside) : Through := (deep outside 1099511627776).get

/-- What is done before `main`. -/
def begin_ (outside : Outside) : M Unit := do
  let through := through outside
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls (outside : Outside) : List (String × M String × String) := let through := through outside; [
  ("reported 3", do return shown (← reported (3 : Int32)), "0 3")
  , ("reported 4", do return shown (← reported (4 : Int32)), "unsupported")
  , ("pointed 2", do return shown (← pointed through (2 : Int32)), "0 20")
  , ("pointed 4", do return shown (← pointed through (4 : Int32)), "unsupported")
  , ("by_itself 1", do return shown (← by_itself (1 : Int32)), "0 2")
  , ("by_itself 4", do return shown (← by_itself (4 : Int32)), "unsupported")
  , ("own_there 7", do return shown (← own_there (7 : Int32)), "0 70")
  , ("begun 1", do return shown (← begun (1 : Int32)), "0 4")
  , ("begun 4", do return shown (← begun (4 : Int32)), "unsupported")
  , ("decided 1", do return shown (← decided_2 through (1 : Int32)), "0 6")
  , ("decided 4", do return shown (← decided_2 through (4 : Int32)), "unsupported")
  , ("before 2", do return shown (← before_ (2 : Int32)), "0 10")
  , ("before 4", do return shown (← before_ (4 : Int32)), "unsupported")
]

/-- What a call through a pointer does that leads to none of the program's own functions. -/
def others : Outside := { given := { byPointer_Int32_Int32 := fun _ _ => missing "a function of others" } }

/-- spec 021 FR25: each call gives what the program gives that g++ makes of the two files. -/
def are_as_compiled : Bool := (calls others).all fun (_, call, wanted) => given variables (begin_ others) call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.JoinedRefusedTest
