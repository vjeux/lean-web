import Codecs.Notation.Program

/-!
# What a run carries out

A program that notes which of its steps were carried out, and which parts of its conditions held. With it a set of streams says of each sentence of a text whether one of them
needs what is made of it: that something calls the function is not enough for that (spec 006 FR16).

`codecs-notation` numbers the same trees in the same order (`carried.rs`) and knows which sentence each number is. Here nobody has to know it.
-/

namespace Codecs.Notation

/-- The array that has a 1 for each number that is noted: a name that no text has. -/
def noted : String := " noted"

abbrev Numbering := StateM Nat

def nextNumber : Numbering Nat := modifyGet fun n => (n, n + 1)

def Expr.note (n : Nat) : Expr := .set (.at (.name noted) (.num n)) (.num 1)

def Stmt.note (n : Nat) : Stmt := .assign (.at (.name noted) (.num n)) .is (.num 1)

mutual
/-- An expression that notes which side of each choice in it is taken: behind its condition, which stays what it is. -/
def Expr.sided : Expr → Numbering Expr
  | .choice c a b => do
    let (n, m) := (← nextNumber, ← nextNumber)
    let c ← c.sided
    let a ← a.sided
    return .choice (.between .or (.between .and c (.note n)) (.between .and (.note m) (.num 0))) a (← b.sided)
  | .at a i => return .at (← a.sided) (← i.sided)
  | .call f all => return .call f (← Expr.sidedAll all)
  | .paren a => return .paren (← a.sided)
  | .before mark a => return .before mark (← a.sided)
  | .between mark a b => return .between mark (← a.sided) (← b.sided)
  | .set a b => return .set a (← b.sided)
  | .list all => return .list (← Expr.sidedAll all)
  | .every a => return .every (← a.sided)
  | other => return other
def Expr.sidedAll : List Expr → Numbering (List Expr)
  | [] => return []
  | one :: rest => return (← one.sided) :: (← Expr.sidedAll rest)
end

/-- A condition that notes when it holds, and so for each part of it. -/
def Expr.held (e : Expr) : Numbering Expr := do
  let n ← nextNumber
  let own ← match e with
    | .between .and a b => return .between .and (.paren (.between .and (← a.held) (← b.held))) (.note n)
    | .between .or a b => return .between .and (.paren (.between .or (← a.held) (← b.held))) (.note n)
    | .paren a => pure (.paren (← a.held))
    | other => other.sided
  return .between .and own (.note n)

mutual
/-- A statement that notes what of it is carried out: a step behind it, for one that stops the run is not; and a case, or what a loop does, where it begins. -/
def Stmt.noting : Stmt → Numbering Stmt
  | .skip => return .skip
  | .leave => return .leave
  | .give none => return .give none
  | .give (some e) => do
    let n ← nextNumber
    return .block [.note n, .give (some (← e.sided))]
  | .read e (some how) => do
    let n ← nextNumber
    return .block [.read e (some (← how.sided)), .note n]
  | .assign a mark b => do
    let n ← nextNumber
    return .block [.assign a mark (← b.sided), .note n]
  | .step e => do
    let n ← nextNumber
    return .block [.step (← e.sided), .note n]
  | .invoke process inputs outputs => do
    let n ← nextNumber
    return .block [.invoke process (← Expr.sidedAll inputs) outputs, .note n]
  | .block all => return .block (← Stmt.notingAll all)
  | .said place all => do
    let n ← nextNumber
    return .said place ((← Stmt.notingAll all) ++ [.note n])
  | .branch c yes no => do
    let (n, m) := (← nextNumber, ← nextNumber)
    let c ← c.held
    let yes ← yes.noting
    return .branch c (.block [.note n, yes]) (.block [.note m, ← no.noting])
  | .whileLoop c body => do
    let n ← nextNumber
    let c ← c.held
    return .whileLoop c (.block [.note n, ← body.noting])
  | .doLoop body c => do
    let n ← nextNumber
    let c ← c.held
    return .doLoop (.block [.note n, ← body.noting]) c
  | .forLoop first c next body => do
    let n ← nextNumber
    let c ← c.held
    return .forLoop first c next (.block [.note n, ← body.noting])
  | .require c => do
    let n ← nextNumber
    return .block [.require (← c.held), .note n]
  | other => do
    let n ← nextNumber
    return .block [other, .note n]
def Stmt.notingAll : List Stmt → Numbering (List Stmt)
  | [] => return []
  | one :: rest => return (← one.noting) :: (← Stmt.notingAll rest)
end

/-- What a function does: first it notes that it is called. -/
def Routine.noting (r : Routine) : Numbering (List Stmt) := do
  let n ← nextNumber
  return .note n :: (← Stmt.notingAll r.body)

/-- The program that does the same and notes it. -/
def Program.noting (p : Program) : Program :=
  let routines := (p.routines.mapM (m := Numbering) fun r => do
    let body ← r.noting
    return { r with before := [], after := [], function := { r.function with body } }).run' 0
  { p with routines, shared := p.shared ++ [{ name := noted, levels := 1 }] }

/-- Each function with the number that its call has among all, in their order. -/
def Program.firstNumbers (p : Program) : List (String × Nat) :=
  let firsts := p.routines.mapM (m := Numbering) fun r => do
    let first ← get
    let _ ← r.noting
    return (r.function.name, first)
  firsts.run' 0

end Codecs.Notation
