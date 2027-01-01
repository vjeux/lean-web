import Ecma.Meta.Literal

/-!
# The `link_literal` command

`link_literal Q := ps` defines `Q`, the program that `Notation.Program.link` makes of the list of programs `ps`, with its
tables written out, and proves

`Q.eq_link : Notation.Program.link ps = .ok Q`.

Linking merges the tables of several standards, and the kernel would do that again in every theorem that names the linked
program; `literal_program` has dozens. In a table of `Q`, the value at a name is the term that stands there in the table of
the program it comes from, which for a generated program is one constant. So `Q` is small, and compiled code can use it too.
-/

namespace Ecma.Meta

open Lean Meta Elab Command

/-- What compiled code finds out about a linked program: the shape of its tables, and the lists. -/
structure Shape where
  productions : Notation.NameMap Unit
  algs : Notation.NameMap Unit
  sdos : Notation.NameMap Unit
  earlyErrors : Notation.NameMap Unit
  schemas : Notation.NameMap Unit
  objects : Notation.NameMap Unit
  slots : Notation.NameMap Unit
  tables : Notation.NameMap Unit
  intrinsics : Notation.NameMap Unit
  symbols : List Ecma.Name
  globals : List Notation.PropertyDef
  asBlocks : Notation.NameMap Unit
  members : Notation.NameMap Unit
  abstractMethods : Notation.NameMap Unit

/-- The shape of the linked program, or why the programs do not link. -/
def shape (ps : List Notation.Program) : Except String Shape :=
  let only {α : Type} (t : Notation.NameMap α) : Notation.NameMap Unit := t.mapWith fun _ _ => ()
  match Notation.Program.link ps with
  | .error (.definedTwice x) => .error s!"{Ecma.Name.toString x} is defined twice"
  | .error (.notDeclared x) => .error s!"{Ecma.Name.toString x} has a definition, and no program declares it"
  | .ok p => .ok {
      productions := only p.productions, algs := only p.algs, sdos := only p.sdos
      earlyErrors := only p.earlyErrors, schemas := only p.schemas, objects := only p.objects
      slots := only p.slots, tables := only p.tables, intrinsics := only p.intrinsics
      symbols := p.symbols, globals := p.globals, asBlocks := only p.asBlocks
      members := only p.members, abstractMethods := only p.abstractMethods }

/-! ## Reading terms -/

/-- The number that a closed term is. -/
def numberOf (e : Expr) : MetaM Nat := do
  match ← whnf e with
  | .lit (.natVal n) => return n
  | e => match e.nat? with
    | some n => return n
    | none => throwError "link_literal: expected a name, got{indentExpr e}"

/-- The elements of a closed term that is a list. `fuel` bounds how many there are. -/
def elementsOf : (fuel : Nat) → Expr → MetaM (List Expr)
  | 0, e => throwError "link_literal: too many elements in{indentExpr e}"
  | fuel + 1, e => do
    let e ← whnf e
    if e.isAppOfArity ``List.nil 1 then return []
    unless e.isAppOfArity ``List.cons 3 do throwError "link_literal: expected a list, got{indentExpr e}"
    return e.appFn!.appArg! :: (← elementsOf fuel e.appArg!)

/-- The entries of a closed term that is a table, in front of `rest`, with their values as they stand there. `fuel` bounds the
depth of the table. -/
def entriesOf : (fuel : Nat) → Expr → (rest : List (Nat × Expr)) → MetaM (List (Nat × Expr))
  | 0, e, _ => throwError "link_literal: too deep a table{indentExpr e}"
  | fuel + 1, e, rest => do
    let e ← whnf e
    if e.isAppOfArity ``Notation.NameMap.leaf 1 then return rest
    unless e.isAppOfArity ``Notation.NameMap.node 5 do throwError "link_literal: expected a table, got{indentExpr e}"
    let args := e.getAppArgs
    entriesOf fuel args[3]! ((← numberOf args[1]!, args[2]!) :: (← entriesOf fuel args[4]! rest))

/-! ## The program -/

/-- A constant that the kernel evaluates and compiled code uses. -/
def addCompiled (name : Lean.Name) (type value : Expr) : MetaM Expr := do
  addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  return mkConst name

/-- Defines the program `name` with this shape and proves `name.eq_link`. The list of the programs is the value of the
constant `name.programs`. -/
def linkLiteral (name : Lean.Name) (shape : Except String Shape) : MetaM Unit := do
  let shape ← match shape with
    | .ok shape => pure shape
    | .error why => throwError "link_literal: {why}"
  let list := (← getConstInfo (name ++ `programs)).value!
  let programs ← elementsOf 1000 list
  -- a definition for a host-defined operation is in place of the operation
  let mut fills : List (Nat × Expr) := []
  for p in programs do
    for d in ← elementsOf 100000 (mkApp (mkConst ``Notation.Program.fills) p) do
      fills := (← numberOf (mkApp (mkConst ``Notation.Alg.id) d), d) :: fills
  let table (field : Lean.Name) (type : Expr) (keys : Notation.NameMap Unit) (over : List (Nat × Expr) := []) (both : Expr → Expr → MetaM Expr := fun _ later => pure later) :
      MetaM Expr := do
    let mut values : Std.HashMap Nat Expr := {}
    for p in programs do
      for (k, v) in ← entriesOf 1000 (mkApp (mkConst (``Notation.Program ++ field)) p) [] do
        let v ← match values.get? k with
          | some earlier => both earlier v
          | none => pure v
        values := values.insert k v
    for (k, v) in over do
      values := values.insert k v
    for (k, _) in keys.toList do
      unless values.contains k do throwError "link_literal: no value for {Ecma.Name.toString k} in {field}"
    addCompiled (name ++ field) (mkApp (mkConst ``Notation.NameMap) type)
      (treeExpr type (fun k _ => (values.get? k).getD (mkConst ``Unit.unit)) keys)
  let listOf (type : Expr) := mkApp (mkConst ``List [0]) type
  let pairOf (a b : Expr) := mkApp2 (mkConst ``Prod [0, 0]) a b
  let nameType := mkConst ``Ecma.Name
  let productions ← table `productions (mkConst ``Notation.Production) shape.productions
  let algs ← table `algs (mkConst ``Notation.Alg) shape.algs fills
  let sdos ← table `sdos (mkConst ``Notation.Sdo) shape.sdos
  let earlyErrors ← table `earlyErrors (listOf (mkConst ``Notation.EarlyCase)) shape.earlyErrors
  let schemas ← table `schemas (mkConst ``Notation.Schema) shape.schemas
  let objects ← table `objects (listOf (pairOf nameType nameType)) shape.objects
  let slots ← table `slots (listOf nameType) shape.slots
  let tables ← table `tables (listOf (pairOf (mkConst ``Notation.Lit) (mkConst ``Notation.Lit))) shape.tables
  let intrinsics ← table `intrinsics (mkConst ``Notation.Intrinsic) shape.intrinsics
  let symbols ← addCompiled (name ++ `symbols) (listOf nameType) (toExpr shape.symbols)
  let globals ← addCompiled (name ++ `globals) (listOf (mkConst ``Notation.PropertyDef)) (toExpr shape.globals)
  let asBlocks ← table `asBlocks nameType shape.asBlocks
  -- what two programs say that something has stands together
  let members ← table `members (listOf (mkConst ``Notation.Member)) shape.members (both := fun earlier later => mkAppM ``List.append #[earlier, later])
  let abstractMethods ← table `abstractMethods (listOf nameType) shape.abstractMethods
  let program := mkConst ``Notation.Program
  let noFills := mkApp (mkConst ``List.nil [0]) (mkConst ``Notation.Alg)
  let q ← addCompiled name program (mkAppN (mkConst ``Notation.Program.mk)
    #[productions, algs, sdos, earlyErrors, schemas, objects, slots, tables, symbols, intrinsics, globals, noFills,
      asBlocks, members, abstractMethods])
  let error := mkConst ``Notation.LinkError
  discard (addEvaluated (name ++ `eq_link) (mkApp2 (mkConst ``Except [0, 0]) error program)
    (mkApp (mkConst ``Notation.Program.link) list) (mkApp3 (mkConst ``Except.ok [0, 0]) error program q))

/-- `link_literal Q := ps` defines `Q`, the program that `Notation.Program.link ps` makes, with its tables written out, and
proves `Q.eq_link : Notation.Program.link ps = .ok Q`. The programs do not link: an error, which says why. -/
syntax (name := linkLiteralCommand) "link_literal " ident " := " term : command

elab_rules : command
  | `(link_literal $q := $ps) => do
    let name := (← getCurrNamespace) ++ q.getId
    liftTermElabM (addClosed (name ++ `programs) (mkApp (mkConst ``List [0]) (mkConst ``Notation.Program)) ps)
    elabCommand (← `(run_meta linkLiteral $(quote name) (shape $ps)))

end Ecma.Meta
