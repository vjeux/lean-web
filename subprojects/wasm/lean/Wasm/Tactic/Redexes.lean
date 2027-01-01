import Lean.Elab.Command
import Lean.Elab.Tactic
import Lean.Meta.Constructions
import Wasm.Gen.ExecutionInstructions

/-!
# The rules for one instruction

A rule of the source is about a list of instructions: values, and behind them the instruction that takes them. `redexes` makes of these rules a relation between the values and the instruction, with a constructor for
each rule. `each_rule` and `each_redex` are the two directions of the proof that they are the same rules. So the rules for an instruction are found by what it is, and nobody writes a rule a second time.
-/

namespace Wasm

theorem Ref.toInstr_toVal (r : Ref) : r.toVal.toInstr = r.toInstr := by cases r <;> rfl

namespace Redexes

open Lean Meta Elab Command

/-- A part of the left side: one instruction, or the values of a list. -/
inductive Piece where
  | one (e : Lean.Expr)
  | values (vs : Lean.Expr)

partial def pieces (e : Lean.Expr) : MetaM (Array Piece) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, a, as]) => return #[.one a] ++ (← pieces as)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return (← pieces a) ++ (← pieces b)
  | (``List.map, #[_, _, _, vs]) => return #[.values vs]
  | _ => throwError "a part of a rule that is not read: {e}"

/-- The value that an instruction is. -/
def value (e : Lean.Expr) : MetaM Lean.Expr := do
  match e.getAppFnArgs with
  | (``Val.toInstr, #[v]) => return v
  | (``Ref.toInstr, #[r]) => return mkApp (mkConst ``Ref.toVal) r
  | (.str (.str (.str .anonymous "Wasm") "Instr") c, args) =>
    let name := .str ``Val c
    unless (← getEnv).contains name do throwError "no value: {e}"
    return mkAppN (mkConst name) args
  | _ => throwError "no value: {e}"

def listOf (type : Lean.Expr) (ps : Array Piece) : MetaM Lean.Expr := do
  let nil ← mkAppOptM ``List.nil #[type]
  let mut out : Option Lean.Expr := none
  let mut run : Array Lean.Expr := #[]
  let flush (out : Option Lean.Expr) (run : Array Lean.Expr) : MetaM (Option Lean.Expr) := do
    if run.isEmpty then return out
    let l ← run.foldrM (init := nil) fun a as => mkAppM ``List.cons #[a, as]
    match out with
    | none => return some l
    | some o => return some (← mkAppM ``HAppend.hAppend #[o, l])
  for p in ps do
    match p with
    | .one e => run := run.push (← value e)
    | .values vs =>
      out ← flush out run
      run := #[]
      out := some (← match out with
        | none => pure vs
        | some o => mkAppM ``HAppend.hAppend #[o, vs])
  return (← flush out run).getD nil

/-- The values and the instruction of a left side. -/
def split (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let ps ← pieces e
  let some (.one i) := ps.back? | throwError "no instruction at the end: {e}"
  return (← listOf (mkConst ``Val) ps.pop, i)

structure Rule where
  name : Lean.Name
  /-- The type of the constructor. -/
  type : Lean.Expr

/-- `redexes Name of R₁ R₂ … but c₁ c₂ …`: the relation `Name` with the rules of the others, without those that are named. -/
syntax (name := redexesCommand) "redexes " ident " of " ident+ " but " ident* : command

/-- The conclusion of a rule: the state, the left side, the state and the instructions after it. -/
def conclusion (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let config (c : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    match c.getAppFnArgs with
    | (``Config.mk, #[z, is]) => return (z, is)
    | _ => throwError "no configuration: {c}"
  match e.getAppFnArgs with
  | (``Spec.Step, #[_, _, a, b]) => do
    let (z, l) ← config a
    let (z', r) ← config b
    return (z, l, z', r)
  | (``Spec.Step_read, #[a, r]) => do let (z, l) ← config a; return (z, l, z, r)
  | _ => throwError "no step: {e}"

@[command_elab redexesCommand] def elabRedexes : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  let rels := stx[3].getArgs.map (·.getId)
  let left := stx[5].getArgs.map (·.getId)
  liftTermElabM do
    let host := mkConst ``Host
    let choices := mkConst ``Choices
    let state := mkConst ``State
    let val ← mkAppM ``List #[mkConst ``Val]
    let instr := mkConst ``Instr
    let instrs ← mkAppM ``List #[instr]
    let mut rules : Array Rule := #[]
    let mut seen : Array Lean.Name := #[]
    let indType ← mkArrow host (← mkArrow choices (← mkArrow state (← mkArrow val (← mkArrow instr (← mkArrow state (← mkArrow instrs (mkSort .zero)))))))
    let ind := mkConst name
    for rel in rels do
      let rel ← realizeGlobalConstNoOverloadCore rel
      let some (.inductInfo info) := (← getEnv).find? rel | throwError "no relation: {rel}"
      for c in info.ctors do
        let short := c.getString!
        if left.contains (.mkSimple short) then
          seen := seen.push (.mkSimple short)
          continue
        let type ← inferType (mkConst c)
        let new ← withLocalDeclD `H host fun H => withLocalDeclD `P choices fun P => do
          let args := match rel with
            | ``Spec.Step => #[H, P]
            | ``Spec.Step_pure => #[P]
            | _ => #[]
          forallTelescope (← instantiateForall type args) fun xs out => do
            let (z, l, z', r, extra) ← if rel == ``Spec.Step_pure then do
                let #[_, l, r] := out.getAppArgs | throwError "no rule: {c}"
                let z ← mkFreshExprMVar state
                pure (z, l, z, r, true)
              else do let (z, l, z', r) ← conclusion out; pure (z, l, z', r, false)
            let (vs, i) ← split l
            if extra then
              withLocalDeclD `z state fun z => do
                mkForallFVars (#[H, P, z] ++ xs) (mkAppN ind #[H, P, z, vs, i, z, r])
            else mkForallFVars (#[H, P] ++ xs) (mkAppN ind #[H, P, z, vs, i, z', r])
        -- Everything but `H` and `P` is found from the rest.
        let rec implicit (n : Nat) (e : Lean.Expr) : Lean.Expr := match n, e with
          | n + 1, .forallE x t b _ => .forallE x t (implicit n b) .implicit
          | _, e => e
        rules := rules.push { name := name ++ .mkSimple short, type := implicit 2 (← instantiateMVars new) }
    for n in left do unless seen.contains n do throwError "no rule to leave out: {n}"
    addDecl (.inductDecl [] 2 [{ name, type := indType, ctors := rules.toList.map fun r => { name := r.name, type := r.type } }] false)
    mkRecOn name
    mkCasesOn name

end Redexes

end Wasm

namespace Wasm.Redexes

open Lean Meta Elab Tactic

/-- In the case of a rule, whose name the goal has: the goal is that rule of the source, and its premises are there. -/
elab "each_rule" : tactic => do
  let goal ← getMainGoal
  let tag := (← goal.getTag).eraseMacroScopes
  goal.withContext do
    for (rel, wrap) in [(``Spec.Step_pure, some ``Spec.Step.pure), (``Spec.Step_read, some ``Spec.Step.read), (``Spec.Step, none)] do
      for short in tag.componentsRev do
        unless (← getEnv).contains (rel ++ short) do continue
        let c := mkConst (rel ++ short)
        let (xs, _, _) ← forallMetaTelescope (← inferType c)
        let proof := mkAppN c xs
        let (ys, proof) ← match wrap with
          | none => pure (#[], proof)
          | some w => do
            let w := mkConst w
            let (ys, _, _) ← forallMetaTelescope (← inferType w)
            unless ← isDefEq ys.back! proof do throwError "no step: {proof}"
            pure (ys.pop, mkAppN w ys)
        unless ← isDefEq (← goal.getType) (← inferType proof) do throwError "another step:{indentExpr (← inferType proof)}"
        for x in ys ++ xs do
          unless ← x.mvarId!.isAssigned do
            if ← isProp (← x.mvarId!.getType) then
              unless ← withReducible x.mvarId!.assumptionCore do x.mvarId!.assumption
        goal.assign (← instantiateMVars proof)
        replaceMainGoal []
        return
    throwError "no rule {tag}"

/-- In the case of a rule of the source, whose name the goal has: the rule `R` of the same name has it, where `simps` say how its left side is written. -/
syntax (name := sameRedex) "each_redex " ident " [" ident,* "]" : tactic

@[tactic sameRedex] def evalSameRedex : Tactic := fun stx => do
  let rel ← realizeGlobalConstNoOverload stx[1]
  let simps ← stx[3].getSepArgs.mapM fun s => realizeGlobalConstNoOverload s
  let goal ← getMainGoal
  let tag := (← goal.getTag).eraseMacroScopes
  goal.withContext do
    let env ← getEnv
    let some short := tag.componentsRev.find? fun s => env.contains (rel ++ s) | throwError "no rule {tag}"
    let (`Wasm.Steps.Single, #[H, P, z, l, z', r]) := (← instantiateMVars (← goal.getType)).getAppFnArgs | throwError "no step"
    let c := mkApp2 (mkConst (rel ++ short)) H P
    let (xs, _, type) ← forallMetaTelescope (← inferType c)
    let #[_, _, z₁, vs, i, z₂, out] := type.getAppArgs | throwError "no rule: {type}"
    unless ← isDefEq z z₁ <&&> isDefEq z' z₂ <&&> isDefEq r out do throwError "another step: {type}"
    let left ← mkAppM `Wasm.Steps.behind #[vs, ← mkAppM ``List.cons #[i, ← mkAppOptM ``List.nil #[mkConst ``Instr]]]
    let mut set : SimpTheorems := {}
    for s in simps do set ← set.addConst s
    let (res, _) ← simp left (← Simp.mkContext (simpTheorems := #[set]))
    unless ← isDefEq l res.expr do throwError "another left side:{indentExpr l}\nand{indentExpr res.expr}"
    for x in xs do
      unless ← x.mvarId!.isAssigned do
        if ← isProp (← x.mvarId!.getType) then
          unless ← withReducible x.mvarId!.assumptionCore do x.mvarId!.assumption
    let same ← mkExpectedTypeHint (← mkEqSymm (← res.getProof)) (← mkEq l left)
    goal.assign (← instantiateMVars (mkAppN (mkConst `Wasm.Steps.Single.mk) #[H, P, z, l, z', r, vs, i, same, mkAppN c xs]))
    replaceMainGoal []

end Wasm.Redexes
