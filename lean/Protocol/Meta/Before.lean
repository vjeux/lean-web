import Lean

/-!
# The `nothing_before_a_function` command

`nothing_before_a_function within Intl Run` goes through the definitions of these libraries. It fails when one of them makes something with `let` or `match` and is only then the function that its type says, as here:

```
def countryOf (lines : List String) : String → Option String :=
  let table := read lines
  fun name => table[name]?
```

The compiler gives `countryOf` two arguments, so the table is made again with each name, also where somebody keeps `countryOf lines` to ask it often. No result is wrong by that, and nothing else says it: a table of the
genders of CLDR's locales was made 134,559 times for the dates of one locale in two calendars. What is made once is a value: a structure with the table, and a function of both beside it. What an argument of the definition
computes, without a `let` or a `match`, is not looked at.

`let (red, green) := (curve a, curve b)` is a `match` on a pair, and no `let`. Three curves of a color profile, which were taken so, were made again for each of 35,937 colors: 7.1 s where 0.16 s are enough.
-/

namespace Protocol.Meta

open Lean Elab Command Meta

/-- What a `match` is about, and its branches without the names that they give to parts. -/
def branches? (env : Environment) (e : Expr) : Option (Array Expr × Array Expr) := do
  let .const name _ := e.getAppFn | none
  let info ← Match.Extension.getMatcherInfo? env name
  let arguments := e.getAppArgs
  let strip (count : Nat) (branch : Expr) : Expr := count.fold (init := branch) fun _ _ e => match e with | .lam _ _ body _ => body | e => e
  let branches := (Array.range info.altNumParams.size).filterMap fun i => arguments[info.getFirstAltPos + i]?.map (strip (info.altNumParams[i]?.getD 0))
  return (arguments.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs), branches)

/-- Whether something is computed for a value: a pair of names costs nothing, and one with a call in it does. -/
def isMade (env : Environment) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e => match e.consumeMData with
    | .app .. => match e.consumeMData.getAppFn with
      | .const name _ => !(env.isConstructor name || env.isProjectionFn name) || e.consumeMData.getAppArgs.any fun a => !a.consumeMData.isLambda && isMade env fuel a
      | _ => true
    | _ => false

/-- Whether a body makes something before it is a function. What is another name for something at hand, a literal or a local function costs nothing. Nobody writes bodies that are deeper than `fuel`. -/
def makesBefore (env : Environment) : (fuel : Nat) → Expr → Bool
  | 0, _ => false
  | fuel + 1, e => match e with
    | .lam _ _ body _ => makesBefore env fuel body
    | .mdata _ body => makesBefore env fuel body
    | .letE _ _ value body _ => (value.consumeMData.isApp && isFunction fuel body) || makesBefore env fuel body
    | e => (branches? env e).any fun (values, branches) => branches.any fun branch => (values.any (isMade env 20) && isFunction fuel branch) || makesBefore env fuel branch
where
  isFunction : Nat → Expr → Bool
    | 0, _ => false
    | fuel + 1, e => match e with
      | .letE _ _ _ body _ => isFunction fuel body
      | .mdata _ body => isFunction fuel body
      | .lam .. => true
      | e => (branches? env e).any fun (_, branches) => branches.any (isFunction fuel)

/-- The definitions of these libraries, and of this module, that do so. -/
def makingBefore (env : Environment) (libraries : List Lean.Name) : List Lean.Name := Id.run do
  let mut found := []
  let isOne (name : Lean.Name) (info : ConstantInfo) : Bool := match info with
    | .defnInfo d => !name.isInternalDetail && makesBefore env 1000 d.value
    | _ => false
  for module in env.header.moduleNames, data in env.header.moduleData do
    if libraries.contains module.getRoot then
      for name in data.constNames do
        if (env.find? name).any (isOne name) then found := name :: found
  for (name, info) in env.constants.map₂.toList do
    if isOne name info then found := name :: found
  return found.mergeSort fun a b => a.toString ≤ b.toString

elab "nothing_before_a_function " "within " libraries:ident* : command => do
  let env ← getEnv
  let libraries := libraries.toList.map (·.getId)
  if let some library := libraries.find? fun library => !env.header.moduleNames.any (·.getRoot == library) then throwError "there is no module of `{library}` here"
  let found := makingBefore env libraries
  unless found.isEmpty do
    logError m!"these make something before they are functions, and so again with each call (have a structure with what is made, and a function of it): {found}"

end Protocol.Meta
