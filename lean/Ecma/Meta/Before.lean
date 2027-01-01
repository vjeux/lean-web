import Lean

/-!
# The `nothing_before_a_function` command

`nothing_before_a_function within Intl Run` goes through the definitions of these libraries. It fails when one of them makes something with `let` and is only then the function that its type says, as here:

```
def countryOf (lines : List String) : String → Option String :=
  let table := read lines
  fun name => table[name]?
```

The compiler gives `countryOf` two arguments, so the table is made again with each name, also where somebody keeps `countryOf lines` to ask it often. No result is wrong by that, and nothing else says it: a table of the
genders of CLDR's locales was made 134,559 times for the dates of one locale in two calendars. What is made once is a value: a structure with the table, and a function of both beside it. What an argument of the definition
computes, without a `let`, is not looked at.
-/

namespace Ecma.Meta

open Lean Elab Command

/-- Whether a body makes something before it is a function. What is another name for something at hand, a literal or a local function costs nothing. -/
def makesBefore : Expr → Bool
  | .lam _ _ body _ => makesBefore body
  | .mdata _ body => makesBefore body
  | .letE _ _ value body _ => (value.consumeMData.isApp && isFunction body) || makesBefore body
  | _ => false
where
  isFunction : Expr → Bool
    | .letE _ _ _ body _ => isFunction body
    | .mdata _ body => isFunction body
    | e => e.isLambda

/-- The definitions of these libraries, and of this module, that do so. -/
def makingBefore (env : Environment) (libraries : List Lean.Name) : List Lean.Name := Id.run do
  let mut found := []
  let isOne (name : Lean.Name) (info : ConstantInfo) : Bool := match info with
    | .defnInfo d => !name.isInternalDetail && makesBefore d.value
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

end Ecma.Meta
