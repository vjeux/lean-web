import Shaders.Glsl.Declare

/-!
# Compiling a shader

All phases of GLSL ES 3.00 §3.1 but linking, with the built-in variables of chapter 7. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- What an implementation has: its extensions, and the values of the built-in constants [7.3/2; 1.3/32; 12.9/11] that are greater than those of the text. -/
structure Implementation where
  extensions : List String := []
  limits : List (String × Int) := []
deriving Inhabited

def Version.builtIns : Version → List BuiltInVariable
  | .es100 => Es100.variables
  | .es300 => Es300.variables

/-- The stage that a built-in variable is for: those of §7.1 are for vertex shaders, those of §7.2 for fragment shaders, and the others for both [7.1/3, 6; 7.2/1]. -/
private def isFor (stage : Stage) (v : BuiltInVariable) : Bool := match v.section_ with
  | "7.1" => stage = .vertex
  | "7.2" => stage = .fragment
  | _ => true

/-- Declare the built-in variables [GLSL ES 3.00: 7.1/3 to 5; 7.2/1, 2; 7.3/1 to 4; 7.4/1, 2; 2/8; 12.21/41, 42; 12.31/5]. [7.1/8; 7.2/3] -/
def builtIn (limits : List (String × Int)) : Check Unit := do
  let s ← get
  let all := s.version.builtIns.filter (isFor s.stage)
  let storages := ["in", "out", "const", "uniform", "attribute", "varying", ""]
  -- The one structure, whose members are in the list by its name.
  for name in (all.filterMap fun v => if storages.contains v.storage then none else some v.storage).eraseDups do
    let fields : List Field := all.filterMap fun v => if v.storage = name then (Ty.ofName v.type).map fun t => { name := v.name, type := t, precision := v.precision.bind precisionNamed } else none
    modify fun s => { s with structures := s.structures.push (name, fields) }
    modify fun s => { s with scopes := s.scopes.map fun scope => { scope with names := (name, .type (s.structures.size - 1)) :: scope.names } }
  for v in all.filter fun v => storages.contains v.storage do
    let s ← get
    let count : Option Nat := v.count.bind fun n => n.toNat?.or ((limits.lookup n).map Int.toNat)
    let base : Option Ty := (Ty.ofName v.type).or (match s.find? v.type with | some (.type n) => some (.struct n v.type) | _ => none)
    let some base := base | fail 0 s!"limit: {v.type}"
    let t := match count with
      | some n => Ty.array base n
      | none => base
    let p := v.precision.bind precisionNamed
    let storage : Storage := match v.storage with
      | "in" => .input
      | "out" => .output
      | "const" => .const
      | "uniform" => .uniform
      | _ => .plain
    let value : Option Value := if storage = .const then some (.scalar .i32 (.ofInt (((limits.lookup v.name).or v.value).getD 0))) else none
    let is : Entity := .variable (.global v.name) t p storage.isWritable value false
    let own : GlobalVariable := { name := v.name, storage, type := t, precision := p, isBuiltIn := true }
    modify fun s => { s with scopes := s.scopes.map fun scope => { scope with names := (v.name, is) :: scope.names }, variables := s.variables ++ [own] }

/-- The default precisions that are there by themselves [4.5.4/14 to 20; 12.3/19; 12.5/91, 92]. -/
def defaults (version : Version) : Stage → List (Ty × Precision)
  | .vertex => [(.scalar .float, .highp), (.scalar .int, .highp)] ++ samplers
  | .fragment => [(.scalar .int, .mediump)] ++ samplers
where
  samplers : List (Ty × Precision) := let _ := version; [(.sampler .d2 false .float, .lowp), (.sampler .cube false .float, .lowp)]

/-- Check what stands at the outermost level [GLSL ES 3.00: 6/8 to 13; 6.1/1]. [4.2.2/7 to 9] -/
def global (g : Global) : Check (List Routine) := match g with
  | .declare d => do let _ ← declaration d; return []
  | .function f body => do
    let (own, names) ← functionOf f true
    modify fun s => { s with current := some own.signature, hasReturned := false }
    -- The parameters and the body are one scope [4.2.2/5, 6].
    let routine ← inScope do
      let parameters ← (own.parameters.zip names).mapM fun (p, name) => do
        let n ← fresh
        if let some name := name then
          -- A parameter can be written to, unless it is `const` [6.1.1/15 to 17].
          declare f.place name (.variable (.local n) p.type p.precision (!p.isConst) none false)
        return (n, p.passing, p.type, p.precision)
      let body ← statements { returns := own.returns } mostNested body
      return { signature := own.signature, parameters, returns := own.returns, precision := own.precision, body := some body }
    -- By the text every way through the function returns a value [10.3/32]. All browsers ask only for one statement that does, wherever it is (`DIFFERENCES.md`).
    if own.returns ≠ .void ∧ !(← get).hasReturned then fail f.place "nothing returns a value"
    modify fun s => { s with current := none }
    return [routine]

/-- The functions that one calls, and that these call, and so on. -/
private def reached (calls : List (Signature × Signature)) : (fuel : Nat) → List Signature → List Signature
  | 0, all => all
  | fuel + 1, all =>
    let more := (calls.filterMap fun (a, b) => if all.contains a ∧ !all.contains b then some b else none).eraseDups
    if more.isEmpty then all else reached calls fuel (all ++ more)

/-- The outputs of a fragment shader: if there are several, each has a location of its own, one for each element [4.3.8.2/13, 17, 24 to 26, 28]. Without one it is 0. [4.3.8.2/18, 21] -/
def checkOutputs (words : Array Word) (variables : List GlobalVariable) : Checked Unit := do
  let outputs := variables.filter fun v => v.storage = .output ∧ !v.isBuiltIn
  let at_ (v : GlobalVariable) : Place := ((words[v.place]?).map (·.place)).getD default
  let places (v : GlobalVariable) : List Nat := (List.range (match v.type with | .array _ n => n | _ => 1)).map (v.location.getD 0 + ·)
  for (v, i) in outputs.zipIdx do
    if outputs.length > 1 ∧ v.location.isNone then wrong "each of several outputs has a location" (at_ v)
    if (outputs.take i).any fun other => (places other).any (places v).contains then wrong "two outputs have one location" (at_ v)

/-- Compile the strings of a shader. [GLSL ES 3.00: 3.1/2, 37; 3.5/84; 1.3/9, 13, 14, 27; 10/2; 12.9/7; 12.32/2] -/
def compile (own : Implementation) (stage : Stage) (strings : List ByteArray) : Checked Shader := do
  let prepared ← prepare own.extensions strings
  if prepared.version = .es100 then wrong "unsupported: GLSL ES 1.00" default
  let all := withoutPrecisionsOfBlocks prepared.words
  let words := all.toArray
  -- A shader has one declaration at least [GLSL ES 3.00: 9/341 to 343].
  let tree ← parse prepared.version all
  let some all := ({ version := prepared.version, words : Reader }).shader (100000) tree | wrong "limit: the tree" default
  let limits := own.limits ++ (prepared.version.builtIns.filterMap fun v => v.value.map (v.name, ·)).filter fun (name, _) => (own.limits.lookup name).isNone
  let start : Env := { version := prepared.version, stage, words, limits, scopes := [{ precisions := defaults prepared.version stage }] }
  let (routines, s) ← (do builtIn limits; return (← all.mapM global).flatten : Check (List Routine)).run start
  -- No function calls itself, by itself or through others [6.1.1/33 to 35; 10.3/43; 12.9/14].
  for f in s.functions do
    if (reached s.calls s.functions.length ((s.calls.filter (·.1 = f.signature)).map (·.2))).contains f.signature then wrong s!"{f.signature.1} calls itself" default
  -- The text only wants a declaration in front of a call [6.1/17; 12.26/2]. In all browsers a function that is called has a body, too (`DIFFERENCES.md`).
  for (_, f) in s.calls do
    if s.functions.any fun g => g.signature = f ∧ !g.isDefined then wrong s!"{f.1} has no body" default
  if stage = .fragment then checkOutputs words s.variables
  -- The switch for all outputs is for vertex shaders, and in front of everything [4.6.1/25 to 29; 12.23/13].
  if prepared.setting.allInvariant.isSome ∧ stage = .fragment then wrong "#pragma STDGL invariant(all) is for vertex shaders" (prepared.setting.allInvariant.getD default)
  let variables : List GlobalVariable := if prepared.setting.allInvariant.isSome then s.variables.map fun (v : GlobalVariable) => if v.storage = .output then { v with isInvariant := true } else v else s.variables
  let declared : List Routine := (s.functions.filter fun f => !f.isDefined).map fun f => { signature := f.signature, parameters := [], returns := f.returns, precision := f.precision, body := none }
  return { version := prepared.version, stage, structures := s.structures, variables, blocks := s.blocks, routines := routines ++ declared, used := s.used, warnings := prepared.setting.warnings ++ s.warnings }

end Shaders.Glsl
