import Rust.Values.Crate

/-!
# Crates with procedural macros (macro.proc)

"Procedural macros allow you to run code at compile time that operates over Rust syntax, both consuming and producing Rust syntax." (macro.proc.intro/6) The functions of such a crate are held to what their
attributes ask for here, where their types are known, and they run on the machine that constants are computed with.
-/

namespace Rust.Values

open Names Written Types

/-- The functions of a crate that define macros, from this item on, each with its flavor. -/
def proceduralIn (world : World) (first : ItemId) : List (Macro.Flavor × ItemId) :=
  world.macros.toList.filterMap fun own => match own.body with
    | .procedural flavor function _ => if first ≤ function then some (flavor, function) else none
    | _ => none

/-- The rule for the functions of each kind: which sentences say what they have to be. -/
def ruleOfFlavor : Macro.Flavor → String
  /- "The `proc_macro` attribute may only be applied to a `pub` function of type `fn(TokenStream) -> TokenStream` where `TokenStream` comes from the `proc_macro` crate. It must have the "Rust" ABI. No other
  function qualifiers are allowed." (macro.proc.proc_macro.allowed-positions) -/
  | .function => "macro.proc.proc_macro.allowed-positions"
  /- "The `proc_macro_derive` attribute may only be applied to a `pub` function with the Rust ABI defined in the root of the crate with a type of `fn(TokenStream) -> TokenStream`", and it "may be `const` and
  may use `extern` to explicitly specify the Rust ABI, but it may not use any other qualifiers (e.g. it may not be `async` or `unsafe`)" (macro.proc.derive.allowed-positions). -/
  | .derive => "macro.proc.derive.allowed-positions"
  /- "The `proc_macro_attribute` attribute may only be applied to a `pub` function of type `fn(TokenStream, TokenStream) -> TokenStream`" (macro.proc.attribute.allowed-positions/1). -/
  | .attribute => "macro.proc.attribute.allowed-positions"

/-- What is wrong with the function of a procedural macro. The FLS says it as a list for each kind: "It shall be subject to visibility modifier `pub`", "It shall lack function qualifiers", "It shall lack generic
parameters", "It shall have a single function parameter whose type specification indicates type `proc_macro::TokenStream`", "It shall have a return type whose type specification indicates type
`proc_macro::TokenStream`" (macros.fls_8a8qhzjw5hax/1, macros.fls_ofzql79i9if/1, macros.fls_j1wsyzip2qb3/1, macros.fls_etyo9bmzxby6/1, macros.fls_mkl9b38m0sf1/1; of derive macros macros.fls_ef30ropg7dhx/1,
macros.fls_mo00vqm9xfqc/1, macros.fls_gr9wugeqyb3b/1, macros.fls_npnze2cg8ae/1, macros.fls_w2h4lk6bmht/1; of attribute macros macros.fls_7ugtmobgb2t9/1, macros.fls_y700oif45wum/1, macros.fls_hhsf1a9p6o55/1,
"It shall have two function parameters whose type specifications indicate type `proc_macro::TokenStream`", macros.fls_4g932k8ueyqp/1, macros.fls_f5qy1pnlbpng/1). The Reference has it in the sentences that
`ruleOfFlavor` quotes (macro.proc.proc_macro.allowed-positions/1, macro.proc.proc_macro.allowed-positions/2, macro.proc.proc_macro.allowed-positions/3, macro.proc.derive.allowed-positions/1,
macro.proc.derive.allowed-positions/2, macro.proc.attribute.allowed-positions/1, macro.proc.attribute.allowed-positions/2, macro.proc.attribute.allowed-positions/3). -/
def wrongProcedural (flavor : Macro.Flavor) (function : ItemId) : I Unit := do
  let world := (← get).world
  let item := world.items[function]!
  let wrong {α : Type} : I α := refuse (ruleOfFlavor flavor) item.name.offset
  let some stream := tokenStream? world | wrong
  let some (.function generics own) ← declaredOf function | return
  /- `rustc` takes `const` for each kind, and lifetimes, which leave the type what it has to be (`docs/spec-issues/rust-procedural-macros.md`). -/
  if !(item.vis matches .everyone) || own.abi != "Rust" || own.isUnsafe || own.isAsync || own.isVariadic || generics.params.any (!·.is matches .life) then wrong
  let count := if flavor == .attribute then 2 else 1
  if own.params.length != count then wrong
  for type in own.result :: own.params do
    match ← typeOf Types.deep type with
    | .data id _ => if id != stream then wrong
    | .unknown => pure ()
    | _ => wrong

/-- What is wrong with a crate by its type, once its macros are made: "Crates compiled with this crate type must only export procedural macros." (link.proc-macro/2) Its root has nothing else that is public, and
no macro by example goes out of it. -/
def wrongExports (world : World) (first : ItemId) : List Trouble :=
  match world.crates.back? with
  | some crate =>
    if !crate.isProcMacro then [] else
    let functions := (proceduralIn world first).map (·.2)
    let items := (List.range (world.items.size - first)).filterMap fun i =>
      let id := i + first
      let own := world.items[id]!
      if own.parent == crate.root && own.owner.isNone && own.vis matches .everyone && !own.isForeign && own.kind != .impl && !functions.contains id then some own.name.offset else none
    let macros := world.macros.toList.filterMap fun own => if own.isExported && own.crate + 1 == world.crates.size then some own.offset else none
    (items ++ macros).map (.refused "link.proc-macro")
  | none => []

/-- What is wrong with a crate's own macros, whose functions are right as items. -/
def wrongInMacros (world : World) (known : Known) (first : ItemId) : List Trouble :=
  let own := (proceduralIn world first).filterMap fun (flavor, function) => match (wrongProcedural flavor function).run ({ world, known } : Infer) with
    | .ok _ => none
    | .error (rule, place) => some (Trouble.refused rule place)
  own ++ wrongExports world first

/-- Run the functions of a crate's macros. Its items are read once, and the types of its bodies found, whatever invokes them later. The mark for words that a macro writes itself isn't used yet: what makes tokens of
a text or of parts isn't computed, and stops as `isOpen`. -/
def runnerOf (world : World) (known : Known) (first : ItemId) : ItemId → (mark : Nat) → List (List Macro.TokenTree) → Macro.Ran :=
  let (state, typed, _) := typedFrom world known first
  let machine : Machine := { world := state.world, known := state.known, shapes := state.shapes, bodies := typed }
  fun function _ arguments =>
    match machine.bodies[function]? with
    | none => .isOpen
    | some body =>
      let locals := (body.params.zip arguments).foldl (fun locals (id, trees) => match id with
        | some id => locals.set! id (some (.tokens trees))
        | none => locals) (Array.replicate body.count none)
      match (eval machine 100000 body.value).run { locals, vars := body.vars } with
      | .ok (.tokens trees, _) => .returned trees
      | .ok _ | .error .isOpen | .error (.undefined _) => .isOpen
      | .error .panic => .panicked

end Rust.Values
