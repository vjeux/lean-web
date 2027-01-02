import IsoC.Machine

/-!
# From the start of a program to its end

C23 5.2.2.1 and 5.2.2.3, for a hosted environment: the objects that exist as long as the program get their values, `main` is called, and its return ends the program.
-/

namespace IsoC

namespace Machine

variable {L : LibraryTypes}

/-- Whether a type has a restricted pointer in it, or points to something that has (C23 6.7.4.2p1). -/
def _root_.IsoC.Ty.hasRestricted : Ty → Bool
  | .qualified own type => own.isRestrict || type.hasRestricted
  | .pointer to => to.hasRestricted
  | .array element _ => element.hasRestricted
  | .atomic type => type.hasRestricted
  | _ => false

/-- Whether the program has any restricted pointer: an object, or a member of a structure or a union (C23 6.7.4.2p1). Those of the functions of the library are no matter, for these say themselves what must not overlap. -/
def _root_.IsoC.Program.hasRestricted (program : Program) : Bool :=
  program.functions.any (fun own => own.objects.any (·.type.hasRestricted)) || program.objects.any (·.type.hasRestricted) || program.tags.records.any fun own => (own.members.getD []).any (·.type.hasRestricted)

/-- All objects of the program get their storage, and then their values (C23 5.2.2.1p1/3). In which order that happens nobody could see (C23 5.2.2.1p1/4). -/
def initializeAll (setup : Setup L) : Run L Unit := do
  for _ in setup.program.functions do
    let number ← inMemory (Memory.allocate setup.types #[] 16 { address := 0, bytes := #[], duration := .static })
    let address := (((← get).memory.storages[number]?).map (·.address)).getD 0
    modify fun state => { state with functions := state.functions.push address }
  let current := (← get).current
  for (own, number) in setup.program.objects.zipIdx do
    -- One that is only declared, and that nobody defines, has no storage (C23 6.9.1p5/2).
    let isThere := own.isDefined || own.isLiteral || setup.library.objects.contains own.name
    let storage ← if isThere then newStatic setup own (if own.isThread then .thread current else .static) else pure notThere
    modify fun state => { state with objects := state.objects.push storage }
    if own.isThread then modifyThread fun thread => { thread with objects := thread.objects.insert number storage }
  -- Literals first, for the others point to them.
  for (own, number) in setup.program.objects.zipIdx do
    if own.canShare then
      if let some storage := (← get).objects[number]? then
        let bytes ← initialBytes setup own
        inMemory (Memory.writeBytes storage 0 bytes.toList)
        match ← sharedWith setup own.type bytes with
        | some other =>
          inMemory (Memory.release storage)
          modify fun state => { state with literals := state.literals.insert number other }
        | none => modify fun state => { state with shareable := state.shareable ++ [storage] }
  for (own, number) in setup.program.objects.zipIdx do
    if (own.isDefined || own.isLiteral) && !own.canShare then
      if let some storage := (← get).objects[number]? then
        inMemory (Memory.writeBytes storage 0 (← initialBytes setup own).toList)

/-- A string that `main` gets, which it may change (C23 5.2.2.3.2p2/9). -/
def newString (setup : Setup L) (text : List UInt8) : Run L Pointer := do
  let bytes := (text ++ [0]).map Byte.value
  let type : Ty := .array .char (.known bytes.length)
  pointerTo (← inMemory (Memory.allocate setup.types bytes.toArray 1 { address := 0, bytes := #[], duration := .static, declared := some type }))

/-- The program starts: `main`, which no header of ours declares, is called with its arguments, of which the first one is the name of the program (C23 5.2.2.3.2p1/1, 5.2.2.3.2p1/2). These come from outside as they are, with a null pointer
behind them (C23 5.2.2.3.2p2/1 to 5.2.2.3.2p2/4, 5.2.2.3.2p2/6, 5.2.2.3.2p2/8, 5.2.2.1p1/2). -/
def start (setup : Setup L) (arguments : List (List UInt8)) : Run L Unit := do
  if setup.program.hasProperties then modify fun state => { state with memory := { state.memory with watching := some {} } }
  if setup.program.hasRestricted || setup.program.hasProperties then modify fun state => { state with memory := { state.memory with restrictions := some {} } }
  modifyThread ({ · with environment := .atStartup setup.types.profile.floating })
  initializeAll setup
  let translation := setup.types.profile.translation
  let some number := setup.program.functions.findIdx? fun own => own.name = translation.start && own.body.isSome | undefined "5.2.2.3.2" 1
  let some main := setup.program.functions[number]? | undefined "5.2.2.3.2" 1
  let .function result parameters .. := main.type | undefined "5.2.2.3.2" 1
  -- C23 5.2.2.2p1/1: here it gets nothing.
  if !translation.isHosted then
    let some body := main.body | undefined "5.2.2.2" 1
    return ← enter setup number main body (parameters.toList.map fun type => zeroValue setup.types.profile setup.types.tags type) []
  let pointers : Ty := .pointer .char
  -- C23 5.2.2.3.2p1/3, 5.2.2.3.2p1/5, 5.2.2.3.2p1/7
  let tags := setup.types.tags
  let isUsual := tags.compatible result .int && match parameters.toList with
    | [] => true
    | [count, vector] => tags.compatible count .int && tags.compatible vector (.pointer pointers)
    | _ => false
  if !(isUsual || translation.startsWith tags result parameters.toList) then undefined "5.2.2.3.2" 1
  -- The strings are an array of what the parameter points to.
  let array (texts : List (List UInt8)) (own : Ty) : Run L Value := do
    let pointers := own.referenced.getD pointers
    let strings ← texts.mapM (newString setup)
    let bytes := (strings.map Value.pointer ++ [nullPointer setup.types.profile]).flatMap fun value => (bytesOf setup.types.profile tags pointers value).getD []
    let type : Ty := .array pointers (.known (texts.length + 1))
    let storage ← inMemory (Memory.allocate setup.types bytes.toArray setup.types.profile.storage.pointer.2 { address := 0, bytes := #[], duration := .static, declared := some type })
    return .pointer (← pointerTo storage)
  let values ← match parameters.toList with
    | [] => pure []
    | [_] => pure [.integer arguments.length]
    | [_, vector] => pure [.integer arguments.length, ← array arguments vector]
    | _ :: vector :: settings :: _ => pure [.integer arguments.length, ← array arguments vector, ← array setup.library.settings settings]
  let some body := main.body | undefined "5.2.2.3.2" 1
  enter setup number main body values []

/-- At most so many steps, or until the program has ended. -/
def run (setup : Setup L) : Nat → State L → Choices → Except Stop (State L × Choices)
  | 0, state, choices => .ok (state, choices)
  | steps + 1, state, choices =>
    if state.ended.isSome || state.isStuck then
      -- C23 7.17.3.1p13: nothing has stored what a load has taken.
      if state.memory.isOpen then impossible "7.17.3.1" 13 else .ok (state, choices)
    else match step setup state choices with
      | .ok (((), state), choices) => run setup steps state choices
      | .error why => if state.memory.isOpen then impossible "7.17.3.1" 13 else .error why

end Machine

/-- What a program does with a profile, a library and some choices, in at most so many steps. -/
def Program.run {L : LibraryTypes} (program : Program) (profile : Profile) (library : Library L) (arguments : List (List UInt8)) (choices : Choices) (steps : Nat) : Except Stop (State L × Choices) :=
  let setup : Setup L := { types := .of profile program.tags, program, library }
  match Machine.start setup arguments { data := library.initial } choices with
  | .ok (((), state), choices) => Machine.run setup steps state choices
  | .error why => .error why

end IsoC
