import Fonts.Incremental.Extend
import Fonts.Rules.Rule
import Fonts.Woff.One
import Fonts.Woff.Two

/-!
# What an incremental font has to be like

What Incremental Font Transfer asks of who makes such a font and its patches (§5 and §7), as rules that a font holds or breaks, and what a set of patches has to
do together.
-/

namespace Fonts.Incremental

open Rules

/-- The first of the two patch maps, with its table. -/
def map? (f : Font) : Read (Option PatchMap) := do (← f.table? (.of "IFT ")).mapM PatchMap.read

/-- The INDEX of charstrings at an offset: where it ends, and the size of the table. -/
def endOfCharStrings (b : Bytes) (cff2 : Bool) (at_ : Nat) : Read (Nat × Nat) := return ((← Cff.Index.read cff2 b at_).2, b.size)

/-- The Top DICT of a table, and where what stands at its front ends: the header, the names, the Top DICT, the strings and the global subroutines. -/
def topOf (b : Bytes) (cff2 : Bool) : Read (Cff.Dict × Nat) := do
  if cff2 then
    let header ← Cff2Header.read b
    let top ← Cff.Dict.read true (← b.sub header.headerSize header.topDICTSize)
    return (top, (← Cff.Index.read true b (header.headerSize + header.topDICTSize)).2)
  else
    let (_, at_) ← Cff.Index.read false b (← Cff.Table.headerSize b)
    let (tops, at_) ← Cff.Index.read false b at_
    let (_, at_) ← Cff.Index.read false b at_
    return (← Cff.Dict.read false (← tops.get 0), (← Cff.Index.read false b at_).2)

/-- How many bytes an FDSelect has, by its format (#5176 §19; CFF2, "FontDICTSelect"). -/
def selectSize (b : Bytes) (at_ numGlyphs : Nat) : Read Nat := do
  match ← b.u8 at_ with
  | 0 => return 1 + numGlyphs
  | 3 => return 5 + 3 * (← b.u16 (at_ + 1))
  | 4 => return 9 + 6 * (← b.u32 (at_ + 1))
  | _ => throw "an unknown format of FDSelect"

/-- The Private DICT that a DICT names, and its local subroutines. -/
def privateParts (b : Bytes) (cff2 : Bool) (dict : Cff.Dict) : Read (List (Nat × Nat)) := do
  let some [size, offset] ← dict.naturals? Cff.TopDict.Private | return []
  let own ← Cff.Dict.read cff2 (← b.sub offset size) (if cff2 then some fun _ => .ok #[] else none)
  let subrs ← match ← own.natural? Cff.PrivateDict.Subrs with
    | some o => return [(offset, offset + size), (offset + o, (← Cff.Index.read cff2 b (offset + o)).2)]
    | none => pure [(offset, offset + size)]
  return subrs

/-- Where all elements of a `CFF ` or `CFF2` table are but its charstrings, each from its first byte to the one behind its last. A charset or an encoding with a number up to 2
is one of the predefined ones, and not in the table. -/
def otherElements (b : Bytes) (cff2 : Bool) (numGlyphs : Nat) : Read (List (Nat × Nat)) := do
  let (top, front) ← topOf b cff2
  let predefined (operator : Nat) (size : Nat → Read Nat) : Read (List (Nat × Nat)) := do
    match ← top.natural? operator with
    | some at_ => if at_ ≤ 2 then return [] else return [(at_, at_ + (← size at_))]
    | none => return []
  let plain ← if cff2 then predefined Cff.TopDict2.VariationStoreOffset fun at_ => return 2 + (← b.u16 at_) else do
    let charset ← match ← top.natural? Cff.TopDict.charset with
      | some at_ => if at_ ≤ 2 then pure (#[], []) else do let (sids, last) ← Cff.Table.readCharset b numGlyphs at_; pure (sids, [(at_, last)])
      | none => pure (#[], [])
    let encoding ← match ← top.natural? Cff.TopDict.Encoding with
      | some at_ => if at_ ≤ 1 then pure [] else pure [(at_, (← Cff.Table.readEncoding b charset.1 at_).2)]
      | none => pure []
    pure (charset.2 ++ encoding)
  let select ← predefined (if cff2 then Cff.TopDict2.FontDICTSelectOffset else Cff.TopDict.FDSelect) fun at_ => selectSize b at_ numGlyphs
  let fonts ← match ← top.natural? (if cff2 then Cff.TopDict2.FontDICTINDEXOffset else Cff.TopDict.FDArray) with
    | some at_ => do
      let (dicts, last) ← Cff.Index.read cff2 b at_
      let own ← (List.range dicts.count).mapM fun k => do privateParts b cff2 (← Cff.Dict.read cff2 (← dicts.get k))
      pure ((at_, last) :: own.flatten)
    | none => privateParts b cff2 top
  return (0, front) :: plain ++ select ++ fonts

/-- Where a table has its charstrings by its own Top DICT. -/
def ownCharStrings (b : Bytes) (cff2 : Bool) : Read (Option Nat) := do
  (← topOf b cff2).1.natural? (if cff2 then Cff.TopDict2.CharStringINDEXOffset else Cff.TopDict.CharStrings)

/-- The tables with charstrings of an incremental font, each with where its charstrings are by itself and by the patch map. -/
def charStringTables (f : Font) : Read (Option (List (Bytes × Bool × Nat × Option Nat))) := do
  let some m ← map? f | return none
  let all ← [false, true].filterMapM fun cff2 => do
    let some b ← f.table? (.of (if cff2 then "CFF2" else "CFF ")) | return none
    let some at_ ← ownCharStrings b cff2 | throw "a table without charstrings"
    return some (b, cff2, at_, if cff2 then m.cff2CharStringsOffset else m.cffCharStringsOffset)
  return if all.isEmpty then none else some all

/-- The rules for an incremental font (§5 and §5.2). -/
def rules : List Rule := [
  -- "All incremental fonts contain at minimum an 'IFT ' table."
  .about (·.table? (.of "IFTX")) "ift:font-format-extensions/requirement-1" fun f _ => return (← f.table? (.of "IFT ")).isSome,
  -- the charstrings are the last thing in the table, but for null bytes up to a multiple of four
  .about charStringTables "ift:cff/requirement-1" fun _ all => all.allM fun (b, cff2, at_, _) => do
    let (last, size) ← endOfCharStrings b cff2 at_
    return size ≤ Woff.round4 last && (← (List.range' last (size - last)).allM fun k => return (← b.u8 k) = 0),
  -- nothing else is over them
  .about charStringTables "ift:cff/requirement-2" fun _ all => all.allM fun (b, cff2, at_, _) => do
    let (index, last) ← Cff.Index.read cff2 b at_
    return (← otherElements b cff2 index.count).all fun (first, end_) => end_ ≤ at_ || last ≤ first,
  -- the map says where they are, as the table itself does
  .about charStringTables "ift:cff/requirement-3" fun _ all => return all.all fun (_, _, at_, told) => told = some at_]

/-- Whether the identifiers of all fonts of an encoding are new ones: "The encoder should set it to a random value which has not previously been used while encoding the IFT font"
(§5.3, `compatibilityId`). -/
def areNew (compatibilityIds : List Nat) : Bool := isDistinct compatibilityIds

/-- The font of a file, out of WOFF or WOFF2 if it is in one: "the compressed font needs to be decoded before attempting to extend it" (§5.1). -/
def unpacked (file : ByteArray) (takesAnyPadding : Bool := false) : Read ByteArray := do
  let b := Bytes.ofFile file
  let signature ← b.u32 0
  if signature = Woff.One.signature then return (← Woff.One.unpack file).font
  else if signature = Woff.Two.signature then return (← Woff.Two.unpack file (takesAnyPadding := takesAnyPadding)).font
  else return file

/-- Whether a font may go through a compressed format: "The bytes of each table are unmodified by the process of encoding then decoding the font" (§5.1). -/
def survives (font file : ByteArray) : Read Bool := do
  let before ← tablesOf (← Font.ofFile font)
  let after ← tablesOf (← Font.ofFile (← unpacked file))
  return before.length = after.length && before.all fun (tag, data) => (after.find? (·.1 = tag)).any (·.2 = data)

/-- Whether a WOFF2 file of this font may transform its glyphs (§5.1): only when no patch changes `glyf` or `loca` as a whole, since the format doesn't promise the bytes
that come back. `patches` are those of tables. -/
def mayTransformGlyphs (patches : List ByteArray) : Read Bool := do
  let all ← patches.mapM fun p => return (← readTableKeyed (.ofFile p)).2
  return !all.any fun one => one.any fun p => p.tag = .of "glyf" || p.tag = .of "loca"

/-- "Must respect patch invalidation criteria" (§7, 3): what a patch may do to the identifiers of the two maps, by the format that its entry declares. -/
def keepsItsPromise (before after : List (Bool × PatchMap)) (c : Candidate) : Bool :=
  let id (maps : List (Bool × PatchMap)) (isSecond : Bool) : Option Nat := (maps.find? (·.1 = isSecond)).map (·.2.compatibilityId)
  match c.entry.format.invalidation with
  | .full => [false, true].all fun k => (id before k).isNone || id before k ≠ id after k
  | .partially => id before c.isSecond ≠ id after c.isSecond && id before (!c.isSecond) = id after (!c.isSecond)
  | .none => id before false = id after false && id before true = id after true

/-! ## Every way that the text leaves open (§7) -/

/-- What a font is, whatever the order of its tables: a patch puts those that it changes in front, so their order is that of the patches. -/
abbrev Content := Nat × List (Tag × ByteArray)

def contentOf (font : ByteArray) : Read Content := do
  let f ← Font.ofFile font
  return (f.sfntVersion, (← tablesOf f).mergeSort fun a b => a.1.code ≤ b.1.code)

/-- Where an extension can be. `possible` are the patches that its client may have asked for before without having to: it may ask for any that stay of use (§4.3, step 9), and what is on its
way counts when the next one is selected (§4.4, step 1). -/
structure Way where
  progress : Progress
  content : Content
  possible : List ByteArray := []
deriving Inhabited

/-- Whether two ways have come to the same place, from where they go on together. -/
def Way.isLike (a b : Way) : Bool :=
  let same (x y : List ByteArray) : Bool := x.all y.contains && y.all x.contains
  a.content = b.content && same a.progress.applied b.progress.applied && same a.progress.failed b.progress.failed && same a.progress.asked b.progress.asked && same a.possible b.possible

/-- Every entry that can be selected next in step 8 (§4.3). Patches that invalidate nothing have one order. For the others two things are open: which of several intersections is found that
are within no other one, and what the client has asked for before. To try each patch that it may have asked for alone is enough: with others beside it no other one can be selected. -/
def nexts (all : List Candidate) (target : Target) (w : Way) : List Candidate :=
  let (own, isInvalidating) := groupOf all
  let left := own.filter fun c => !w.progress.failed.contains c.url
  if !isInvalidating then left.head?.toList
  else
    let extra := left.filter fun c => w.possible.contains c.url && !w.progress.asked.contains c.url
    let found := selections left target w.progress.asked.contains ++ extra.flatMap fun c => selections left target fun u => u = c.url || w.progress.asked.contains u
    left.filter fun c => found.any fun o => o.isSecond = c.isSecond && o.index = c.index

/-- A round that an extension can have: the entry that was taken, and the font before and after its patch. -/
structure Round where
  before : ByteArray
  taken : Candidate
  after : ByteArray
deriving Inhabited

/-- What becomes of an extension in every way that the text leaves open: its rounds, and what it ends with, `none` for one that fails. -/
structure Explored where
  rounds : List Round := []
  ends : List (Option Content) := []
deriving Inhabited

/-- One round of a way: the ways on from there, and how it ends if it does. An entry whose patch can't be applied ends only the way that takes it. -/
def Way.on (load : ByteArray → Loaded) (target : Target) (w : Way) : Read (List (Candidate × Way) × List (Option Content)) := do
  let p := w.progress
  let all := match ← mapsOf (← Font.ofFile p.font) with
    | some maps => candidates maps target p.applied
    | none => []
  if all.isEmpty then return ([], [some w.content])
  let next := nexts all target w
  -- none of the patches of a group could be loaded
  if next.isEmpty then return ([], [none])
  let ways ← next.mapM fun c => do
    let one : Read Way := do
      if !p.mayTake c then throw "a font that asks for too many patches"
      let choice := choiceOf all target p.asked.contains p.failed.contains c
      let progress ← p.add choice load
      return { progress, content := ← contentOf progress.font, possible := (choice.optional ++ w.possible).eraseDups }
    match one with
    | .ok way => return some (c, way)
    | .error (.limit which) => .error (.limit which)
    | .error _ => return none
  return (ways.filterMap id, if ways.any (·.isNone) then [none] else [])

/-- All ways from some places on, a round of each at a time. -/
def explore (load : ByteArray → Loaded) (target : Target) : (fuel : Nat) → List Way → Read Explored
  | _, [] => return {}
  | 0, _ => .error (.limit "patches that are tried in every order")
  | fuel + 1, ways => do
    let steps ← ways.mapM fun w => match w.on load target with
      | .ok (on, ends) => return (w, on, ends)
      | .error (.limit which) => .error (.limit which)
      | .error _ => return (w, [], [none])
    let on := steps.flatMap (·.2.1)
    let distinct := on.foldl (fun (kept : List Way) (_, w) => if kept.any w.isLike then kept else kept ++ [w]) []
    let rest ← explore load target fuel distinct
    let rounds := steps.flatMap fun (w, on, _) => on.filterMap fun (c, after) =>
      if after.progress.failed.length = w.progress.failed.length then some { before := w.progress.font, taken := c, after := after.progress.font } else none
    return { rounds := rounds ++ rest.rounds, ends := (steps.flatMap (·.2.2) ++ rest.ends).eraseDups }

/-- The identifiers of all maps that there are on these ways, each map once: those of the font, and those that a patch brings. A patch that invalidates nothing leaves its map as it was, but for the entries that it takes out. -/
def Explored.identifiers (e : Explored) (font : ByteArray) : Read (List Nat) := do
  let maps (font : ByteArray) (isOne : Bool → Bool) : Read (List (Bool × ByteArray × Nat)) := do
    let f ← Font.ofFile font
    ((← mapsOf f).getD []).filter (isOne ·.1) |>.mapM fun (isSecond, m) => return (isSecond, ((← f.table? (.of (if isSecond then "IFTX" else "IFT "))).getD default).toByteArray, m.compatibilityId)
  let brought ← e.rounds.mapM fun r => maps r.after fun isSecond => match r.taken.entry.format.invalidation with
    | .full => true
    | .partially => isSecond = r.taken.isSecond
    | .none => false
  return ((← maps font fun _ => true) ++ brought.flatten).eraseDups.map (·.2.2)

/-- All ways of a font to a target. -/
def explored (load : ByteArray → Loaded) (font : ByteArray) (target : Target) (mostPatches : Nat := 8) : Read Explored := do
  explore load target (mostPatches + 1) [{ progress := { font }, content := ← contentOf font }]

/-- Whether an incremental font with its patches is consistent for a target (§7, 2): "for any possible font subset definition the result … must always be the same regardless of the particular
order of patch selection". Two fonts are the same when their tables are. -/
def isConsistent (load : ByteArray → Loaded) (font : ByteArray) (target : Target) (mostPatches : Nat := 8) : Read Bool :=
  return (← explored load font target mostPatches).ends.length ≤ 1

/-- The least that is asked of an encoding: "Any encoding meeting the minimum requirements (1., 2. and 3. above) is valid" (§7). Whatever way an extension takes, the font holds all rules
before and after each patch, each patch keeps what its entry promises, and the end is the same, and no error. `targets` are the definitions that it is asked for. -/
def isValid (load : ByteArray → Loaded) (font : ByteArray) (targets : List Target) (mostPatches : Nat := 8) : Read Bool := targets.allM fun target => do
  let all ← explored load font target mostPatches
  let holds (font : ByteArray) : Read Bool := do let f ← Font.ofFile font; rules.allM fun r => return (← r.holds? f).getD true
  let maps (font : ByteArray) : Read (List (Bool × PatchMap)) := return (← mapsOf (← Font.ofFile font)).getD []
  return all.ends.length = 1 && !all.ends.contains none && (← holds font) && (← all.rounds.allM fun r => do
    if !(← holds r.after) then return false
    return keepsItsPromise (← maps r.before) (← maps r.after) r.taken)

/-- "An equivalent fully expanded font should have all of the same tables as the existing font (excluding the incremental IFT/IFTX tables) and each of those tables should
be functionally equivalent" (§7, 4). `isSame` says when two tables are, which are at least when they have the same bytes. -/
def isEquivalent (expanded original : ByteArray) (isSame : Tag → ByteArray → ByteArray → Bool := fun _ a b => a = b) : Read Bool := do
  let own := (← tablesOf (← Font.ofFile expanded)).filter fun t => t.1 ≠ .of "IFT " && t.1 ≠ .of "IFTX"
  let all ← tablesOf (← Font.ofFile original)
  return own.length = all.length && all.all fun (tag, data) => (own.find? (·.1 = tag)).any fun t => isSame tag data t.2

/-- "Should preserve the functionality of the fully expanded font throughout the augmentation process" (§7, 5): a text looks the same with the font that was extended for
it and with the whole one. `draw` is what a text looks like. -/
def isPreserving {α : Type} [BEq α] (load : ByteArray → Loaded) (font : ByteArray) (draw : (font : ByteArray) → (text : List Letter) → α) (text : List Letter) : Bool :=
  draw (extended load font (.some (definitionOf text))).1 text == draw (fullyExpanded load font).1 text

end Fonts.Incremental
