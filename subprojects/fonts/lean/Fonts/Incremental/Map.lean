import Fonts.Incremental.BitSet
import Fonts.Incremental.Template
import Fonts.Woff.Wire

/-!
# The patch map of an incremental font

The tables `IFT ` and `IFTX` say which patches there are, what each of them adds, and where it is (Incremental Font Transfer §5.3). "The encoded bytes are the
source of truth at all times for the patch map": whoever changes the map changes its bytes.
-/

namespace Fonts.Incremental

/-- What applying a patch does to the others (§4.1): they all lose their use, those of the same table do, or none. -/
inductive Invalidation where
  | full | partially | none
deriving Repr, DecidableEq, Inhabited

/-- "Formats Summary" (§6.1): the numbers of the formats. -/
inductive PatchFormat where
  | tableKeyed (invalidation : Invalidation)
  | glyphKeyed
deriving Repr, DecidableEq, Inhabited

def PatchFormat.of? (number : Nat) : Option PatchFormat := match (formats.lookup number) with
  | some ("Table Keyed", "Full Invalidation") => some (.tableKeyed .full)
  | some ("Table Keyed", "Partial Invalidation") => some (.tableKeyed .partially)
  | some ("Glyph Keyed", "No Invalidation") => some .glyphKeyed
  | _ => Option.none

/-- "The invalidation mode of a specific patch is encoded in its format number" (§4.1). -/
def PatchFormat.invalidation : PatchFormat → Invalidation
  | .tableKeyed i => i
  | .glyphKeyed => .none

/-- An entry of a patch map (§3.3): what it covers, and which patches come with it. -/
structure Entry where
  definition : Definition := {}
  /-- The entries before it whose intersection counts too, and whether all of them have to (§5.3, `childEntryMatchModeAndCount`). -/
  children : List Nat := []
  isConjunctive : Bool := false
  /-- The addresses of its patches. The first is the one that is applied. -/
  urls : List ByteArray := []
  format : PatchFormat := .glyphKeyed
  /-- It is only there for others that name it (`formatFlags`, bit 6). -/
  isIgnored : Bool := false
  /-- Where its `formatFlags` are in the table. -/
  place : Nat := 0
deriving Inhabited

/-- A patch map (§5.3, "Patch Map Table encoding"). -/
structure PatchMap where
  /-- The four numbers of `compatibilityId` as one. -/
  compatibilityId : Nat
  entries : List Entry
  /-- Where the INDEX of the charstrings is in `CFF ` and in `CFF2`. -/
  cffCharStringsOffset : Option Nat := none
  cff2CharStringsOffset : Option Nat := none
deriving Inhabited

/-- Four numbers of 32 bits as one. -/
def compatibilityIdAt (b : Bytes) (at_ : Nat) : Read Nat := do
  return ((← b.u32 at_) * 2 ^ 32 + (← b.u32 (at_ + 4))) * 2 ^ 64 + (← b.u32 (at_ + 8)) * 2 ^ 32 + (← b.u32 (at_ + 12))

/-- A tag is four bytes. -/
def tagAt (b : Bytes) (at_ : Nat) : Read Tag := return ⟨← b.u32 at_⟩

/-- Where a reader of entries is: at a byte of the entries, at a byte of the identifiers, and with the last identifier. -/
structure Cursor where
  at_ : Nat
  ids : Nat
  last : EntryId
deriving Inhabited

/-- Numbers of three bytes that say themselves whether another one follows (`entryIdDelta` and `entryIdStringLength`), each with the place behind it. -/
def chain (b : Bytes) (more : Nat → Bool) : (fuel at_ : Nat) → Read (List Nat × Nat)
  | 0, _ => throw "a list of numbers without an end"
  | fuel + 1, at_ => do
    let n ← b.u24 at_
    if more n then
      let (rest, at_) ← chain b more fuel (at_ + 3)
      return (n :: rest, at_)
    else return ([n], at_ + 3)

/-- What a client asks for besides the patch that it needs next: "the client may optionally start loads using the same procedure for any entries in entry list which will not be invalidated by entry" (§4.3,
step 9). -/
inductive Ahead where
  /-- Nothing. -/
  | nothing
  /-- Whatever stays of use. -/
  | everything
  /-- What can all be applied one after the other: for each map one patch that takes the use of the map's others, or all of these. It asks only when the patch that it needs next isn't there. -/
  | together
deriving Repr, DecidableEq, Inhabited

/-- What a client does otherwise than the text says, or where it leaves a choice (`docs/disagreements.md`, `docs/open-points.md`). -/
structure Client where
  asksFor : Ahead := .nothing
  /-- Half of a delta below 0 is the next number towards 0, and not the next one below. -/
  halvesTowardsZero : Bool := false
  /-- Of several entries whose first patch is at an address all are taken out of the map, and not the first one alone. -/
  removesAll : Bool := false
  /-- Of several entries it is the one that has the most in common with what is wanted: the most characters, then features, then parts of the design space, as the note there has it
  (§4.4), and not the first one that can be selected. These parts are compared axis by axis, by the names of the axes first, so an entry can be taken that is a strict subset of another one, though step 4 says that it is none. -/
  takesLargest : Bool := false
  /-- After each patch the font is written as a new one, its tables in the order that Windows loads fastest, with the checksum of the whole font in `head`. The text asks for neither. A later
  patch of `head` that takes these four bytes from the table before it, as the encoder left them, gives another table then, or none. -/
  writesAnew : Bool := false
  /-- A font that has `IFTX` and no `IFT ` is an incremental one, too. -/
  takesSecondAlone : Bool := false
  /-- That both maps have one identifier is an error only when a patch is of use. -/
  comparesLate : Bool := false
  /-- An entry whose patch was applied before stays in the list (§4.3, step 5), and when it is the one to be selected of those that invalidate others, none of these is applied any more. -/
  keepsApplied : Bool := false
  /-- When patches have come, the entry is selected anew among those whose patch is there, which can be another one than the one that was selected when they were asked for (§4.3, steps 8 to 10). -/
  selectsAgain : Bool := false
  /-- A patch that can't be loaded ends the extension, whether it is the next one or was only asked for besides, though the client "may continue trying" ("Handle errors"). -/
  givesUp : Bool := false
  /-- All patches of glyphs that are left are applied in one pass, and of several with the same glyph the first one counts. By the order of the text (§4.3, step 8) it is the last one. A pass after which no
  glyph has any data in `gvar` is an error. -/
  appliesAtOnce : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Chromium 159, whose client for incremental fonts is fontations' `incremental-font-transfer` 0.10.0 with a loop around it (`ift_patcher.rs`). -/
def chromium : Client :=
  { asksFor := .together, halvesTowardsZero := true, removesAll := true, takesLargest := true, writesAnew := true, takesSecondAlone := true, comparesLate := true, keepsApplied := true, selectsAgain := true,
    givesUp := true, appliesAtOnce := true }

/-- How much the last identifier grows by (§5.3, `entryIdDelta`). -/
def Client.half (client : Client) (delta : Int) : Int := if client.halvesTowardsZero then Int.tdiv delta 2 else delta / 2

/-- Steps 8 and 9 of "Interpret Patch Map Entry": the addresses of an entry. `strings?` are the identifiers that are bytes, if they are. -/
def urlsAt (b : Bytes) (strings? : Option Bytes) (template : Bytes) (hasIds : Bool) (c : Cursor) (client : Client := {}) : Read (List ByteArray × Cursor) := do
  match strings? with
  | none =>
    -- without deltas there is one that is 0
    let (deltas, at_) ← if hasIds then chain b (·.testBit 0) (b.size + 1) c.at_ else pure ([0], c.at_)
    let (urls, last) ← deltas.foldlM (init := (([] : List ByteArray), c.last)) fun (urls, last) delta => do
      let before := match last with | .number n => n | .bytes _ => 0
      -- floor(delta / 2), of a number with a sign
      let next := (before : Int) + 1 + client.half (Bytes.signed 24 delta)
      if next < 0 ∨ next > 4294967295 then throw "an identifier of a patch that is no number of 32 bits"
      let id := EntryId.number next.toNat
      return (urls ++ [← Template.expand template id], id)
    return (urls, { c with at_, last })
  | some strings =>
    if !hasIds then return ([← Template.expand template c.last], c)
    let (lengths, at_) ← chain b (·.testBit 23) (b.size + 1) c.at_
    let (urls, ids, last) ← lengths.foldlM (init := (([] : List ByteArray), c.ids, c.last)) fun (urls, ids, _) length => do
      let size := length % 0x800000
      let id := EntryId.bytes (← strings.sub ids size).toByteArray
      return (urls ++ [← Template.expand template id], ids + size, id)
    return (urls, { at_, ids, last })

/-- "Interpret Patch Map Entry" (§5.3.1), of the entry with a number. -/
def entryAt (b : Bytes) (strings? : Option Bytes) (template : Bytes) (standard : PatchFormat) (index : Nat) (c : Cursor) (client : Client := {}) : Read (Entry × Cursor) := do
  let place := c.at_
  let flags ← b.u8 place
  let mut at_ := place + 1
  let mut entry : Entry := { format := standard, place, isIgnored := flags.testBit 6 }
  if flags.testBit 0 then
    let features ← b.u8 at_
    let tags ← (List.range features).mapM fun k => tagAt b (at_ + 1 + 4 * k)
    at_ := at_ + 1 + 4 * features
    let segments ← b.u16 at_
    let from_ := at_ + 2
    let space ← (List.range segments).mapM fun k => do
      let own := from_ + 12 * k
      let segment : Segment := ⟨← tagAt b own, ← b.i32 (own + 4), ← b.i32 (own + 8)⟩
      if segment.last < segment.first then throw "a part of an axis that ends before it begins"
      return segment
    at_ := from_ + 12 * segments
    entry := { entry with definition := { features := tags, space } }
  if flags.testBit 1 then
    let mode ← b.u8 at_
    let from_ := at_ + 1
    let children ← (List.range (mode % 128)).mapM fun k => do
      let child ← b.u24 (from_ + 3 * k)
      if index ≤ child then throw "an entry that names one that does not come before it"
      return child
    at_ := from_ + 3 * (mode % 128)
    entry := { entry with children, isConjunctive := mode.testBit 7 }
  let (urls, c) ← urlsAt b strings? template (flags.testBit 2) { c with at_ } client
  at_ := c.at_
  entry := { entry with urls }
  if flags.testBit 3 then
    let some format := PatchFormat.of? (← b.u8 at_) | throw "an entry with a format of patches that nobody knows"
    at_ := at_ + 1
    entry := { entry with format }
  if flags.testBit 4 || flags.testBit 5 then
    let (bias, size) ← match flags.testBit 4, flags.testBit 5 with
      | false, true => pure (← b.u16 at_, 2)
      | true, true => pure (← b.u24 at_, 3)
      | _, _ => pure (0, 0)
    let (codePoints, used) ← BitSet.decode (← b.drop (at_ + size)) bias
    at_ := at_ + size + used
    entry := { entry with definition := { entry.definition with codePoints } }
  return (entry, { c with at_ })

/-- What stands in a patch map before its entries, and where these are. -/
structure MapHeader where
  map : PatchMap
  entryCount : Nat
  entries : Bytes
  start : Nat
  strings? : Option Bytes
  template : Bytes
  standard : PatchFormat
deriving Inhabited

/-- The first part of a patch map (§5.3, "Patch Map Table encoding"). It is valid when its format is 2 and the format of its patches is one of §6.1. -/
def MapHeader.read (b : Bytes) : Read MapHeader := do
  if (← b.u8 0) ≠ 2 then throw "a patch map in another format than 2"
  let flags ← b.u8 4
  let some standard := PatchFormat.of? (← b.u8 21) | throw "a patch map with a format of patches that nobody knows"
  let entryCount ← b.u24 22
  let start ← b.u32 25
  let ids ← b.u32 29
  let length ← b.u16 33
  let template ← b.sub 35 length
  let at_ := 35 + length
  let cff ← if flags.testBit 0 then some <$> b.u32 at_ else pure none
  let at_ := if flags.testBit 0 then at_ + 4 else at_
  let cff2 ← if flags.testBit 1 then some <$> b.u32 at_ else pure none
  return { map := { compatibilityId := ← compatibilityIdAt b 5, entries := [], cffCharStringsOffset := cff, cff2CharStringsOffset := cff2 }, entryCount, start,
           entries := ← b.drop start, strings? := ← if ids = 0 then pure none else some <$> b.drop ids, template, standard }

/-- "Interpret Patch Map" (§5.3.1). The entries that are ignored are there too, since others can name them; their places are those in the table. -/
def PatchMap.read (b : Bytes) (client : Client := {}) : Read PatchMap := do
  let h ← MapHeader.read b
  let first : EntryId := if h.strings?.isSome then .bytes .empty else .number 0
  let (entries, _) ← (List.range h.entryCount).foldlM (init := (([] : List Entry), ({ at_ := 0, ids := 0, last := first } : Cursor))) fun (all, c) k => do
    let (entry, c) ← entryAt h.entries h.strings? h.template h.standard k c client
    return ({ entry with place := h.start + entry.place } :: all, c)
  return { h.map with entries := entries.reverse }

/-- Something of every entry that depends on the same of its children, which all come before it, so that each is looked at once. -/
def PatchMap.along {α : Type} (m : PatchMap) (nothing : α) (of : Entry → (children : List α) → α) : Array α :=
  m.entries.foldl (init := #[]) fun all e => all.push (of e (e.children.map fun k => all.getD k nothing))

/-- "Check entry intersection" (§4.3), for every entry: its own sets, and of its children one or all. -/
def PatchMap.intersections (m : PatchMap) (target : Target) : Array Bool :=
  match target with
  | .everything => m.entries.toArray.map fun _ => true
  | .some wanted => m.along false fun e children =>
    e.definition.intersects wanted && (children.isEmpty || if e.isConjunctive then children.all id else children.any id)

def PatchMap.intersects (m : PatchMap) (target : Target) (index : Nat) : Bool := (m.intersections target).getD index false

/-- What every entry covers with all the entries that it leads to (§4.4, step 2). -/
def PatchMap.coverage (m : PatchMap) : Array Definition := m.along {} fun e children => children.foldl .union e.definition

/-- "Remove Entries from a Patch Map" (§5.3.2): the entries whose first patch is at an address are ignored from now on, by a bit in the table that is as long as
before. The first such entry ends the search, as the text has it: "Stop the interpretation process at this point" (`docs/open-points.md`), or none does. -/
def removeEntries (table : ByteArray) (url : ByteArray) (client : Client := {}) : Read ByteArray := do
  let m ← PatchMap.read (.ofFile table) client
  let own := m.entries.filter fun e => e.urls.head? = some url
  (if client.removesAll then own else own.take 1).foldlM (init := table) fun table e =>
    if inside : e.place < table.size then return table.set e.place (table[e.place] ||| 0x40)
    else throw "an entry outside of its table"

/-! ## Writing one -/

/-- What an entry is made of, for who writes a map: the identifiers of its patches, and how its characters are written. -/
structure NewEntry where
  definition : Definition := {}
  children : List Nat := []
  isConjunctive : Bool := false
  /-- The identifiers of its patches: none for an entry that has the one after the last one. -/
  ids : List EntryId := []
  format : Option Nat := none
  isIgnored : Bool := false
deriving Inhabited

open Woff in
def putTag (out : ByteArray) (t : Tag) : ByteArray := put32 out t.code

open Woff in
def put24 (out : ByteArray) (n : Nat) : ByteArray := put16 (put8 out (n / 0x10000)) (n % 0x10000)

open Woff in
/-- One entry (§5.3, "Mapping Entry encoding"), with the identifier before it, and what it adds to the block of identifiers. -/
def putEntry (out strings : ByteArray) (last : Nat) (e : NewEntry) : ByteArray × ByteArray × Nat :=
  let d := e.definition
  let hasSets := !d.features.isEmpty || !d.space.isEmpty
  let bias := (d.codePoints.head?.map (·.first)).getD 0
  let hasPoints := !d.codePoints.isEmpty
  let flag (is : Bool) (bit : Nat) : Nat := if is then 2 ^ bit else 0
  -- a set of characters begins at its first one, which is written in two bytes or in three
  let flags := flag hasSets 0 + flag (!e.children.isEmpty) 1 + flag (!e.ids.isEmpty) 2 + flag e.format.isSome 3 + flag (hasPoints && (bias = 0 || bias ≥ 0x10000)) 4 +
    flag (hasPoints && bias ≠ 0) 5 + flag e.isIgnored 6
  let out := put8 out flags
  let out := if hasSets then
      let out := d.features.foldl putTag (put8 out d.features.length)
      d.space.foldl (init := put16 out d.space.length) fun out s => put32 (put32 (putTag out s.tag) (s.first % 0x100000000).toNat) (s.last % 0x100000000).toNat
    else out
  let out := if e.children.isEmpty then out else e.children.foldl put24 (put8 out ((if e.isConjunctive then 128 else 0) + e.children.length))
  let (out, strings, last) := e.ids.zipIdx.foldl (init := (out, strings, last)) fun (out, strings, last) (id, k) =>
    let isLast := k + 1 = e.ids.length
    match id with
    | .number n =>
      let delta := 2 * ((n : Int) - last - 1) + if isLast then 0 else 1
      (put24 out (delta % 0x1000000).toNat, strings, n)
    | .bytes b => (put24 out (b.size + if isLast then 0 else 0x800000), strings ++ b, last)
  let last := if e.ids.isEmpty then last + 1 else last
  let out := match e.format with | some f => put8 out f | none => out
  let out := if !hasPoints then out else
    let out := if bias = 0 then out else if bias < 0x10000 then put16 out bias else put24 out bias
    out ++ BitSet.encode (d.codePoints.map fun i => ⟨i.first - bias, i.last - bias⟩)
  (out, strings, last)

open Woff in
/-- A patch map (§5.3). `standard` is the number of the format of its patches. -/
def writeMap (compatibilityId standard : Nat) (template : ByteArray) (entries : List NewEntry) (cff cff2 : Option Nat := none) : ByteArray :=
  let (body, strings, _) := entries.foldl (init := (ByteArray.empty, ByteArray.empty, 0)) fun (out, strings, last) e => putEntry out strings last e
  let areBytes := entries.any fun e => e.ids.any fun id => match id with | .bytes _ => true | .number _ => false
  let start := 35 + template.size + (if cff.isSome then 4 else 0) + if cff2.isSome then 4 else 0
  let out := put8 (put24 (put8 .empty 2) 0) ((if cff.isSome then 1 else 0) + if cff2.isSome then 2 else 0)
  let out := (List.range 4).foldl (init := out) fun out k => put32 out (compatibilityId / 2 ^ (96 - 32 * k) % 2 ^ 32)
  let out := put32 (put32 (put24 (put8 out standard) entries.length) start) (if areBytes then start + body.size else 0)
  let out := put16 out template.size ++ template
  let out := match cff with | some n => put32 out n | none => out
  let out := match cff2 with | some n => put32 out n | none => out
  out ++ body ++ if areBytes then strings else .empty

/-- A template that has some letters before an instruction, at most 127 of them. -/
def templateOf (letters : String) (instruction : Nat) : ByteArray :=
  (letters.utf8ByteSize.toUInt8 :: letters.toUTF8.toList ++ [instruction.toUInt8]).toByteArray

end Fonts.Incremental
