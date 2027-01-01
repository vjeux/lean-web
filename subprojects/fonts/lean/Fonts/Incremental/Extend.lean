import Fonts.Incremental.Patch

/-!
# Extending an incremental font

How a client brings a font up to what it wants to show (Incremental Font Transfer §4): it looks which entries of the patch maps are of use, takes one, loads its
patch, applies it, and begins again. Loading is the client's: here is what it has to ask for, when, and what it does with the answer.
-/

namespace Fonts.Incremental

/-- An entry of one of the two maps, with all that is asked of it. -/
structure Candidate where
  /-- Whether it is from `IFTX`, whose entries come after those of `IFT ` (§4.3, step 8). -/
  isSecond : Bool
  index : Nat
  entry : Entry
  /-- The identifier of its map. -/
  compatibilityId : Nat
  /-- What it covers with all that it leads to. -/
  covers : Definition
deriving Inhabited

/-- The address of the patch that is applied for an entry. -/
def Candidate.url (c : Candidate) : ByteArray := c.entry.urls.headD .empty

/-- Both patch maps of a font (§4.3, steps 2 and 3). Each that is there has to be valid, which is asked before anything else, so a font with a broken `IFTX` alone is an error too.
Then one without `IFT ` is not incremental, and has `none`. The two cannot have the same identifier. -/
def mapsOf (f : Font) (client : Client := {}) : Read (Option (List (Bool × PatchMap))) := do
  let first? ← (← f.table? (.of "IFT ")).mapM (PatchMap.read · client)
  let second? ← (← f.table? (.of "IFTX")).mapM (PatchMap.read · client)
  match first?, second? with
  | none, none => return none
  | none, some second => return if client.takesSecondAlone then some [(true, second)] else none
  | some first, none => return some [(false, first)]
  | some first, some second =>
    if first.compatibilityId = second.compatibilityId && !client.comparesLate then throw "two patch maps with the same identifier"
    return some [(false, first), (true, second)]

/-- Steps 4 and 5 (§4.3): the entries that a target asks for, in their order, without those whose patch was applied before. -/
def candidates (maps : List (Bool × PatchMap)) (target : Target) (applied : List ByteArray) : List Candidate :=
  maps.flatMap fun (isSecond, m) =>
    let (isMet, covers) := (m.intersections target, m.coverage)
    m.entries.zipIdx.filterMap fun (entry, index) =>
      if entry.isIgnored || !isMet.getD index false || entry.urls.any applied.contains then none
      else some { isSecond, index, entry, compatibilityId := m.compatibilityId, covers := covers.getD index {} }

/-- What an entry has in common with the target, with all that it leads to (§4.4, steps 2 and 3). -/
def Candidate.common (c : Candidate) : Target → Definition
  | .some wanted => c.covers.intersection wanted
  -- everything is wanted, so what an entry has is what both have
  | .everything => c.covers

/-- "Selecting Invalidating Patches" (§4.4), of candidates that are all of one kind: every one that can be selected. When patches are there already or on their way only these count; each
one whose intersection with the target is a strict subset of no other's can be found; and of those in the same map with the same intersection it is the first. -/
def selections (all : List Candidate) (target : Target) (isLoading : ByteArray → Bool) : List Candidate :=
  let ready := all.filter fun c => isLoading c.url
  let sized := (if ready.isEmpty then all else ready).map fun c => (c, c.common target)
  let largest := sized.filter fun (_, d) => !sized.any fun (_, other) => d.isStrictlyWithin other
  (largest.filter fun (c, d) => !largest.any fun (o, own) => o.isSecond = c.isSecond && o.index < c.index && own.isWithin d && d.isWithin own).map (·.1)

/-- How much is common: the number of characters and of features, and for each axis how long its parts are together, by which "a fast and efficient way" finds an entry (§4.4, the note
at its end). -/
def Definition.size (d : Definition) : Nat × Nat × List (Nat × Int) :=
  let tags := (d.space.map (·.tag.code)).mergeSort.eraseDups
  -- the parts of an axis can overlap, so each adds only what is behind the ones before it
  let long (tag : Nat) : Int := (((d.space.filter (·.tag.code = tag)).mergeSort fun a b => a.first ≤ b.first).foldl (init := ((0 : Int), (none : Option Int))) fun (sum, reach?) s =>
    let from_ := match reach? with | some reach => max reach s.first | none => s.first
    (sum + max 0 (s.last - from_), some (max from_ s.last))).1
  (d.codePoints.count, d.features.eraseDups.length, tags.map fun tag => (tag, long tag))

/-- How two lists of axes compare: by the first one that differs, its tag and then its length; one that is longer comes after what it begins with. -/
def compareAxes : List (Nat × Int) → List (Nat × Int) → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | (s, m) :: xs, (t, n) :: ys => ((compare s t).then (compare m n)).then (compareAxes xs ys)

/-- Whether an entry comes before another one when both are sorted by what they have in common with the target, the largest first. Of equal ones it is the one with the lower number, whichever map it is from,
and with the same number that of `IFTX`: the text only orders those of one map. -/
def Candidate.isLarger (target : Target) (a b : Candidate) : Bool :=
  let ((m, k, x), (n, l, y)) := ((a.common target).size, (b.common target).size)
  match ((compare m n).then (compare k l)).then (compareAxes x y) with
  | .gt => true
  | .lt => false
  | .eq => a.index < b.index || (a.index = b.index && a.isSecond)

/-- The one that is selected here: "Find an entry" leaves it open which of several, and this is the first of them in the order of the maps, or of all entries the one that has the most in
common with the target. -/
def select (all : List Candidate) (target : Target) (isLoading : ByteArray → Bool) (client : Client := {}) : Option Candidate :=
  if !client.takesLargest then (selections all target isLoading).head?
  else
    let ready := all.filter fun c => isLoading c.url
    (if ready.isEmpty then all else ready).foldl (fun best? c => match best? with | none => some c | some best => if best.isLarger target c then some best else some c) none

/-- Which patches a client has to ask for next, and what may be asked for beside it (§4.3, step 7 to 9). -/
structure Choice where
  /-- The entry whose patch is applied next. -/
  next : Candidate
  /-- "If there are any other URL strings in entry, then initiate loads for those", which later rounds need. -/
  others : List ByteArray
  /-- What the client may ask for as well: the patches of the candidates that applying this one leaves of use, in the order in which they would be selected. -/
  optional : List ByteArray
  /-- What it asks for now, in this order: the addresses of the entry, and those that it wants besides. -/
  ask : List ByteArray
  /-- The entries whose patches are applied in this round, of which the first one is `next`. -/
  pass : List Candidate
deriving Inhabited

/-- Whether an entry is still of use after a patch (§4.1): not after one that takes all of them, nor after one that takes those of its own table. -/
def staysOfUse (applied c : Candidate) : Bool := match applied.entry.format.invalidation with
  | .full => false
  | .partially => c.isSecond ≠ applied.isSecond
  | .none => true

/-- Some candidates in the order in which step 8 would take them: first those that invalidate others, by §4.4, and then the rest in the order of the maps. -/
def inOrder (all : List Candidate) (target : Target) (isLoading : ByteArray → Bool) (client : Client := {}) : List Candidate :=
  let group (i : Invalidation) := all.filter (·.entry.format.invalidation = i)
  let rec go : (fuel : Nat) → List Candidate → List Candidate
    | 0, left => left
    | fuel + 1, left => match select left target isLoading client with
      | none => []
      | some c => c :: go fuel (left.filter fun o => o.isSecond ≠ c.isSecond || o.index ≠ c.index)
  let sorted (i : Invalidation) := let own := group i; go own.length own
  sorted .full ++ sorted .partially ++ group .none

/-- Steps 7 and 8 (§4.3): the candidates that a patch is taken from, by what their patches invalidate, one that invalidates everything before one that invalidates its table, and these
before the others; and whether they invalidate anything. -/
def groupOf (all : List Candidate) : List Candidate × Bool :=
  let group (i : Invalidation) := all.filter (·.entry.format.invalidation = i)
  if !(group .full).isEmpty then (group .full, true) else if !(group .partially).isEmpty then (group .partially, true) else (group .none, false)

/-- The candidates whose patches can all be applied one after the other, for none of them takes the use of another one: one that takes that of all; or for each map one that takes that of the
map's own, or where there is none all that take none, each address once. They are in the order of step 8. -/
def together (all : List Candidate) (target : Target) (isLoading : ByteArray → Bool) (client : Client := {}) : List Candidate :=
  let group (i : Invalidation) := all.filter (·.entry.format.invalidation = i)
  let own (isSecond : Bool) (i : Invalidation) := (group i).filter (·.isSecond = isSecond)
  match select (group .full) target isLoading client with
  | some c => [c]
  | none =>
    let first? := select (own false .partially) target isLoading client
    let second? := select ((own true .partially).filter fun c => first?.all (·.url ≠ c.url)) target isLoading client
    let plain := (if first?.isNone then own false .none else []) ++ if second?.isNone then own true .none else []
    plain.foldl (fun kept c => if kept.any (·.url = c.url) then kept else kept ++ [c]) (first?.toList ++ second?.toList)

/-- The addresses of candidates that a client asks for at once: the first patch of each, and then all others in the order of their addresses. -/
def asksTogether (own : List Candidate) : List ByteArray :=
  own.map Candidate.url ++ (own.flatMap fun c => c.entry.urls.drop 1).mergeSort fun a b => !(compare b.toList a.toList).isLT

/-- Of some addresses those that were not asked for before, each once. -/
def unasked (isLoading : ByteArray → Bool) (urls : List ByteArray) : List ByteArray :=
  (urls.filter fun u => !isLoading u).foldl (fun kept u => if kept.contains u then kept else kept ++ [u]) []

/-- What is asked for together with an entry that was selected (§4.3, step 9), whose patch is applied next, with those of `also` in one pass. -/
def choiceOf (all : List Candidate) (target : Target) (isLoading failed : ByteArray → Bool) (next : Candidate) (client : Client := {}) (also : List Candidate := []) : Choice :=
  let pass := next :: also
  let optional := (inOrder (all.filter fun c => staysOfUse next c && c.url ≠ next.url && !failed c.url) target isLoading client).flatMap (·.entry.urls)
  let optional := optional.filter fun u => !isLoading u
  let ask := match client.asksFor with
    | .nothing => next.entry.urls
    | .everything => next.entry.urls ++ optional
    | .together => if pass.all fun c => isLoading c.url then [] else asksTogether (together all target isLoading client)
  { next, others := next.entry.urls.drop 1, optional, ask := unasked isLoading ask, pass }

/-- Steps 6 to 9 (§4.3): of the patches that invalidate others the one of §4.4, and of those that invalidate nothing the first one. `none` when there is nothing left to do. `failed` are
patches that couldn't be loaded, which are left out within their group; when a group has no others the extension has failed ("Handle errors"). `applied` counts only for a client that keeps the entries of patches that were
applied. -/
def choose (all : List Candidate) (target : Target) (isLoading failed : ByteArray → Bool) (client : Client := {}) (applied : ByteArray → Bool := fun _ => false) : Read (Option Choice) := do
  if all.isEmpty then return none
  if client.keepsApplied then
    let own := together all target isLoading client
    let isPlain (c : Candidate) : Bool := c.entry.format.invalidation = .none
    let next? := match own.find? (!isPlain ·) with
      | some c => if applied c.url then none else some c
      | none => none
    match next?, own.filter fun c => isPlain c && !applied c.url with
    | some next, _ => return some (choiceOf all target isLoading failed next client)
    | none, next :: others => return some (choiceOf all target isLoading failed next client (if client.appliesAtOnce then others else []))
    | none, [] => return none
  let (own, isInvalidating) := groupOf all
  let left := own.filter fun c => !failed c.url
  let next? := if isInvalidating then select left target isLoading client else left.head?
  let some next := next? | throw "a font that cannot be extended, since none of its patches could be loaded"
  return some (choiceOf all target isLoading failed next client)

/-! ## The algorithm -/

/-- What came of loading a patch: its bytes, or nothing. -/
abbrev Loaded := Option ByteArray

/-- Where an extension is (§4.3). -/
structure Progress where
  font : ByteArray
  /-- The addresses of the patches that were applied, and of those that could not be loaded. -/
  applied : List ByteArray := []
  failed : List ByteArray := []
  /-- The addresses that were asked for, in their order, which count when one of several patches is selected (§4.4, step 1). -/
  asked : List ByteArray := []
  /-- How many of the applied ones invalidated others, and how many there were at all. -/
  invalidating : Nat := 0
  total : Nat := 0
  /-- What its client does otherwise. -/
  client : Client := {}
deriving Inhabited

/-- "At most 100 patches which are Partial Invalidation or Full Invalidation. At most 2000 patches of any type" (§4.3, step 9). -/
def mostInvalidating : Nat := 100
def mostPatches : Nat := 2000

/-- How an extension ends: with everything that was wanted, or with an error, after which the font can still show what it has (§4.3, "Handle errors"). -/
inductive Outcome where
  | complete
  | failed (why : Fault)
deriving Repr, DecidableEq, Inhabited

/-- Whether one more patch is within these numbers. -/
def Progress.mayTake (p : Progress) (c : Candidate) : Bool := p.total < mostPatches && (c.entry.format.invalidation = .none || p.invalidating < mostInvalidating)

/-- One round of "Extend an Incremental Font Subset" (§4.3, steps 2 to 9), up to what has to be loaded. -/
def Progress.next (p : Progress) (target : Target) : Read (Option Choice) := do
  let some maps ← mapsOf (← Font.ofFile p.font) p.client | return none
  let all := candidates maps target (if p.client.keepsApplied then [] else p.applied)
  if let [(_, first), (_, second)] := maps then
    if !all.isEmpty && first.compatibilityId = second.compatibilityId then throw "two patch maps with the same identifier"
  let choice? ← choose all target p.asked.contains p.failed.contains p.client p.applied.contains
  let some choice := choice? | return none
  if !p.mayTake choice.next then throw "a font that asks for too many patches"
  return some choice

/-- Step 10 (§4.3): the patch of an entry is applied, or remembered as one that could not be loaded, after which others can still be tried. -/
def Progress.take (p : Progress) (c : Candidate) (patch : Loaded) : Read Progress := do
  match patch with
  | none => return { p with failed := c.url :: p.failed }
  | some data =>
    let font ← apply p.font data c.url c.entry.format c.compatibilityId p.client
    return { p with font, applied := c.url :: p.applied, total := p.total + 1, invalidating := p.invalidating + if c.entry.format.invalidation = .none then 0 else 1 }

/-- Whether `gvar` is there and has nothing for any glyph: its places are all the same. -/
def hasNoVariations (font : ByteArray) : Read Bool := do
  let f ← Font.ofFile font
  let some b ← f.table? (.of "gvar") | return false
  let (count, long) := (← b.u16 12, (← b.u16 14).testBit 0)
  let at_ (k : Nat) := if long then b.u32 (20 + 4 * k) else b.u16 (20 + 2 * k)
  return (← at_ 0) = (← at_ count)

/-- Steps 9 and 10 (§4.3): the patches of a choice are asked for, and those of this round are applied, the last one first where there are several, since the first one counts. -/
def Progress.add (p : Progress) (choice : Choice) (load : ByteArray → Loaded) : Read Progress := do
  let p := { p with asked := p.asked ++ choice.ask }
  let p ← choice.pass.foldrM (fun c p => p.take c (load c.url)) p
  let changesThem (c : Candidate) : Bool := (load c.url).any fun data => match readGlyphKeyed (.ofFile data) with
    | .ok (_, g) => g.tables.contains (.of "gvar")
    | .error _ => false
  if p.client.appliesAtOnce && choice.next.entry.format.invalidation = .none && choice.pass.any changesThem && (← hasNoVariations p.font) then
    throw "a pass after which no glyph has any variations"
  return p

/-- What a client still asks for when no patch is left to be applied: one that keeps the entries of the patches that it has applied asks for the other addresses of these. With them another entry can be the one that is
selected (§4.4, step 1), so it begins again then. -/
def Progress.last (p : Progress) (target : Target) : Read (List ByteArray) := do
  if !p.client.keepsApplied then return []
  let some maps ← mapsOf (← Font.ofFile p.font) p.client | return []
  return unasked p.asked.contains (asksTogether (together (candidates maps target []) target p.asked.contains p.client))

/-- "Extend an Incremental Font Subset" (§4.3), with something that loads patches: `load` gets the address as it is in the map and gives the bytes, or nothing when
that failed. Every round applies one patch or drops one that couldn't be loaded. -/
def extend (load : ByteArray → Loaded) (target : Target) : (fuel : Nat) → Progress → Progress × Outcome
  | 0, p => (p, .failed (.limit "patches of a font"))
  | fuel + 1, p => match p.next target with
    | .error e => (p, .failed e)
    | .ok none => match p.last target with
      | .error e => (p, .failed e)
      | .ok ask =>
        let p := { p with asked := p.asked ++ ask }
        if p.client.givesUp && ask.any fun u => (load u).isNone then (p, .failed (.broken "a patch that could not be loaded"))
        else if ask.isEmpty then (p, .complete)
        else extend load target fuel p
    | .ok (some choice) =>
      if p.client.givesUp && choice.ask.any fun u => (load u).isNone then ({ p with asked := p.asked ++ choice.ask }, .failed (.broken "a patch that could not be loaded"))
      else if p.client.selectsAgain && !choice.ask.isEmpty then extend load target fuel { p with asked := p.asked ++ choice.ask }
      else match p.add choice load with
        | .error e => ({ p with asked := p.asked ++ choice.ask }, .failed e)
        | .ok p => extend load target fuel p

/-- More rounds than there can be: after each of 2,000 patches there can be two new maps of 2^24 entries, and each of these can fail once. -/
def mostRounds : Nat := (mostPatches + 1) * 2 ^ 25

/-- The whole algorithm for a font. -/
def extended (load : ByteArray → Loaded) (font : ByteArray) (target : Target) (client : Client := {}) : ByteArray × Outcome :=
  let (p, outcome) := extend load target mostRounds { font, client }
  (p.font, outcome)

/-- "Fully Expand a Font Subset" (§4.7): extended to everything there is. So "a single static font file that contains no further patches to be applied" has no
entry left that is of use. -/
def fullyExpanded (load : ByteArray → Loaded) (font : ByteArray) (client : Client := {}) : ByteArray × Outcome := extended load font .everything client

/-! ## Loading (§4.3, "Load patch file") -/

/-- What a request for a patch is like when Fetch makes it. The client is that of the request for the initial font; both addresses are URLs of the URL standard:
the patch's is parsed with the initial font's as its base, and an address that doesn't parse is an error. -/
structure PatchRequest where
  url : String
  method : String := "GET"
  initiatorType : String := "font"
  destination : String := "font"
  referrer : String
  mode : String := "cors"
deriving Repr, DecidableEq

/-- Step 1 and 2: the request for a patch. `parse` is the URL parser: an address and its base. -/
def requestFor (parse : (input base : String) → Option String) (initialFont : String) (url : ByteArray) : Option PatchRequest := do
  let target ← parse (← String.fromUTF8? url) initialFont
  return { url := target, referrer := initialFont }

/-- What Fetch hands over when all of a response is there. -/
inductive Body where
  | null | failure
  | bytes (data : ByteArray)
deriving DecidableEq

/-- Step 3: bytes are the patch, a response without a body is an empty one, and anything else is an error. -/
def Body.loaded : Body → Loaded
  | .bytes data => some data
  | .null => some .empty
  | .failure => none

/-! ## What a font can show now (§4.6) -/

/-- The things that are shaped together, each a character with its features and its place in the design space: "a span of text which the client will process together
as a single unit during shaping" (§4.5). -/
structure Letter where
  character : Nat
  features : List Tag := []
  /-- The value of each axis, in 1/65536. -/
  place : List (Tag × Int) := []
deriving Repr, DecidableEq, Inhabited

/-- The definition that some letters ask for (§4.5): "Each span of text which generates a subset definition is built from only one or more complete shaping units". -/
def definitionOf (letters : List Letter) : Definition :=
  letters.foldl (init := {}) fun d l => d.union { codePoints := [⟨l.character, l.character⟩], features := l.features, space := l.place.map fun (tag, v) => ⟨tag, v, v⟩ }

/-- The features of some letters as an extension needs them (§4.2): those that are asked for, and all that shapers use without being asked (Appendix A), but for those that the
client's own shaper is known not to use. -/
def featuresOf (asked : List Tag) (isUsed : Tag → Bool := fun _ => true) : List Tag :=
  asked ++ (shaperFeatures.map Tag.of).filter fun t => isUsed t && !asked.contains t

/-- Both checks of §4.6 for a definition: each character has a glyph other than 0, and no patch is left to be applied. `glyph` is the font's character map, which
alone is not enough: it "may contain mappings for code points which do not yet have the corresponding glyph data loaded". -/
def supports (f : Font) (glyph : Nat → Read Nat) (d : Definition) : Read Bool := do
  let isMapped ← d.codePoints.toList.allM fun c => return (← glyph c) ≠ 0
  if !isMapped then return false
  let some maps ← mapsOf f | return true
  return (candidates maps (.some d) []).isEmpty

/-- Which shaping units a font can show as a whole. -/
def shown (f : Font) (glyph : Nat → Read Nat) (units : List (List Letter)) : Read (List Bool) := units.mapM fun u => supports f glyph (definitionOf u)

/-- "supported_spans" (§4.6): the parts of a shaping unit that a font can show, each from its first letter to its last. All else is shown with another font, and
each part is shaped by itself. A part that goes on to the end of the unit is one of them, which the program in the text loses
(`docs/spec-issues/incremental-fonts-last-span.md`). -/
def supportedSpans (f : Font) (glyph : Nat → Read Nat) (unit : Array Letter) : Read (List (Nat × Nat)) := go (2 * unit.size + 1) 0 none []
where
  go : (fuel i : Nat) → (current : Option (Nat × Definition)) → List (Nat × Nat) → Read (List (Nat × Nat))
    | 0, _, _, found => return found.reverse
    | fuel + 1, i, current, found => do
      let some letter := unit[i]? | return ((match current with | some (start, _) => if start < i then [(start, i - 1)] else [] | none => []) ++ found).reverse
      let (start, d) := current.getD (i, {})
      let d := d.union (definitionOf [letter])
      if ← supports f glyph d then go fuel (i + 1) (some (start, d)) found
      -- the letter that is too much is looked at again by itself
      else if start < i then go fuel i none ((start, i - 1) :: found)
      else go fuel (i + 1) none found

/-! ## What a map tells about a text (§8) -/

/-- How many single items a definition has: characters, features, and parts of the design space. -/
def Definition.count (d : Definition) : Nat := d.codePoints.count + d.features.eraseDups.length + d.space.eraseDups.length

/-- The groups of which one item at least has to be there for an entry to be used (§8.2, "disjunctive subcondition across individual items (code points, layout tags, design space)"): its
own characters, its features and its parts of the design space are one each, and so is every group of each child when all children have to be met. When one child is enough a group of each of
them together is one, for only without all of its items none of the children is met. An entry that asks for nothing has none.

Groups of more than `most` items are left out, and so are those that have a smaller one in them. -/
def PatchMap.groups (m : PatchMap) (most : Nat) : Array (List Definition) := m.along [] fun e children =>
  let tidy (all : List Definition) : List Definition :=
    let small := (all.filter (·.count ≤ most)).eraseDups
    small.filter fun d => !small.any (·.isStrictlyWithin d)
  let own := [{ codePoints := e.definition.codePoints }, { features := e.definition.features }, { space := e.definition.space }].filter fun d : Definition => 0 < d.count
  tidy (own ++ if children.isEmpty then [] else if e.isConjunctive then children.flatten else
    children.foldl (init := [{}]) fun all child => tidy (all.flatMap fun d => child.map d.union))

/-- "The effective group size" of each entry (§8.2): that of its smallest group, and none for an entry that asks for nothing. -/
def PatchMap.groupSizes (m : PatchMap) : Array (Option Nat) :=
  (m.groups (m.entries.map (·.definition.count)).sum).map fun all => (all.map (·.count)).min?

/-- "For encodings that are intended for privacy sensitive use cases, the encoder should ensure that all conditions have a minimum group size of at least 4 to 7"
(§8.2): the entries that are below, by their number. One that asks for nothing tells nothing. -/
def PatchMap.tooTelling (m : PatchMap) (least : Nat := 4) : List Nat :=
  let below := m.groups (least - 1)
  (List.range m.entries.length).filter fun k => m.entries[k]?.any (!·.isIgnored) && !(below.getD k []).isEmpty

/-- What a client can do so that a server learns nothing of a text (§8.1): it asks for everything, or for patches that nobody needs as well. -/
inductive Discretion where
  /-- Only what the text asks for. -/
  | none
  /-- "fetch the entire available IFT font without providing any information about the specific content present". -/
  | everything
  /-- "a user agent could randomly select additional patches that are not required": those that `picks` says. -/
  | decoys (picks : Candidate → Bool)

/-- What a client extends a font to. -/
def Discretion.target (d : Discretion) (wanted : Definition) : Target := match d with
  | .everything => .everything
  | _ => .some wanted

/-- The patches that nobody needs and that are asked for all the same. -/
def Discretion.extra (d : Discretion) (maps : List (Bool × PatchMap)) (wanted : Definition) : List Candidate := match d with
  | .decoys picks =>
    let needed := candidates maps (.some wanted) []
    (candidates maps .everything []).filter fun c => picks c && !needed.any fun n => n.isSecond = c.isSecond && n.index = c.index
  | _ => []

end Fonts.Incremental
