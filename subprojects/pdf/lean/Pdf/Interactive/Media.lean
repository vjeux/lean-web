import Pdf.Gen.Multimedia
import Pdf.Interactive.Action
import Pdf.Interchange.Text

/-!
# Sound and pictures that move (ISO 32000-2, 13.2 to 13.5)

A document can have something to play, and it says how. What of that a viewer can't do makes the thing unfit to be played, or not, as the
document says itself (13.2.1: 0xb4a2cedd, 0x47bc5644, 0x467f0d6a, 0xbb3a8183).

Told to whoever writes files: 13.2.3.1, 0xcf7e20c5; 13.2.3.3, 0xc36b104c; 13.2.4.2, 0x7725d642; 13.2.7.4.3, 0xf0881378; 13.3, 0x0ef64b06;
13.5: 0x22a92f08, 0x9162fc5b, 0x1853f336; tables 285 and 306: 0x3af2b959, 0x8ebb155f, 0xb302c793.
-/

namespace Pdf

namespace Media

/-! ## What has to be so, and what would be good (13.2.2: 0xb281858d, 0x16916e2b, 0x1ef80c0f, 0xaf588fd7, 0x1511ac65) -/

/-- An option with whether it has to be honoured: `MH`, or `BE` for the best that a viewer can do (0x8d42d45f, 0x3f52f144, 0xb70785ba,
0x722bab15, 0xb70915fb; tables 277, 285, 288, 290, 293 and 302: 0x415385d9, 0x6c198cd0, 0x7604a0a5, 0x698aef82, 0x27ce71f8, 0x69fd94ce,
0x279cfca5, 0x3301149a, 0xd83a26d8, 0xf64bc133, 0x0d81befb). -/
structure Choice where
  key : String
  value : Object
  isRequired : Bool

/-- The options in both dictionaries of an object: one that is in both is that of `MH` (0xb9cef2eb, 0xbd14ecdd), a value that is a
dictionary counts as one thing (0xf3a7bd8d, 0x6285b886), and what is in neither has the value that the table says and is only wished
(0xb668c9b6). -/
def choices (place : Place) (entries : Dictionary) : List Choice :=
  let part (key : String) : Dictionary := (((place.find? entries key).map place.follow).map Object.entries).getD []
  let (required, wished) := (part "MH", part "BE")
  required.map (fun (key, value) => ⟨key, place.follow value, true⟩)
      ++ (wished.filter fun (key, _) => (required.lookup key).isNone).map fun (key, value) => ⟨key, place.follow value, false⟩

/-- Whether an object can be played, as far as these say it (0x07a25018, 0xc6bd73ee, 0x1661927a, 0x084418ad): none that is required is
unknown or can't be done. -/
def isViable (known : List String) (canDo : Choice → Bool) (all : List Choice) : Bool :=
  all.all fun one => !one.isRequired || one.key == "Type" || known.contains one.key && canDo one

def value? (all : List Choice) (key : String) : Option Object := (all.find? (·.key == key)).map (·.value)

def number? (all : List Choice) (key : String) : Option Rat := (value? all key).bind Object.number?

/-! ## What a system is like (13.2.3.1, table 279) -/

/-- A program on the machine that plays something. -/
structure Player where
  name : String
  version : List Nat
  /-- Which types of media it knows (13.2.4.2, 0x5916e41e). -/
  plays : String → Bool := fun _ => false
  /-- Whether it can be told what relative names in the media are relative to (13.2.4.2, 0xb29d4eee). -/
  takesBase : Bool := true

/-- What a viewer knows of itself and its user. -/
structure System where
  /-- Whether the user wants to hear descriptions, to see captions, to hear another language, and to see subtitles. -/
  hearsDescriptions : Bool := false
  seesCaptions : Bool := false
  hearsOverdubs : Bool := false
  seesSubtitles : Bool := false
  bitsPerSecond : Nat := 0
  /-- For each monitor, how many bits a color has and how large it is (13.2.7.5, 0xf95b83d1; table 304); `monitor?` finds the one that a
  number means. -/
  monitor? : Nat → Option (Nat × Nat × Nat) := fun _ => none
  software : String × List Nat := ("", [])
  operatingSystem : String := ""
  /-- The version of PDF whose constructs for media it has. -/
  version : Version := ⟨2, 0⟩
  language : String := "en"
  players : List Player := []

/-- A monitor: how many points of the window are on it, whether it is the first of the machine, how many bits a color has there, and how
large it is. -/
structure Monitor where
  share : Nat
  isPrimary : Bool
  bits : Nat
  width : Nat
  height : Nat
deriving Repr, DecidableEq, Inhabited

/-- The monitor that a number means (table 304: 0x84df0c12, 0x29662f20, 0x21db6267, 0xd9a219ba, 0xc45f6ef3, 0x4e395df0, 0x97b5e242,
0xcbae1f76): the one with the most or the least of the window, the first one, or the one with the most colors, points, rows or columns. -/
def monitorFor? (specifier : Nat) (monitors : List Monitor) : Option Monitor :=
  let most (of : Monitor → Nat) : Option Monitor := monitors.foldl (init := none) fun best one => if best.all fun own =>
    of own < of one then some one else best
  match specifier with
  | 1 => (monitors.filter (·.share != 0)).foldl (init := none) fun best one => if best.all fun (own : Monitor) => one.share < own.share then
    some one else best
  | 2 => (monitors.find? (·.isPrimary)) <|> most (·.share)
  | 3 => most (·.bits)
  | 4 => most fun one => one.width * one.height
  | 5 => most (·.height)
  | 6 => most (·.width)
  | _ => most (·.share)

/-- Version numbers in their order (13.2.7.4.4: 0xb54e3873, 0xe400c63d, 0xc6caeb62, 0x09651429, 0x13788698, 0x2d810446, 0x9a45eb01,
0x6a0045b7): an empty one is greater than all others, and one that is shorter has zeros behind it. -/
def compareVersions (a b : List Nat) : Ordering :=
  let rec go : List Nat → List Nat → Ordering
    | [], b => if b.all (· = 0) then .eq else .lt
    | a, [] => if a.all (· = 0) then .eq else .gt
    | x :: a, y :: b => (compare x y).then (go a b)
  match a, b with
  | [], [] => .eq
  | [], _ => .gt
  | _, [] => .lt
  | a, b => go a b

/-- spec 070 FR24: version numbers are compared part by part, and an empty one is the greatest. -/
theorem versions_in_order : compareVersions [1, 2] [1, 2, 0] = .eq ∧ compareVersions [1, 10] [1, 9, 5] = .gt ∧ compareVersions [] [9] = .gt
    ∧ compareVersions [5] [5, 0, 1] = .lt := by decide +kernel

/-- The name in a URI `vnd.adobe.swname:…` (13.2.7.4.3: 0x2a81e5dc, 0xc5433d36, 0x49e4c6f9, 0xe4998943, 0x5a333f6f), or nothing for another
scheme. -/
def softwareName? (uri : String) : Option String :=
  let scheme := "vnd.adobe.swname:"
  if (uri.toList.take scheme.length).map Char.toLower != scheme.toList then none
  else
    let rec bytes : List Char → List UInt8
      | '%' :: a :: b :: rest => match hex? a, hex? b with
        | some a, some b => (16 * a + b).toUInt8 :: bytes rest
        | _, _ => 0x25 :: bytes (a :: b :: rest)
      | c :: rest => (String.singleton c).toUTF8.toList ++ bytes rest
      | [] => []
    String.fromUTF8? ⟨(bytes (uri.toList.drop scheme.length)).toArray⟩
where
  hex? (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87) else none

/-- Whether a software identifier has only what is known (13.2.7.4.1, 0x44f9a55e), and no version number below 0 (13.2.7.4.4, 0xeb8ab1ec). -/
def isRecognized (place : Place) (identifier : Dictionary) : Bool :=
  let isVersion (key : String) : Bool := match (place.find? identifier key).map place.follow with
    | none => true
    | some (.array items) => items.all fun item => match place.follow item with | .integer n => 0 ≤ n | _ => false
    | some _ => false
  identifier.all (fun (key, _) => ["Type", "U", "L", "LI", "H", "HI", "OS"].contains key) && isVersion "L" && isVersion "H"

/-- What a software identifier says of a program, as far as it is known (13.2.7.4.1, 0xa172abec; 13.2.7.4.2: 0x543ffed9, 0xb7d01aec,
0xd7ac6159, 0xe476613c, 0x3b2d8c91; 13.2.7.4.3, 0x92b8dd67; table 303: 0x1752221f, 0xf700d22c, 0xbf652006, 0xa9949641): the name, a range of
versions and the systems. Without `L` every version is high enough, and only an empty one is where `L` is empty itself. -/
def isSoftware (place : Place) (identifier : Dictionary) (name : String) (version : List Nat) (system : String) : Bool :=
  let get := Gen.SoftwareIdentifier.get place identifier
  let array (entry : Entry) (default : List Nat) : List Nat := match get entry with
    | some (.array items) => (items.mapM fun item => match place.follow item with
      | .integer n => if 0 ≤ n then some n.toNat else none
      | _ => none).getD default
    | _ => default
  let (low, high) := (array Gen.SoftwareIdentifier.L [0], array Gen.SoftwareIdentifier.H [])
  let isAbove := match compareVersions version low with
    | .gt => true
    | .eq => get Gen.SoftwareIdentifier.LI != some (.boolean false)
    | .lt => false
  let isBelow := match compareVersions version high with
    | .lt => true
    | .eq => get Gen.SoftwareIdentifier.HI != some (.boolean false)
    | .gt => false
  let systems := match get Gen.SoftwareIdentifier.OS with
    | some (.array items) => items.filterMap fun item => match place.follow item with | .string bytes => some (textOf bytes) | _ => none
    | _ => []
  softwareName? ((textOf? (get Gen.SoftwareIdentifier.U)).getD "") == some name && isAbove && isBelow
      && (systems.isEmpty || systems.contains system)

/-- The same, and `none` where the dictionary has what nobody knows. -/
def isSoftware? (place : Place) (identifier : Dictionary) (name : String) (version : List Nat) (system : String) : Option Bool :=
  if isRecognized place identifier then some (isSoftware place identifier name version system) else none

/-- Whether the criteria of a rendition are met (0x89a246c4, 0x7cf05442, 0x4ce8ec99, 0x9f051ffc; tables 278 to 281: 0xdef32dfe, 0x4ce8ec99,
0x6bc0473a, 0x005d0736, 0x59b7ac89, 0x3710214d, 0xf92df387, 0x7bec4c2d, 0xd837c0cd, 0x5f5e666e, 0x5f59929d, 0x90e7248c, 0xf9f31b19,
0x50770ae4): all of them, wherever they stand, but for unknown ones in `BE`. -/
def meetsCriteria (place : Place) (system : System) (rendition : Dictionary) : Bool :=
  let criteria (key : String) : Dictionary :=
    let part := (((place.find? rendition key).map place.follow).map Object.entries).getD []
    (((place.find? part "C").map place.follow).map Object.entries).getD []
  let (required, wished) := (criteria "MH", criteria "BE")
  let is (isRequired : Bool) : String × Object → Bool := fun (key, value) =>
    let value := place.follow value
    let entries := value.entries
    -- Without `M` it is the one that has most of the window (tables 280 and 281), and a value that none of them has means no monitor.
    let monitor? : Option (Nat × Nat × Nat) := match (place.find? entries "M").map place.follow with
      | none => system.monitor? 0
      | some (.integer n) => if 0 ≤ n then system.monitor? n.toNat else none
      | some _ => none
    let list : List Object := match value with | .array items => items | _ => []
    match key, value with
    | "Type", _ => true
    | "A", .boolean b => b == system.hearsDescriptions
    | "C", .boolean b => b == system.seesCaptions
    | "O", .boolean b => b == system.hearsOverdubs
    | "S", .boolean b => b == system.seesSubtitles
    | "R", .integer n => n ≤ system.bitsPerSecond
    | "D", _ => match (place.find? entries "V").map place.follow, monitor? with
      | some (.integer n), some (bits, _, _) => n ≤ bits
      | _, _ => false
    | "Z", _ => match (place.find? entries "V").bind (Function.numbers? place), monitor? with
      | some [w, h], some (_, width, height) => w ≤ width && h ≤ height
      | _, _ => false
    | "V", _ =>
      list.isEmpty
          || list.any fun item => isSoftware? place (place.follow item).entries system.software.1 system.software.2 system.operatingSystem
              == some true
    | "P", _ =>
      let versions := list.filterMap fun item => match place.follow item with | .name name => (File.place.later? (.name name)) | _ => none
      match versions with
      | [] => true
      | first :: rest => !(compare system.version first).isLT && rest.all fun last => !(compare system.version last).isGT
    -- The same tag, or only a language here that one of them begins with (0x50770ae4): `en` fits `en-US`, and `en-US` doesn't fit `en`.
    | "L", _ => list.isEmpty || list.any fun item =>
      let (wanted, own) := (((textOf? (some (place.follow item))).getD "").toLower, system.language.toLower)
      wanted == own || !own.contains '-' && OptionalContent.primaryOf wanted == own
    | _, _ => !isRequired
  required.all (is true) && (wished.filter fun (key, _) => (required.lookup key).isNone).all (is false)

/-! ## Renditions (13.2.3) -/

/-- What is to be played, how and where (0x4632c438; table 282: 0x119f33cb, 0x1cabe379, 0xb2b47c1c). -/
structure Rendition where
  name : String
  clip : Option Object
  parameters : Dictionary
  screen : Dictionary

/-- The first rendition of a tree that can be played (0x8a04ba33; 13.2.3.3: 0xe47113b0, 0x702cc2ad, 0x35752a04, 0x4b918ebc; table 283,
0x251a3ab1): one that is a list is left out as a whole where its own criteria are not met. `isPlayable` says it of a rendition of media
(13.2.3.2, 0x164e0ed8). One that was looked at already can't be the first. -/
def chosen (place : Place) (limits : Limits) (system : System) (isPlayable : Rendition → Bool) (objects : List Object)
    : Except Stop (Option Rendition) := do
  let step (_ : Unit) (object : Object) : Except Stop (Step Unit (Option Rendition)) := .ok <|
    let entries := (place.follow object).entries
    let get := Gen.Rendition.get place entries
    if !meetsCriteria place system entries then .nothing
    else match nameIn (get Gen.Rendition.S) with
      | "SR" =>
        let own := match Gen.SelectorRendition.get place entries Gen.SelectorRendition.R with | some (.array items) => items | _ => []
        .around (own.map ((), ·)) (·.findSome? id)
      | "MR" =>
        let part (entry : Entry) : Dictionary := ((Gen.MediaRendition.get place entries entry).map Object.entries).getD []
        let one : Rendition := { name := (textOf? (get Gen.Rendition.N)).getD "", clip := place.find? entries "C"
                                 parameters := part Gen.MediaRendition.P, screen := part Gen.MediaRendition.SP }
        if isPlayable one then .single (some one) else .nothing
      | _ => .nothing
  return (← place.nested limits "renditions" .known step (objects.map ((), ·))).findSome? id

/-- The renditions of a document by their names, which are UTF-16 (table 32, 0x1fce8f55). -/
def _root_.Pdf.File.renditions (file : File) : Except Fault (List (String × Object)) := do
  return (← file.namesOf "Renditions").map fun (name, object) => (textOf name, object)

/-! ## Clips (13.2.4) -/

/-- How long a timespan is, in seconds (13.2.6.3, 0xae17e207; table 300: 0x85ab38ad, 0x16662d8d, 0x9b32e836, 0xce771a65): nothing for one of a type that nobody
knows, and for one below 0, so that what has to have it can't be played (0x01280c7f). -/
def seconds? (place : Place) (span : Dictionary) : Option Rat := do
  guard (nameIn (Gen.Timespan.get place span Gen.Timespan.S) == "S")
  let time ← (Gen.Timespan.get place span Gen.Timespan.V).bind Object.number?
  if 0 ≤ time then some time else none

/-- A place in something that plays (13.2.6.2: 0x1bd61a60, 0x5a12f873; tables 296 to 299: 0x771b58a5, 0x450410b9, 0x3493a117). -/
inductive Offset where
  | seconds (time : Rat)
  | frame (frame : Nat)
  | marker (name : String)
deriving Repr, DecidableEq

/-- An offset, or nothing for one of a type that nobody knows and for one with a timespan that is none (tables 296 and 297: 0x01280c7f, 0xd4ba1ca4). -/
def Offset.read? (place : Place) (object : Option Object) : Option Offset := do
  let entries := (place.follow (← object)).entries
  match nameIn (Gen.MediaOffset.get place entries Gen.MediaOffset.S) with
  | "T" => return .seconds (← seconds? place (← Gen.MediaOffsetTime.get place entries Gen.MediaOffsetTime.T).entries)
  | "F" => match Gen.MediaOffsetFrame.get place entries Gen.MediaOffsetFrame.F with
    | some (.integer n) => if 0 ≤ n then some (.frame n.toNat) else none
    | _ => none
  | "M" => (textOf? (Gen.MediaOffsetMarker.get place entries Gen.MediaOffsetMarker.M)).map .marker
  | _ => none

/-- What is known of a file of media: its length and where its frames and markers are, in seconds. Something without time, like a picture,
has none. -/
structure Timeline where
  duration : Option Rat
  frame? : Nat → Option Rat := fun _ => none
  marker? : String → Option Rat := fun _ => none

/-- A part of a file, from one second to another; `none` at the end is all that there is. -/
structure Span where
  start : Rat := 0
  stop : Option Rat := none
deriving Repr, DecidableEq

/-- What a clip is in the end: the data with all that is said of them, which part of them, and whether this part has to be kept to
(13.2.4.3: 0x7d2c0b84, 0x4a810540, 0xfa9ba90a, 0x79793e01). -/
structure Clip where
  data : Dictionary
  sections : List (Option (Offset × Bool) × Option (Offset × Bool))

/-- Whether the data of a clip can be played at all (13.2.4.2, 0xbe27e720, 0x4817d3f8): they are another file with a whole file
specification, or a form, and each says itself what it is. An entry of the permissions or of `MH` that nobody knows is against it. A value
of `TF` that nobody knows is not, since its table says what that means (table 286, 0xa0fd6661). -/
def isData (place : Place) (entries : Dictionary) : Bool :=
  let nameOf (own : Dictionary) (key : String) : String := nameIn ((place.find? own key).map place.follow)
  let isTyped := match (place.find? entries "D").map place.follow with
    | some (.dictionary own) => nameOf own "Type" == "Filespec"
    | some (.stream own _) => nameOf own "Type" == "XObject" && nameOf own "Subtype" == "Form"
    | _ => false
  let permissions := (((place.find? entries "P").map place.follow).map Object.entries).getD []
  let isPermission : String × Object → Bool := fun (key, value) => match key, place.follow value with
    | "Type", .name name => name == "MediaPermissions"
    | "TF", .string _ => true
    | _, _ => false
  isTyped && permissions.all isPermission && isViable ["BU"] (fun one => one.value matches .string _) (choices place entries)

/-- The sections of a clip, and behind them its data: each section names what it is a part of (13.2.4.3, 0x2266be32). -/
def clipRow (place : Place) (object : Object) : Except Fault (List Object) :=
  place.chain (fun entries => if nameIn (Gen.MediaClip.get place entries Gen.MediaClip.S) == "MCS" then some "D" else none) (some object)

/-- The clip that an object leads to, by the sections before it, the innermost first (13.2.4.3, 0xc487eeed, 0x2266be32). What `MH` has in
one of them is as strict for all that are nearer to the data, and a beginning or an end there that nobody knows can't be played (13.2.2, 0x084418ad). -/
def clip? (place : Place) (object : Object) : Except Fault (Option Clip) := do
  return go false false [] ((← clipRow place object).map fun one => (place.follow one).entries)
where
  go (strictStart strictStop : Bool) (sections : List (Option (Offset × Bool) × Option (Offset × Bool))) : List Dictionary → Option Clip
    | [] => none
    | entries :: rest => match nameIn (Gen.MediaClip.get place entries Gen.MediaClip.S) with
      | "MCD" => if isData place entries then some { data := entries, sections } else none
      | "MCS" =>
        let all := choices place entries
        let one (key : String) (strict : Bool) : Option (Offset × Bool) := (all.find? (·.key == key)).bind fun choice =>
          (Offset.read? place (some choice.value)).map (·, choice.isRequired || strict)
        let (start, stop) := (one "B" strictStart, one "E" strictStop)
        if isViable ["B", "E"] (fun choice => (Offset.read? place (some choice.value)).isSome) all then
          go (strictStart || start.any (·.2)) (strictStop || stop.any (·.2)) ((start, stop) :: sections) rest
        else none
      | _ => none

/-- The part of the data that is played (0xd6e87c3b, 0xcabae946, 0x010cb444, 0xb0a9f4ed, 0xd159853f, 0x7b63afc0): each section counts from
where the one below it begins and ends no later than that; a marker is one of the data themselves, and says nothing where it is outside.
What ends before it begins is empty. -/
def Clip.span (clip : Clip) (timeline : Timeline) : Span :=
  if timeline.duration.isNone then {}
  else clip.sections.foldl (init := ({ start := 0, stop := timeline.duration } : Span)) fun span ends =>
    let (start, stop) : Option (Offset × Bool) × Option (Offset × Bool) := ends
    let isInside (t : Rat) : Bool := span.start ≤ t && span.stop.all (t ≤ ·)
    let at' (offset : Option (Offset × Bool)) : Option Rat := match offset with
      | some (Offset.seconds t, _) => some (span.start + t)
      | some (Offset.frame n, _) => (timeline.frame? n).map (span.start + ·)
      | some (Offset.marker name, _) => (timeline.marker? name).filter isInside
      | none => none
    let begin' := (at' start).getD span.start
    let end' := match at' stop, span.stop with | some t, some last => some (min t last) | some t, none => some t | none, last => last
    { start := begin', stop := end'.map (max begin') }

/-- What a viewer calls a clip to its user (table 284, 0xae1e441d): that of the nearest section with a name, or of its data. -/
def clipName? (place : Place) (object : Object) : Except Fault (Option String) := do
  return (← clipRow place object).findSome? fun one => textOf? (Gen.MediaClip.get place (place.follow one).entries Gen.MediaClip.N)

/-- The data of a clip (13.2.4.2: 0x2f79f9a4, 0x8c8348ef, 0x508760b3, 0x86ea2014, 0x5916e41e, 0x4817d3f8): another file or a form, which the
viewer paints itself, with a type that the clip says and no other. -/
inductive ClipData where
  | file (file : FileSpecification) (mediaType : Option String)
  | form (entries : Dictionary) (data : ByteArray)

def Clip.source? (clip : Clip) (place : Place) : Option ClipData :=
  match (place.find? clip.data "D").map place.follow with
  | some (.stream entries data) => some (.form entries data)
  | some object =>
    (place.fileSpecification? object).map fun file => .file file (textOf? (Gen.MediaClipData.get place clip.data Gen.MediaClipData.CT))
  | none => none

/-- What is shown or said in place of a clip that can't be played, in the language of its reader (tables 285 and 288: 0x0958eb51,
0x84dcc1e3; 14.9.2.4): its own text, or that of what it is a section of. -/
def alternative? (place : Place) (language : String) (object : Object) : Except Fault (Option String) := do
  return (← clipRow place object).findSome? fun one =>
    (place.find? (place.follow one).entries "Alt").bind fun texts => textFor (place.languageTexts texts) language

/-- What relative names in the data are relative to (13.2.4.2: 0xef6d9c60, 0xb29d4eee, 0x2c564ead, 0x7e3d667f, 0x2119e4f1, 0xf56734d7; table
287, 0x48ddfba2): what the data say themselves, then `BU`, and for a file that is inside of the document the place of that. -/
def Clip.base? (clip : Clip) (place : Place) (ofData document : Option String) (isEmbedded : Bool) : Option String :=
  ofData <|> textOf? (value? (choices place clip.data) "BU") <|> if isEmbedded then document else none

/-- Who may make a file of the data for a while (table 286, 0xa0fd6661): `TEMPNEVER`, `TEMPEXTRACT`, `TEMPACCESS` or `TEMPALWAYS`, and the
first for all that nobody knows. -/
def Clip.permission (clip : Clip) (place : Place) : String :=
  let own := ((Gen.MediaClipData.get place clip.data Gen.MediaClipData.P).map Object.entries).getD []
  match textOf? (Gen.MediaPermissions.get place own Gen.MediaPermissions.TF) with
  | some name => if ["TEMPEXTRACT", "TEMPACCESS", "TEMPALWAYS"].contains name then name else "TEMPNEVER"
  | none => "TEMPNEVER"

/-! ## How it is played (13.2.5: 0xf72967d9, 0xc004bddd) -/

/-- How a picture fits into the rectangle where it plays (table 291, 0x5ac2e5a1): 0 all of it, 1 all of the rectangle, 2 both, 3 with bars
to move it, 4 what fits, and 5 as the player likes (0xd22a798f, 0x8d75a8d3, 0xbb33cf0a, 0x7be63ef6, 0x84276c60, 0x89deaa22). -/
def fitted (mode : Nat) (width height rectWidth rectHeight : Rat) : Rat × Rat :=
  if width = 0 || height = 0 then (rectWidth, rectHeight)
  else
    let (sx, sy) := (rectWidth / width, rectHeight / height)
    match mode with
    | 0 => (width * min sx sy, height * min sx sy)
    | 1 => (width * max sx sy, height * max sx sy)
    | 2 => (rectWidth, rectHeight)
    | _ => (width, height)

/-- How something is played (table 291: 0xca70cc29, 0x74c1ee8d, 0x79929299, 0x6fb3e115, 0xbbcbd086, 0x4c28f0bf). -/
structure Playback where
  /-- In hundredths. -/
  volume : Rat
  showsControls : Bool
  fit : Nat
  /-- In seconds; `none` is for ever, and nothing here for as long as it is itself (table 292: 0xcb690066, 0xc29018e7). -/
  duration : Option (Option Rat)
  playsAtOnce : Bool
  /-- How often, 0 for ever. -/
  repeats : Rat
deriving Repr, DecidableEq

/-- How long something is to be played (table 292: 0x22d014be, 0xcb690066, 0xc29018e7): `I` as long as it is itself, `F` for ever, and `T` for so many seconds.
Nothing for a type that nobody knows, and for a timespan that is none. -/
def duration? (place : Place) (entries : Dictionary) : Option (Option (Option Rat)) :=
  match nameIn ((place.find? entries "S").map place.follow) with
  | "I" => some none
  | "F" => some (some none)
  | "T" => (((place.find? entries "T").map place.follow).bind fun span => seconds? place span.entries).map (some ∘ some)
  | _ => none

/-- The parameters of a rendition, or nothing where it can't be played with them. -/
def Playback.read? (place : Place) (entries : Dictionary) : Option Playback := do
  let all := choices place entries
  let isKnown (choice : Choice) : Bool := match choice.key, choice.value with
    | "V", value | "RC", value => (value.number?).any (0 ≤ ·)
    | "F", .integer n => 0 ≤ n && n ≤ 5
    | "F", _ => false
    | "C", .boolean _ | "A", .boolean _ => true
    | "D", value => (duration? place value.entries).isSome
    | _, _ => false
  guard (isViable ["V", "C", "F", "D", "A", "RC"] isKnown all)
  let table := Gen.MediaPlayParametersMhBe
  let mode (object : Option Object) : Option Nat := match object with
    | some (.integer n) => if 0 ≤ n && n ≤ 5 then some n.toNat else none
    | _ => none
  let number (key : String) : Rat := (number? all key <|> (table.default? key).bind Object.number?).getD 0
  let isOn (key : String) : Bool := match value? all key with | some (.boolean b) => b | _ => flagOf (table.default? key)
  let duration := ((value? all "D").bind fun own => duration? place own.entries).join
  return { volume := max 0 (number "V"), showsControls := isOn "C", fit := (mode (value? all "F") <|> mode (table.default? "F")).getD 0
           duration, playsAtOnce := isOn "A", repeats := max 0 (number "RC") }

/-- What is there at a second after the beginning (0xc2c7bab5, 0x5ce99530, 0x14710edb, 0x71b26176, 0x0d658c83): a place in the data, and
whether it stands still there, without a sound. After the end there is nothing. -/
def Playback.at? (playback : Playback) (span : Span) (time : Rat) : Option (Rat × Bool) :=
  let own := span.stop.map (· - span.start)
  let whole : Option Rat := match playback.duration with | none => own | some duration => duration
  let inLoop : Option Rat := match whole with
    | none => some time
    | some length =>
      if length = 0 then none
      else if playback.repeats = 0 || time < length * playback.repeats then some (time - length * (time / length).floor) else none
  inLoop.map fun t => match own with
    | some own => if t < own then (span.start + t, false) else (span.start + own, true)
    | none => (span.start, true)

/-! ## Who plays it (13.2.7: 0xb68fd832, 0x4e855cba, 0x73f24166; 13.2.7.3: 0xf64c5b2e, 0xdf2fe465, 0x53d08f90) -/

/-- The players that a dictionary names (13.2.7.2.1: 0xeba7f2ce, 0x2ce80f8f, 0xb341153c, 0x3fb780be; tables 301 and 302: 0x4dd2dfa5,
0x4a77c9c8, 0x861747bb, 0x6c967e72, 0x2858522e): one of which it has to be, some that would do, and some that may not. One that says what
nobody knows is one of the last. -/
structure Players where
  must : List Dictionary
  may : List Dictionary
  mustNot : List Dictionary

def Players.read (place : Place) (entries : Dictionary) : Players :=
  let get := Gen.MediaPlayers.get place entries
  let list (entry : Entry) : List (Dictionary × Bool) := match get entry with
    | some (.array items) => items.map fun item =>
      let own := (place.follow item).entries
      let identifier := (((place.find? own "PID").map place.follow).map Object.entries).getD []
      (identifier, isRecognized place identifier && isViable [] (fun _ => false) (choices place own))
    | _ => []
  let (must, may, not) := (list Gen.MediaPlayers.MU, list Gen.MediaPlayers.A, list Gen.MediaPlayers.NU)
  let good (all : List (Dictionary × Bool)) := (all.filter (·.2)).map (·.1)
  { must := good must, may := if (good must).isEmpty then good may else []
    mustNot := (not ++ must.filter (!·.2) ++ may.filter (!·.2)).map (·.1) }

/-- Whether a player on the machine may be used (13.2.7.2.2: 0x976d881e, 0x39c4e5c2), by the players of the clip and of the parameters. Of
an identifier that is known only in part, what is known counts against a player. -/
def isPlayerAllowed (place : Place) (ofClip ofParameters : Players) (hasType supportsType : Bool) (name : String) (version : List Nat)
    (system : String) : Bool :=
  let isIn (all : List Dictionary) : Bool := all.any fun identifier => isSoftware place identifier name version system
  let both := [ofClip, ofParameters]
  !(hasType && !supportsType) && !both.any (fun players => isIn players.mustNot)
      && both.all (fun players => players.must.isEmpty || isIn players.must)
    && !(both.all (·.must.isEmpty) && !hasType && !both.any fun players => isIn players.may)

/-! ## Where it plays (13.2.6: 0x34ff4b92, 0xd87f3344, 0xa598207f) -/

/-- A window for something that plays (table 294: 0xc7a86766, 0x57e74df6, 0x96d84b2f, 0x3ae9ef60, 0x90fa5de3, 0x28707e38, 0x5280d4e2,
0xceb2b1bd, 0x729531a8, 0x6fa77218, 0x8842cd1a, 0xf48e0dd2, 0xfe22aba8): 0 one of its own, 1 the whole screen, 2 none that is seen, 3 the
rectangle of the annotation. -/
structure Screen where
  window : Nat
  /-- The color behind it and how much of that is there; neither counts for a window that nobody sees. -/
  color : Option (List Rat)
  opacity : Rat
  monitor : Nat
  /-- A window of its own: its size without its title, beside what it is placed (0 the document, 1 the viewer, 2 the screen, 3 a monitor),
  where of nine places, and what if that is off the screen (0 anything, 1 move it, 2 don't play). -/
  size : Rat × Rat
  relativeTo : Nat
  position : Nat
  offscreen : Nat
  hasTitle : Bool
  canClose : Bool
  /-- 0 fixed, 1 in the same proportion, 2 in any. -/
  resizing : Nat
  title : String
deriving Repr, DecidableEq

/-- The parameters for a screen, where those for a window of its own count one by one as if they stood in the same dictionary (13.2.6.1:
0x0539c58c, 0x28619004, 0xb2a4af7a, 0xda4ea30b, 0xdfb378a0; table 295), and only for such a window. A value that nobody knows is as if it
were not there where it is only wished (table 294, 0xba84f2ec). The title is that for the language of the reader (14.9.2.4), and it is
there, as what closes the window is, only with a bar for it. Color, opacity and monitor count where the kind of window has a use for them
(0x4471dfff). -/
def Screen.read? (place : Place) (entries : Dictionary) (language : String := "") : Option Screen := do
  let (screen, own) := (Gen.MediaScreenParametersMhBe, Gen.FloatingWindowParameters)
  let isIn (most : Int) : Object → Bool | .integer n => 0 ≤ n && n ≤ most | _ => false
  let natural (all : List Choice) (table : Table) (key : String) (most : Int) : Nat :=
    match (value? all key).filter (isIn most) <|> table.default? key with
    | some (.integer n) => n.toNat
    | _ => 0
  let outer := (choices place entries).filter (·.key != "F")
  let kind : Nat := natural outer screen "W" 3
  let (isFloating, isFull, isHidden) : Bool × Bool × Bool := (kind == 0, kind == 1, kind == 2)
  let part (key : String) : Dictionary :=
    let own := (((place.find? entries key).map place.follow).map Object.entries).getD []
    (((place.find? own "F").map place.follow).map Object.entries).getD []
  let window := if isFloating then choices place [("MH", .dictionary (part "MH")), ("BE", .dictionary (part "BE"))] else []
  guard (isViable ["W", "B", "O", "M"] (fun one => match one.key with
    | "W" => isIn 3 one.value | "M" => isIn 6 one.value | "B" => ((Function.numbers? place one.value).map (·.length)) == some 3
    | _ => (one.value.number?).any fun x => 0 ≤ x && x ≤ 1) outer)
  guard (isViable ["D", "RT", "P", "O", "T", "UC", "R", "TT"] (fun one => match one.key with
    | "D" => ((Function.numbers? place one.value).map (·.length)) == some 2 | "RT" => isIn 3 one.value | "P" => isIn 8 one.value
    | "O" => isIn 2 one.value | "R" => isIn 2 one.value | _ => true) window)
  let isOn (key : String) : Bool := match value? window key with | some (.boolean b) => b | _ => flagOf (own.default? key)
  let hasTitle := isOn "T"
  return {
    window := kind, color := if isHidden then none else (value? outer "B").bind (Function.numbers? place)
    opacity := if isFull || isHidden then 1
      else ColorSpace.unit.clip ((number? outer "O" <|> (screen.default? "O").bind Object.number?).getD 0)
    monitor := if isFloating || isFull then natural outer screen "M" 6 else 0
    size := match (value? window "D").bind (Function.numbers? place) with | some [w, h] => (w, h) | _ => (0, 0)
    relativeTo := natural window own "RT" 3, position := natural window own "P" 8, offscreen := natural window own "O" 2
    hasTitle, canClose := hasTitle && isOn "UC", resizing := natural window own "R" 2
    title := if hasTitle then ((value? window "TT").bind fun texts => textFor (place.languageTexts texts) language).getD "" else "" }

/-- Where a window of its own begins (0x06adaed9, 0xd8f917f8; table 295: 0x27af94a2, 0x2bcc61a4, 0x9984b31e, 0x20ac890d, 0x55df4f1e,
0xbc198ad7, 0x17aac04d), for the rectangle beside which it is placed and its size with all that is around it, both with y downwards: in one
of nine places, by rows. Later it moves by itself. -/
def Screen.origin (screen : Screen) (left top width height ownWidth ownHeight : Rat) : Rat × Rat :=
  let along (i : Nat) (start length own : Rat) : Rat := start + (length - own) * (i : Rat) / 2
  (along (screen.position % 3) left width ownWidth, along (screen.position / 3) top height ownHeight)

/-- Whether a rendition can be played on a machine (13.2.3.2, 0x164e0ed8): its clip, its parameters and its place on the screen each have to
allow it, and so do both of the dictionaries that name players, which are fit only where some player is (table 285, 0x96ae2773; table 290,
0xc75decaf). A form is for the viewer itself (13.2.4.2, 0x508760b3). Without a clip the parameters have to name a player (0x62a67971). -/
def isPlayable (place : Place) (system : System) (rendition : Rendition) : Except Fault Bool := do
  let playersOf (table : Table) (entry : Entry) (entries : Dictionary) : Players :=
    Players.read place (((table.get place entries entry).map Object.entries).getD [])
  let ofParameters := playersOf Gen.MediaPlayParameters Gen.MediaPlayParameters.PL rendition.parameters
  let hasPlayer (ofClip : Players) (type : Option String) (needsBase : Bool) : Bool := system.players.any fun player =>
    (player.takesBase || !needsBase)
      && isPlayerAllowed place ofClip ofParameters type.isSome (type.any player.plays) player.name player.version system.operatingSystem
  let isClip ← match rendition.clip with
    | none => pure (!(ofParameters.must.isEmpty && ofParameters.may.isEmpty) && hasPlayer ⟨[], [], []⟩ none false)
    | some object => match ← clip? place object with
      | none => pure false
      | some clip => pure <| match clip.source? place with
        | some (.form ..) => true
        | some (.file _ type) => hasPlayer (playersOf Gen.MediaClipData Gen.MediaClipData.PL clip.data) type
          ((choices place clip.data).any fun one => one.key == "BU" && one.isRequired)
        | none => false
  return isClip && (Playback.read? place rendition.parameters).isSome && (Screen.read? place rendition.screen).isSome

end Media

/-! ## Sounds and movies of older files (13.3, 13.4) -/

/-- A sound (0x538c3468, 0x8876011d): its samples, or another file (0xe7120b8a, 0x9ec4a4ea, 0x8a711c92). -/
structure SoundData where
  /-- How many samples a second has for each channel. -/
  rate : Rat
  channels : Nat
  bits : Nat
  /-- `Raw`, `Signed`, `muLaw` or `ALaw`. -/
  encoding : String
  data : ByteArray ⊕ FileSpecification

namespace SoundData

def read? (place : Place) (object : Object) (limits : Limits := {}) : Except Stop (Option SoundData) := do
  let .stream entries data := place.follow object | return none
  let get := Gen.Sound.get place entries
  -- 0x8aafb052
  if (get Gen.Sound.CO).isSome then throw (.unsupported "a compressed sound (table 305)")
  let natural (entry : Entry) (default : Nat) : Nat := ((get entry).bind Object.natural?).getD default
  let data ← match (Gen.Stream.get place entries Gen.Stream.F).bind place.fileSpecification? with
    | some file => pure (.inr file)
    | none => (decoded place entries data limits).map .inl
  return some { rate := ((get Gen.Sound.R).bind Object.number?).getD 0, channels := natural Gen.Sound.C 1, bits := natural Gen.Sound.B 8
                encoding := nameIn (get Gen.Sound.E) "Raw", data }

/-- The segments of A-law: how many intervals each has and how large they are (ITU-T G.711, table 1a, column 2). -/
def aLaw : List (Nat × Nat) := [(32, 2), (16, 4), (16, 8), (16, 16), (16, 32), (16, 64), (16, 128)]

/-- Those of μ-law (ITU-T G.711, table 2a, column 2). -/
def muLaw : List (Nat × Nat) := [(1, 1), (15, 2), (16, 4), (16, 8), (16, 16), (16, 32), (16, 64), (16, 128), (16, 256)]

/-- The decision value with a number, `x n`: as far from 0 as all intervals before it reach (ITU-T G.711, tables 1a and 2a, column 5). That with the number 128 is the largest one. -/
def decisionValue : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (count, size) :: rest, n => min n count * size + decisionValue rest (n - count)

/-- What a character signal stands for, as a part of the largest value of its law. Its first bit says whether it is positive. Of A-law the even bits are inverted, and then the signal of the
interval from `x n` to `x (n + 1)` is `128 + n`, or `n` for a negative one; of μ-law it is `255 - n` and `127 - n` (ITU-T G.711, tables 1a to 2b, note 2). The value at the output of a
decoder is the middle of that interval (note 3), and 0 for the first one of μ-law. -/
def ofLaw (isMu : Bool) (signal : Nat) : Rat :=
  let law := if isMu then muLaw else aLaw
  let own := if isMu then signal else signal ^^^ 0x55
  let n := if isMu then 127 - own % 128 else own % 128
  let size : Rat := if isMu && n = 0 then 0 else ((decisionValue law n + decisionValue law (n + 1) : Nat) : Rat) / 2
  (if 128 ≤ own then size else -size) / decisionValue law 128

/-- spec 070 FR24: the two laws have the values of the tables of ITU-T G.711: decision values and values at the output of a decoder for the signals that are printed in tables 1a to 2b, whose
largest values are 4096 and 8159. -/
theorem laws_have_the_printed_values :
    ([0, 1, 32, 33, 48, 49, 64, 65, 80, 81, 96, 97, 112, 113, 127, 128].map (decisionValue aLaw)
        = [0, 2, 64, 68, 128, 136, 256, 272, 512, 544, 1024, 1088, 2048, 2176, 3968, 4096])
      ∧ ([0, 1, 2, 16, 17, 32, 33, 48, 49, 64, 65, 80, 81, 96, 97, 112, 113, 126, 127, 128].map (decisionValue muLaw)
        = [0, 1, 3, 31, 35, 95, 103, 223, 239, 479, 511, 991, 1055, 2015, 2143, 4063, 4319, 7647, 7903, 8159])
      ∧ ([255, 240, 224, 208, 192, 176, 160, 128, 0, 32, 48, 64, 80, 96, 112, 127].map (fun own => ofLaw false (own ^^^ 0x55) * 4096)
        = [4032, 2112, 1056, 528, 264, 132, 66, 1, -1, -66, -132, -264, -528, -1056, -2112, -4032])
      ∧ ([128, 143, 159, 175, 191, 207, 223, 239, 254, 255, 127, 126, 111, 95, 79, 63, 47, 31, 15, 1, 0].map (fun own => ofLaw true own * 8159)
        = [8031, 4191, 2079, 1023, 495, 231, 99, 33, 2, 0, 0, -2, -33, -99, -231, -495, -1023, -2079, -4191, -7775, -8031]) := by decide +kernel

/-- The value of a sample of a channel, from -1 to 1 (0x7451e59e, 0x9c5c4365, 0x6b33c865, 0x7523b1af): the high bits first, without anything
between two samples, and the left channel before the right one. -/
def sampleAt? (sound : SoundData) (channel index : Nat) : Option Rat := do
  let .inl data := sound.data | none
  let start := (index * sound.channels + channel) * sound.bits
  guard (channel < sound.channels && 0 < sound.bits && start + sound.bits ≤ 8 * data.size)
  let value : Nat :=
    (List.range sound.bits).foldl (fun n i => 2 * n + if (data[(start + i) / 8]?.getD 0).toNat.testBit (7 - (start + i) % 8) then 1
      else 0) 0
  let half : Nat := 2 ^ (sound.bits - 1)
  match sound.encoding with
  | "Raw" => some ((((value : Int) - half : Int) : Rat) / half)
  | "Signed" => some ((((if value < half then (value : Int) else (value : Int) - 2 * half) : Int) : Rat) / half)
  | "muLaw" => if sound.bits = 8 then some (ofLaw true value) else none
  | "ALaw" => if sound.bits = 8 then some (ofLaw false value) else none
  | _ => none

/-- How many samples each channel has. The formats that a player has to know are among these (0xf0d92de1, 0xa34e94af), and making another
rate of one is for the player (0x20bbc691). -/
def length (sound : SoundData) : Nat := match sound.data with
  | .inl data => if sound.channels * sound.bits = 0 then 0 else 8 * data.size / (sound.channels * sound.bits)
  | .inr _ => 0

end SoundData

/-- The two parts of a movie in its annotation: what it is, and how it is played. What an action says of the latter comes before what the
annotation itself says (0x8626c68b, 0xdaebabe3). -/
def movieParts (place : Place) (annotation action : Dictionary) : Dictionary × Dictionary :=
  let part (key : String) : Dictionary := (((place.find? annotation key).map place.follow).map Object.entries).getD []
  (part "Movie", action ++ part "A")

/-- A movie as it is, and how it is played (0x0a0ae2f2; tables 306 and 307: 0xafa85050, 0x5bf08ac7, 0xf1ce9063, 0xbe1acd71, 0xf90fc87d). -/
structure MovieData where
  file : Option FileSpecification
  /-- Its width and height in pixels, and by how much it is turned clockwise. -/
  size : Option (Rat × Rat)
  turned : Nat
  /-- A picture to show before it plays: one of its own, one in the movie itself, or none (0xb5fbb0af, 0xc2a726cb, 0xac7139d0). -/
  poster : Option Object ⊕ Unit
  /-- In seconds of the movie, from the beginning and to the end where nothing is said (0xb8344e05, 0xc6f5084c). -/
  start : Rat
  duration : Option Rat
  /-- Below 0 it plays backwards (0x9e2878e3). -/
  rate : Rat
  volume : Rat
  showsControls : Bool
  /-- `Once`, `Open`, `Repeat` or `Palindrome`. -/
  mode : String
  isWaitedFor : Bool
  /-- For a window of its own, how much larger than the movie it is, and where on the screen from 0 to 1 (0x14330e62, 0x89846c6a,
  0x581812a0, 0x6649bd3b, 0x75889b03, 0x095bd102). -/
  window : Option (Rat × Rat × Rat)

namespace MovieData

/-- A time of a movie (table 307: 0x7d76b6c7, 0x9ddc3f1a, 0x7c64975d, 0x246f1cf8, 0x28576588): a number in the movie's own units, of which a
second has `scale`, or with units of its own; one that needs more than 32 bits is a string of 8 bytes. -/
def time? (place : Place) (scale : Rat) (object : Object) : Option Rat :=
  let count (object : Object) : Option Int := match place.follow object with
    | .integer n => some n
    | .string bytes =>
      let n := codeNumber bytes.toList
      if bytes.size = 8 then some (if n < 2 ^ 63 then n else (n : Int) - 2 ^ 64) else none
    | _ => none
  match place.follow object with
  | .array [value, units] => do
    let n ← count value
    let units ← (place.follow units).number?
    if units = 0 then none else some (n / units)
  | object => (count object).map fun n => if scale = 0 then 0 else n / scale

/-- A movie by its two dictionaries. `scale` is how many units a second of it has. -/
def read (place : Place) (movie activation : Dictionary) (scale : Rat) : MovieData :=
  let (of, get) := (Gen.Movie.get place movie, Gen.MovieActivation.get place activation)
  let pair (object : Option Object) : Option (Rat × Rat) := match object.bind (Function.numbers? place) with
    | some [a, b] => some (a, b)
    | _ => none
  { file := (of Gen.Movie.F).bind place.fileSpecification?, size := pair (of Gen.Movie.Aspect)
    turned := match of Gen.Movie.Rotate with | some (.integer n) => ((n / 90) % 4).toNat | _ => 0
    poster := match of Gen.Movie.Poster with
      | some (.stream entries data) => .inl (some (.stream entries data))
      | some (.boolean true) => .inr ()
      | _ => .inl none
    start := ((get Gen.MovieActivation.Start).bind (time? place scale)).getD 0
    duration := (get Gen.MovieActivation.Duration).bind (time? place scale)
    rate := ((get Gen.MovieActivation.Rate).bind Object.number?).getD 1
    volume := ((get Gen.MovieActivation.Volume).bind Object.number?).getD 1
    showsControls := flagOf (get Gen.MovieActivation.ShowControls), mode := nameIn (get Gen.MovieActivation.Mode) "Once"
    isWaitedFor := flagOf (get Gen.MovieActivation.Synchronous)
    window := (pair (get Gen.MovieActivation.FWScale)).bind fun (n, d) => if d = 0 then none else
      let (x, y) := (pair (get Gen.MovieActivation.FWPosition)).getD (1 / 2, 1 / 2)
      some (n / d, x, y) }

end MovieData

/-! ## Other presentations (13.5, table 308) -/

/-- A slide show: files by their names, and the one that begins (0x3d23548e, 0xef227ce3, 0xcb350c5c). The names are UTF-8. -/
def File.slideshows (file : File) : Except Fault (List (String × List (String × Object) × String)) := do
  let place := file.place
  let text (bytes : ByteArray) : String := (String.fromUTF8? bytes).getD (textOf bytes)
  (← file.namesOf "AlternatePresentations").mapM fun (name, object) => do
    let entries := (place.follow object).entries
    let resources ← place.namesIn entries "Resources"
    let first := match Gen.Slideshow.get place entries Gen.Slideshow.StartResource with | some (.string name) => text name | _ => ""
    return (textOf name, resources.map fun (name, object) => (text name, object), first)

end Pdf
