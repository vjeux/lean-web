import Pdf.Interactive.Media
import Pdf.Run.Files

/-!
# What plays in a document (spec 070 FR24)

`"media"` is an entry for each annotation, action and named rendition that something can be played with: which rendition a system takes, the
part of the clip that is played, how, by whom and in what window. The system is that of the request, `"system"`: what its user wants to hear
and to see, how much a second of its way brings, its monitors, and the programs on it that play something, each with its types. Nothing is
decoded here: how long a file is comes with the request, too, as `"seconds"`, and how large its picture is, as `"width"` and `"height"`.
-/

namespace Pdf.Run.Playing

open Protocol (Json)
open Pdf.Media

/-! ## The system of a request -/

def versionOf (json : Option Json) : List Nat := match json with
  | some (.arr items) => items.filterMap Json.nat?
  | _ => []

def textIn (json : Json) (name : String) (default : String := "") : String := ((json.field? name).bind Json.str?).getD default

def natIn (json : Json) (name : String) (default : Nat := 0) : Nat := ((json.field? name).bind Json.nat?).getD default

def monitorOf (json : Json) : Monitor where
  share := natIn json "share"
  isPrimary := has json "primary"
  bits := natIn json "bits" 24
  width := natIn json "width"
  height := natIn json "height"

def playerOf (json : Json) : Player where
  name := textIn json "name"
  version := versionOf (json.field? "version")
  plays := match json.field? "plays" with
    | some (.arr types) => fun type => types.contains (.str type)
    | _ => fun _ => false
  takesBase := !(json.field? "takesBase" == some (.bool false))

def systemOf (json : Json) : System :=
  let monitors := (((json.field? "monitors").bind Json.arr?).getD []).map monitorOf
  { hearsDescriptions := has json "descriptions", seesCaptions := has json "captions", hearsOverdubs := has json "overdubs"
    seesSubtitles := has json "subtitles", bitsPerSecond := natIn json "bitsPerSecond"
    monitor? := fun which => (monitorFor? which monitors).map fun one => (one.bits, one.width, one.height)
    software := (textIn json "software", versionOf (json.field? "softwareVersion")), operatingSystem := textIn json "operatingSystem"
    language := textIn json "language" "en", players := (((json.field? "players").bind Json.arr?).getD []).map playerOf }

/-! ## A rendition -/

def ofOffset : Offset → Json
  | .seconds time => .arr [.str "seconds", .str (near time)]
  | .frame frame => .arr [.str "frame", .num frame]
  | .marker name => .arr [.str "marker", .str name]

/-- One end of a section, and whether it has to be kept to. -/
def ofEnd : Option (Offset × Bool) → Json
  | some (offset, isStrict) => .arr [ofOffset offset, .bool isStrict]
  | none => .null

def ofScreen (screen : Media.Screen) (area : Rectangle) (monitors : List Monitor) : Json :=
  -- A window of its own is placed beside a document, a program or a screen, of which only a monitor has a size here.
  let monitor := monitorFor? screen.monitor monitors
  let (width, height) : Rat × Rat := match monitor with | some one => (one.width, one.height) | none => (area.width, area.height)
  let (x, y) := screen.origin 0 0 width height screen.size.1 screen.size.2
  .obj [("window", .num screen.window), ("color", orNull numbers screen.color), ("opacity", .str (near screen.opacity)),
    ("title", .str screen.title),
    ("size", numbers [screen.size.1, screen.size.2]), ("beside", .num screen.relativeTo), ("position", numbers [x, y]),
    ("offscreen", .num screen.offscreen), ("titled", .bool screen.hasTitle), ("closes", .bool screen.canClose),
    ("resizing", .num screen.resizing)]

/-- How something is played whose picture has a size, in the rectangle of its annotation. -/
def ofPlayback (playback : Playback) (span : Media.Span) (times : List Rat) (size : Rat × Rat) (area : Rectangle) : Json :=
  let (width, height) := fitted playback.fit size.1 size.2 area.width area.height
  .obj [("volume", .str (near playback.volume)), ("controls", .bool playback.showsControls), ("size", numbers [width, height]),
    ("duration", match playback.duration with | none => .null | some none => .str "for ever" | some (some t) => .str (near t)),
    ("atOnce", .bool playback.playsAtOnce), ("repeats", .str (near playback.repeats)),
    ("at", .arr (times.map fun t => orNull (fun (place, isStill) => .arr [.str (near place), .bool isStill]) (playback.at? span t)))]

/-- What a clip has, as far as nobody has to decode it. -/
def ofClip (place : Place) (clip : Media.Clip) (timeline : Timeline) (document : Option String) : Json :=
  let span := clip.span timeline
  let source : List (String × Json) := match clip.source? place with
    | some (.file file type) => [("file", ofFile place file), ("type", orNull .str type),
        ("base", orNull .str (clip.base? place none document file.embedded.isSome))]
    | some (.form _ data) => [("form", .num data.size)]
    | none => []
  .obj (source ++ [("permission", .str (clip.permission place)),
    ("sections", .arr (clip.sections.map fun (start, stop) => .arr [ofEnd start, ofEnd stop])),
    ("from", .str (near span.start)), ("to", orNull (fun t => .str (near t)) span.stop)])

/-- The rendition that is played of some objects, and how. Where none can be, what is said of the first clip instead. -/
def ofRenditions (place : Place) (system : System) (monitors : List Monitor) (timeline : Timeline) (document : Option String)
    (times : List Rat)
    (size : Rat × Rat) (area : Rectangle) (objects : List Object) : Except Stop Json := do
  let canPlay (one : Rendition) : Bool := (isPlayable place system one).toOption.getD false
  match ← chosen place limits system canPlay objects with
  | none =>
    let instead ← (objects.mapM fun object => match place.find? (place.follow object).entries "C" with
      | some clip => alternative? place system.language clip
      | none => .ok none : Except Fault _)
    return .obj [("plays", .null), ("instead", orNull .str (instead.findSome? id))]
  | some one =>
    let clip ← (one.clip.mapM (clip? place ·) : Except Fault _)
    let clip := clip.join
    let span := (clip.map (·.span timeline)).getD {}
    return .obj [("plays", .str one.name), ("clip", orNull (ofClip place · timeline document) clip),
      ("how", orNull (ofPlayback · span times size area) (Playback.read? place one.parameters)),
      ("screen", orNull (ofScreen · area monitors) (Screen.read? place one.screen system.language))]

/-! ## Sounds, movies and slide shows (13.3 to 13.5) -/

def ofSound (place : Place) (object : Object) : Json := orStop (fun sound => match sound with
  | none => .null
  | some (sound : SoundData) =>
    .obj [("rate", .str (near sound.rate)), ("channels", .num sound.channels), ("bits", .num sound.bits), ("encoding", .str sound.encoding),
      ("file", match sound.data with | .inr file => ofFile place file | .inl _ => .null), ("samples", .num sound.length),
      -- The first samples of each channel say what its bytes mean.
      ("first", .arr ((List.range (min sound.channels 8)).map fun channel => .arr ((List.range (min sound.length 8)).map fun i =>
        orNull (fun x => .str (near x)) (sound.sampleAt? channel i))))]) (SoundData.read? place object limits)

def ofMovie (place : Place) (movie activation : Dictionary) (scale : Rat) : Json :=
  let own := MovieData.read place movie activation scale
  .obj [("file", orNull (ofFile place) own.file), ("size", orNull (fun (w, h) => numbers [w, h]) own.size), ("turned", .num own.turned),
    ("poster", match own.poster with | .inl (some _) => .str "its own" | .inl none => .null | .inr () => .str "of the movie"),
    ("from", .str (near own.start)), ("seconds", orNull (fun t => .str (near t)) own.duration), ("rate", .str (near own.rate)),
    ("volume", .str (near own.volume)), ("controls", .bool own.showsControls), ("mode", .str own.mode), ("waits", .bool own.isWaitedFor),
    ("window", orNull (fun (scale, x, y) => numbers [scale, x, y]) own.window)]

/-- What an action or an annotation plays, if it does (12.6.4.9, 12.6.4.10, 12.6.4.14; tables 188 and 189). -/
def ofAction (file : File) (place : Place) (system : System) (monitors : List Monitor) (timeline : Timeline) (times : List Rat) (scale : Rat)
    (size : Rat × Rat) (area : Rectangle) : Action → Option Json
  | .sound sound .. => some (.obj [("sound", ofSound place sound)])
  | .movie (.inl identifier) _ entries =>
    let annotation := (place.follow (.reference identifier.1 identifier.2)).entries
    let part (key : String) : Dictionary := (((place.find? annotation key).map place.follow).map Object.entries).getD []
    -- What the action says comes before the annotation's own activation (12.6.4.10).
    some (.obj [("movie", ofMovie place (part "Movie") (entries ++ part "A") scale)])
  | .rendition (some rendition) _ _ _ =>
    some (.obj [("rendition", orStop id (ofRenditions place system monitors timeline file.baseUri? times size area [rendition]))])
  | _ => none

def media (request : Json) (file : File) : Json :=
  let own := (request.field? "system").getD (.obj [])
  let system := systemOf own
  let monitors := (((own.field? "monitors").bind Json.arr?).getD []).map monitorOf
  let hundredths (json : Option Json) : Option Rat := (json.bind Json.int?).map fun n => (n : Rat) / 100
  let rate := hundredths (request.field? "framesPerSecond")
  let timeline : Timeline := {
    duration := hundredths (request.field? "seconds"), frame? := fun n => rate.bind fun rate => if rate = 0 then none else some (n / rate)
    marker? := fun name => hundredths ((request.field? "markers").bind (Json.field? name ·)) }
  let times := (((request.field? "times").bind Json.arr?).getD []).filterMap fun one => hundredths (some one)
  let scale : Rat := natIn request "unitsPerSecond" 600
  let size : Rat × Rat := (natIn request "width" 320, natIn request "height" 240)
  let place := file.place
  let named := orFault (fun all => .arr (all.map fun (name, object) => .obj [("name", .str name),
    ("rendition", orStop id (ofRenditions place system monitors timeline file.baseUri? times size ⟨0, 0, 0, 0⟩ [object]))])) file.renditions
  let ofPage (page : Page) : List Json :=
    let place := page.place file
    (page.annotations file).filterMap fun annotation =>
      let own (action : Action) := ofAction file place system monitors timeline times scale size annotation.area action
      match annotation.activation? place limits with
      | .ok action => (action.bind own).map fun one => .obj [("type", .str annotation.type), ("area", ofRectangle annotation.area),
        ("does", one)]
      | .error stop => some (ofStop stop)
  .obj [("named", named), ("pages", orFault (fun pages => .arr (pages.map fun page => .arr (ofPage page))) file.pages),
    ("shows", orFault (fun shows => .arr (shows.map fun (name, resources, first) => .obj [("name", .str name),
    ("files", words (resources.map (·.1))),
      ("first", .str first)])) file.slideshows)]

end Pdf.Run.Playing
