import Pdf.DocumentTest
import Pdf.Interactive.Media
import Pdf.Interactive.Model
import Pdf.Interchange.Layout
import Pdf.Interchange.Tables
import Pdf.Interchange.WebCapture
import Pdf.Interchange.Production

/-!
# Clauses 13 and 14 (media, models, layout, web capture, printing)
-/

namespace Pdf.Clauses13To14Test

open DocumentTest PageTest Media Production WebCapture Structure

def txt (value : String) : Object := .string value.toUTF8

def dict := Object.dictionary

def dictSP? (rendition : Object) : Option Dictionary :=
  match rendition with
  | .dictionary e =>
    match e.lookup "SP" with
    | some (.dictionary d) => some d
    | _ => none
  | _ => none

def dictPlay? (rendition : Object) : Option Dictionary :=
  match rendition with
  | .dictionary e =>
    match e.lookup "P" with
    | some (.dictionary d) => some d
    | _ => none
  | _ => none

def basePlace : Place :=
  match file? [] [] [] with
  | some file => file.place
  | none => { version := ⟨2, 0⟩ }

/-- spec 070 FR24: renditions and what can be played, clips and parameters, sounds movies and slide shows, three-dimensional views and
rich media. -/
def renditions_and_models_are_read : Bool :=
  let place := basePlace
  let system : System :=
    { language := "en", bitsPerSecond := 1000, software := ("Acrobat", [10, 0]), monitor? := fun _ => some (8, 800, 600),
      version := ⟨1, 7⟩ }
  let sp := dict [("Type", name "MediaScreenParams"),
    ("MH", dict [("W", .integer 3), ("B", integers [1, 0, 0]), ("O", .integer 1), ("M", .integer 2)]),
    ("F", dict [("D", integers [200, 150]), ("RT", .integer 0), ("P", .integer 4), ("O", .integer 1)])]
  let play := dict [("Type", name "MediaPlayParams"),
    ("MH", dict [("V", .integer 50), ("C", .boolean true), ("F", .integer 2), ("RC", .integer 1)])]
  let rendition := dict [("Type", name "Rendition"), ("S", name "MR"), ("N", txt "main"),
    ("MH", dict [("C", dict [("L", .array [txt "en"])])]), ("P", play), ("SP", sp)]
  let renditions := do
    let file ← file? [("Names", dict [("Renditions", dict [("Names", .array [txt "main", rendition])])])] [] []
    (← file.renditions.toOption)
  let chosenOne := (Media.chosen place {} system (fun _ => true) [rendition]).toOption.join
  let criteria := match rendition with | .dictionary e => meetsCriteria place system e | _ => false
  let mcd := dict [("Type", name "MediaClip"), ("S", name "MCD"), ("D", dict [("Type", name "Filespec"), ("F", txt "clip.bin")]),
    ("P", dict [("Type", name "MediaPermissions"), ("TF", txt "TEMPEXTRACT")])]
  let mcs := dict [("Type", name "MediaClip"), ("S", name "MCS"), ("MH", dict [("B", dict [("S", name "T"),
    ("T", dict [("S", name "S"), ("V", .integer 2)])])]), ("D", mcd)]
  let clip := (Media.clip? place mcs).toOption.join
  let span := clip.map fun c =>
    let timeline : Timeline := { duration := some 10 }
    Clip.span c timeline
  let soundData := .stream [("Type", name "Sound"), ("R", .integer 8000), ("C", .integer 1), ("B", .integer 8), ("E", name "Raw")]
    ⟨#[0x00, 0xFF]⟩
  let soundFile := file? [] [] [soundData]
  let sound := soundFile.bind fun file =>
    (SoundData.read? file.place (.reference 10 0) {}).toOption.join
  let movie := MovieData.read place [("F", txt "mv.mov"), ("Aspect", integers [4, 3]), ("Rotate", .integer 90)]
    [("Start", .integer 90), ("Rate", .integer 2), ("Volume", .integer 50), ("Mode", name "Repeat"),
      ("FWScale", integers [3, 2]), ("FWPosition", integers [1, 4])] 90
  let slideshow :=
    let slide := dict [("Type", name "SlideShow"), ("Subtype", name "Embedded"),
      ("Resources", dict [("Names", .array [txt "first", .reference 11 0, txt "second", .reference 12 0])]),
      ("StartResource", txt "second")]
    do
      let file ← file? [("Names", dict [("AlternatePresentations", dict
        [("Names", .array [txt "show", slide])])])] [] [.stream [] .empty, .stream [] .empty]
      (← file.slideshows.toOption).head?
  let projection := Model.Projection.read place [("Subtype", name "P"), ("FOV", .integer 60), ("PS", .integer 100),
    ("CS", name "XNF"), ("N", .integer 1), ("F", .integer 100)]
  let projected := Model.Projection.project? projection (projection.planes 1 100) 1 200 150 (80, 60) ⟨0, 0, 5⟩
  let cross := Model.CrossSection.read place [("C", integers [0, 0, 0]), ("PO", .integer 1),
    ("PC", .array [name "DeviceRGB", .integer 1, .integer 1, .integer 0]), ("IV", .boolean true)]
  let node := (Model.Node.read place {} [("N", txt "part"), ("V", .boolean true),
    ("M", integers [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])]).toOption
  let viewObj := dict [("XN", txt "front"), ("MS", name "M"), ("C2W", integers [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]),
    ("P", dict [("Subtype", name "O"), ("OS", .integer 1)]), ("RM", dict [("Subtype", name "Solid")]),
    ("LS", dict [("Subtype", name "Headlamp")]), ("SA", .array [dict [("C", integers [0, 0, 0])]])]
  let stream3D := .stream [("Subtype", name "U3D"), ("VA", .array [.reference 10 0]),
    ("AN", dict [("Subtype", name "Linear"), ("PC", .integer 2)])] ⟨#[1, 2, 3]⟩
  let view := (file? [] [] [viewObj]).bind fun file =>
    (Model.View.read file.place {} (.reference 10 0)).toOption
  let model := (file? [] [] [viewObj, stream3D]).bind fun file =>
    (Model.Model.read? file.place {} (.reference 11 0)).toOption.join
  let sceneAnnot :=
    dict [("Type", name "Annot"), ("Subtype", name "3D"), ("Rect", integers [0, 0, 40, 40]), ("3DD", .reference 11 0),
      ("3DA", dict [("A", name "PV"), ("D", name "PI"), ("TB", .boolean true), ("Style", name "Windowed")]),
      ("3DB", integers [0, 0, 20, 20])]
  let scene := (file? [] [("Annots", .array [.reference 10 0])] [sceneAnnot, stream3D]).bind fun file =>
    match file.pages.toOption >>= List.head? with
    | none => none
    | some page => match List.head? (page.annotations file) with
      | none => none
      | some annot => Model.Scene.read? file.place annot
  let rich :=
    let asset := dict [("Type", name "Filespec"), ("F", txt "a.bin"), ("UF", txt "a.bin"),
      ("EF", dict [("F", .reference 11 0)])]
    let content := dict [("Assets", dict [("Names", .array [txt "a.bin", asset])]),
      ("Configurations", .array [dict [("Subtype", name "Video"), ("Instances", .array [.reference 12 0])]])]
    let settings := dict [("Type", name "RichMediaSettings"),
      ("Activation", dict [("Condition", name "PO"),
        ("Animation", dict [("Subtype", name "Linear"), ("Speed", .integer 2)]),
        ("Presentation", dict [("Style", name "Windowed"), ("Transparent", .boolean true), ("NavigationPane", .boolean true),
          ("PassContextClick", .boolean true)])]),
      ("Deactivation", dict [("Condition", name "PC")])]
    let richPart := dict [("Subtype", name "Video"), ("Asset", asset)]
    (file? [] [("Annots", .array [.reference 10 0])]
      [dict [("Type", name "Annot"), ("Subtype", name "RichMedia"), ("Rect", integers [0, 0, 50, 50]),
        ("RichMediaContent", content), ("RichMediaSettings", settings)],
      .stream [("Type", name "EmbeddedFile"), ("Subtype", name "application/octet-stream")] ⟨#[42]⟩, richPart]).bind fun file =>
    match file.pages.toOption >>= List.head? with
    | none => none
    | some page => match List.head? (page.annotations file) with
      | none => none
      | some annot => (Model.RichMedia.read file.place {} annot).toOption
  let identifier := dict [("Type", name "SoftwareIdentifier"), ("U", txt "vnd.adobe.swname:Reader"), ("L", .array [.integer 0]),
    ("H", .array [.integer 99])]
  let players := Players.read place [("Type", name "MediaPlayers"), ("MU", .array [dict [("PID", identifier)]])]
  let noPlayers : Players := { must := [], may := [], mustNot := [] }
  let screen := dictSP? rendition |>.bind fun d => Screen.read? place d
  let playback := dictPlay? rendition |>.bind fun d => Playback.read? place d
  let playbackAt := playback.bind fun p => Playback.at? p { start := 0, stop := some 5 } 2
  renditions == some [("main", rendition)] && chosenOne.isSome && criteria && clip.isSome
    && span == some { start := 2, stop := some 10 } && sound.bind (·.length) == some 2
    && sound.bind (fun s => (SoundData.sampleAt? s 0 0).isSome) == some true && movie.turned = 1 && movie.rate = 2
    && movie.mode == "Repeat" && slideshow.isSome && projected.isSome && cross.showsLine
    && node.map (fun n => n.name) == some "part" && view.map (fun v => v.name) == some "front"
    && model.map (fun m => m.format) == some "U3D" && scene.map (fun s => s.activation.starts) == some "PV"
    && rich.isSome && players.must.length + players.may.length > 0 && screen.isSome && playback.isSome
    && fitted 2 10 20 100 50 == (100, 50) && (Media.monitorFor? 2
      [{ share := 100, isPrimary := true, bits := 8, width := 800, height := 600 }]).isSome
    && Media.softwareName? "vnd.adobe.swname:Reader" == some "Reader"
    && Model.typeOf "video/mp4" == "Video" && Model.isAssetName "clip.bin"
    && Model.stateFor [(1, 0)] (fun | (1, 0) => some "on" | _ => none) == [((1, 0), "on")]
    && isPlayerAllowed place players noPlayers false false "Reader" [10, 0] ""
    && playbackAt.isSome

/-- spec 070 FR25: layout and tables, web capture, and what printing needs — page boxes, separations, output intents, traps, proxies,
associated files, and document parts. -/
def structures_and_texts_are_read : Bool :=
  let owned (owner : String) (entries : Dictionary) : Object := dict (("O", name owner) :: entries)
  let layoutTree := DocumentTest.structure? [] []
  let headerTree := DocumentTest.structure? [owned "Table" [("RowSpan", .integer 2)]] []
  let layout := layoutTree.bind fun tree =>
    match tree.all.find? (fun (element, _) => element.type == "TD") with
    | some (cell, above) => some (tree.layout [] above cell)
    | none => none
  let packedOk := packed 10 [⟨3, 1, 2⟩, ⟨3, 1, 0⟩, ⟨4, 0, 0⟩] 0 none [] = [[0, 5], [0]]
  let webFile? :=
    let zero := .string ⟨#[0]⟩
    let set := dict [("Type", name "ContentSet"), ("S", name "SPS"), ("ID", zero), ("O", .array [.reference 3 0]),
      ("SI", .array [dict [("AU", dict [("U", txt "https://EXAMPLE.com/a"),
        ("C", .array [.array [txt "/", txt "https://example.com/"]])])]]), ("CT", txt "text/html"), ("T", txt "Captured")]
    file? [("SpiderInfo", dict [("Type", name "SpiderInfo"), ("V", txt "1.0"),
        ("C", .array [dict [("URL", txt "https://example.com/"), ("L", .integer 2), ("F", .integer 0)]])]),
      ("Names", dict [("IDS", dict [("Names", .array [zero, set])])])] [] []
  let sets := webFile?.bind fun file => (file.contentSets "IDS" ⟨#[0]⟩).toOption |>.bind List.head?
  let commands := webFile?.map (·.captureCommands) |>.getD []
  let canonicalOk := WebCapture.canonical id "HTTP://WWW.Example.COM:80/x/../y.html#frag" == "http://www.example.com/y.html"
  let guideFile? := file? [] [("BoxColorInfo", dict [("MediaBox", dict [("C", integers [1, 0, 0]), ("W", .integer 2),
      ("S", name "D"), ("D", integers [3, 1])])])] []
  let guideline := guideFile?.bind fun file =>
    (file.pages.toOption >>= List.head?).bind fun page => page.guideline? file "MediaBox"
  let separation := (file? [] [("SeparationInfo", dict [("DeviceColorant", name "PANTONE"),
      ("Pages", .array [.reference 3 0])])] []).bind fun file =>
    (file.pages.toOption >>= List.head?).bind fun page => separation? (page.place file) page.entries
  let intent := (file? [("OutputIntents", .array [dict [("Type", name "OutputIntent"), ("S", name "GTS_PDFX"),
      ("OutputConditionIdentifier", txt "SWOP"), ("RegistryName", txt "http://www.color.org")]])] [] []).bind fun file =>
    (file.pages.toOption >>= List.head?).bind fun page => (outputIntents file page.entries).head?
  let trapAnnot : Annotation := ⟨some (10, 0), "TrapNet",
    [("Subtype", name "TrapNet"), ("LastModified", txt "D:20200101120000Z")], ⟨0, 0, 10, 10⟩⟩
  let trap := TrapNetwork.read? basePlace trapAnnot [("PCM", name "DeviceCMYK"),
    ("SeparationColorNames", .array [name "Cyan", name "Magenta"])]
  let proxy := proxy? basePlace [("OPI", dict [("1.3", dict [("Size", integers [100, 80]),
      ("Position", integers [0, 0, 0, 80, 100, 80, 100, 0]), ("F", txt "hi.tif")])])]
  let associated := (file? [("AF", .array [dict [("Type", name "Filespec"), ("F", txt "data.xml"), ("UF", txt "data.xml"),
      ("AFRelationship", name "Data")]])] [] []).map fun file => file.place.associatedFiles file.catalog
  let parts := (file? [("DPartRoot", dict [("NodeNameList", .array [name "chapter"]), ("DPartRootNode", .reference 10 0)])] [] [
      dict [("Type", name "Part"), ("Start", .reference 3 0), ("End", .reference 3 0)]]).bind fun file =>
    (file.parts?.toOption).bind (·.map Prod.fst)
  let ruby := rubyPlaces "Distribute" false true 12 [2, 2] == [4, 10]
  let headerCounts : Option (Nat × Nat) := headerTree.bind fun tree =>
    match tree.elements.head? with
    | none => none
    | some table =>
      let cells := tree.cells [] table
      match cells.find? (fun c => c.element.type == "TD") with
      | none => none
      | some cell =>
        let (row, col) := tree.headers cells cell
        some (row.length, col.length)
  packedOk && (layout.map Layout.placement) == some "Block" && headerCounts == some (1, 1)
    && sets.isSome && commands.length = 1 && canonicalOk
    && (guideline.map fun g => g.isDashed) == some true && (separation.map fun s => s.colorant) == some "PANTONE"
    && (intent.map fun o => o.type) == some "GTS_PDFX" && trap.isSome && (proxy.bind Proxy.matrix?).isSome
    && associated.map List.length == some 1 && (associated.bind List.head?).map Prod.snd == some "Data"
    && parts.map DocumentPart.pagesInOrder == some [0] && ruby

#guard renditions_and_models_are_read
#guard structures_and_texts_are_read

/-! ## Languages (14.9.2) -/

/-- spec 070 FR25: what has the form of a tag is a language, with the examples that the RFC has at its end, and some that have an older form; large and small
letters are the same (14.9.2.2). All else is none. That a region or an extension is there twice only its text forbids, and two regions have no form either. -/
def tags_have_a_form : Bool :=
  let right := ["de", "fr", "ja", "i-enochian", "zh-Hant", "zh-Hans", "sr-Cyrl", "sr-Latn", "zh-cmn-Hans-CN", "cmn-Hans-CN", "zh-yue-HK", "yue-HK",
    "zh-Hans-CN", "sr-Latn-RS", "sl-rozaj", "sl-rozaj-biske", "sl-nedis", "de-CH-1901", "sl-IT-nedis", "hy-Latn-IT-arevela", "de-DE", "en-US", "es-419",
    "de-CH-x-phonebk", "az-Arab-x-AZE-derbend", "x-whatever", "qaa-Qaaa-QM-x-southern", "de-Qaaa", "sr-Latn-QM", "sr-Qaaa-RS", "en-US-u-islamcal",
    "zh-CN-a-myext-x-private", "en-a-myext-b-another", "EN-gb", "zh-min-nan", "art-lojban", "en-GB-oed", "zxx"]
  let wrong := ["", "no language at all!", "de-419-DE", "a-DE", "e", "en-", "-en", "en--US", "en_US", "en-x", "en-a", "en-a-x-b", "en-US-abc", "deutschland",
    "en-123456789", "\u00e9n", "x", "sl-1abcd-DE"]
  right.all isLanguageTag && wrong.all (!isLanguageTag ·)

#guard tags_have_a_form

/-- spec 070 FR16, FR25: a document that says no language, or something that is none, is in one that nobody knows (table 29), and so is a part that says such
a thing itself: it does not go on in the language around it. -/
def unknown_languages_are_none : Bool :=
  let opened (language : String) := (file? [("Lang", txt language)] [] []).map (·.opened.language)
  let of (entries : Dictionary) (around : String) := Structure.languageOf basePlace entries around
  opened "en-US" == some "en-US" && opened "no language at all!" == some "" && opened "" == some ""
    && of [("Lang", txt "de")] "en" == "de" && of [] "en" == "en" && of [("Lang", txt "")] "en" == "" && of [("Lang", txt "g\u00e4rman")] "en" == ""

#guard unknown_languages_are_none

end Pdf.Clauses13To14Test