import Pdf.EventsTest
import Pdf.EntriesTest

/-!
# What the second reading of clause 12 found (ISO 32000-2)

What both browsers' viewers do beside the text is in `docs/spec-issues/` and in the cases of `tests/profiles/iso32000-2/`, and what only one of them does in
`docs/disagreements.md`.
-/

namespace Pdf.Clause12Test

open Raster (Point)
open DocumentTest PageTest SessionTest EventsTest

/-- spec 070 FR16: the font of a field that the resources of its form don't have is Helvetica by the name that `DA` has (12.7.4.3), and the one that they have is theirs. -/
def fonts_that_are_missing_stand_there : Bool :=
  let place : Place := { version := ⟨2, 0⟩ }
  let own : Object := .dictionary [("Type", name "Font"), ("BaseFont", name "Own")]
  let baseOf (resources : Dictionary) (key : String) : Option Object :=
    (((withFont place resources key).lookup "Font").map Object.entries).bind fun fonts => (fonts.lookup key).bind fun one => one.entries.lookup "BaseFont"
  let fonts (more : Dictionary) : Dictionary := [("ProcSet", .array []), ("Font", .dictionary more)]
  baseOf (fonts [("F", own)]) "F" == some (name "Own") && baseOf (fonts [("F", own)]) "G" == some (name "Helvetica") && baseOf [] "G" == some (name "Helvetica")
    && baseOf (fonts [("G", .null)]) "G" == some (name "Helvetica") && ((withFont place (fonts [("F", own)]) "G").map (·.1)) == ["Font", "ProcSet"]
    -- The others stay, and `DA` without `Tf` asks for Helvetica in a size that fits.
    && (((withFont place (fonts [("F", own)]) "G").lookup "Font").map fun all => all.entries.map (·.1)) == some ["G", "F"]
    && ((TextAppearance.read "0 g".toUTF8 0).toOption.map fun own => (own.font, own.size)) == some ("Helvetica", 0)
    && ((TextAppearance.read .empty 0).toOption.map (·.font)) == some "Helvetica"
    && ((TextAppearance.read "/F 9 Tf 0 g".toUTF8 0).toOption.map fun own => (own.font, own.size)) == some ("F", 9)

#guard fonts_that_are_missing_stand_there

/-- A document with a button that submits its form, which has the text field `t` and the field `u` of a type with more entries. -/
def sending? (type : String) (more : Dictionary) (action : Dictionary := []) (ofText : Dictionary := []) : Option File :=
  file? [("AcroForm", .dictionary [("Fields", .array [.reference 10 0, .reference 11 0, .reference 12 0])])] [("Annots", .array [.reference 10 0])]
    [annotation "Widget" [0, 0, 10, 10] [("FT", name "Btn"), ("Ff", .integer 65536), ("T", DocumentTest.text "b"),
        ("A", .dictionary ([("S", name "SubmitForm"), ("F", DocumentTest.text "u")] ++ action))],
      .dictionary ([("T", DocumentTest.text "t"), ("FT", name "Tx")] ++ ofText), .dictionary ([("T", DocumentTest.text "u"), ("FT", name type)] ++ more)]

/-- What happens with each profile when somebody presses the button. -/
def pressed (type : String) (more : Dictionary) (action : Dictionary := []) (ofText : Dictionary := []) : Option (List (List String)) := do
  let file ← sending? type more action ofText
  profiles.mapM fun profile => (({ file } : Session).clicked (viewerOf profile) ⟨5, 5⟩).toOption.map fun (_, effects) => effects.map short

/-- spec 070 FR16, FR17: nothing is sent while a field that the action means is required and has no value (table 227). A button always has one, and in Chromium's viewer a list needs none,
but a radio button does. Firefox's viewer sends no form at all. -/
def required_fields_come_first : Bool :=
  let required (more : Dictionary := []) : Dictionary := [("Ff", .integer 2)] ++ more
  let sent := some [["submit"], ["submit"], []]
  let missing := some [["missing u"], ["missing u"], []]
  let list (names : List String) (flags : Int := 0) : Dictionary := [("Fields", .array (names.map DocumentTest.text)), ("Flags", .integer flags)]
  pressed "Tx" [] == sent && pressed "Tx" (required) == missing && pressed "Tx" (required [("V", DocumentTest.text "a")]) == sent
    && pressed "Tx" (required [("V", DocumentTest.text "")]) == some [["submit"], ["missing u"], []]
    && pressed "Ch" required == some [["missing u"], ["submit"], []] && pressed "Ch" [("Ff", .integer (2 + 2 ^ 17))] == missing
    && pressed "Btn" required == sent && pressed "Btn" [("Ff", .integer (2 + 2 ^ 15))] == some [["submit"], ["missing u"], []]
    && pressed "Tx" [("Ff", .integer 6)] == sent && pressed "Tx" required (list ["t"]) == sent && pressed "Tx" required (list ["t"] 1) == missing
    && pressed "Tx" required (list ["u"] 1) == sent && pressed "Tx" required [] [("Ff", .integer 2)] == some [["missing t u"], ["missing t u"], []]

#guard required_fields_come_first

/-- spec 070 FR16, FR17: what Chromium's viewer sends (12.7.6.2): always FDF by `POST`, with the names of fields without a value, whatever the flags say but the first one, and a name means the
first field below it. -/
def chromium_sends_data_in_one_way : Bool :=
  let sent (action : Dictionary) (profile : Profile) : Option (SubmitFormat × List String) := do
    let file ← sending? "Tx" [("V", DocumentTest.text "a")] action
    let (_, effects) ← (({ file } : Session).clicked (viewerOf profile) ⟨5, 5⟩).toOption
    effects.findSome? fun | .submit own => some (own.format, own.values.map (·.1)) | _ => none
  let flags (n : Int) : Dictionary := [("Flags", .integer n)]
  [0, 4, 12, 32, 256].map (fun n => sent (flags n) .chromium) == List.replicate 5 (some (.fdf, ["t", "u"]))
    && [0, 4, 12, 32, 256].map (fun n => (sent (flags n) .standard).map (·.1)) == [some .fdf, some (.html false), some (.html true), some .xfdf, some (.pdf false)]
    && sent (flags 0) .standard == some (.fdf, ["u"]) && sent [("Fields", .array [.reference 11 0])] .chromium == some (.fdf, ["t", "u"])
    && sent [("Fields", .array [DocumentTest.text "u"])] .chromium == some (.fdf, ["u"])

#guard chromium_sends_data_in_one_way

/-- spec 070 FR16: how a value is to look is said by the script `F` (table 199), whose text whoever runs it gives back: the widget shows it then, and the value stays. -/
def formats_come_back : Bool :=
  let shown := do
    let file ← EventsTest.form? "Tx" []
    let viewer := viewerOf .standard
    let (draft, session, _) ← (({ file } : Session).types viewer (10, 0) "a").toOption
    let (session, _) ← (session.focuses viewer draft (some (10, 0)) none).toOption
    let after ← (session.shows viewer (10, 0) "b").toOption
    let used ← ((({ session } : Session.Used).after viewer (.look (10, 0) "b")).toOption).map (·.1.session)
    let points : List (Rat × Rat) := [(13, 18), (20, 18)]
    return (valueOf after .standard, ← colorsAt session points, ← colorsAt after points, ← colorsAt used points)
  -- `a` is 10 wide and `b` 5.
  shown == some (some "a", [blue, blue], [blue, white], [blue, white])

#guard formats_come_back

/-- spec 070 FR16: the window of an annotation has when it was changed last (table 186, `M`) and its text with a style of its own (table 172, `RC`), from the annotation that it belongs to. -/
def windows_have_dates_and_styles : Bool :=
  let window := do
    let file ← file? [] [("Annots", .array [.reference 10 0, .reference 11 0])] [annotation "Text" [0, 0, 10, 10] [("Contents", DocumentTest.text "a"), ("M", DocumentTest.text "D:2027"),
        ("RC", DocumentTest.text "<p>a</p>"), ("Popup", .reference 11 0)],
      annotation "Popup" [20, 20, 40, 40] [("Parent", .reference 10 0), ("M", DocumentTest.text "D:1999")]]
    let all := (← file.pages.toOption.bind (·.head?)).annotations file
    (← all.head?).window? file.place all
  window.map (fun own => (own.changed, own.rich, own.text)) == some (some "D:2027", some "<p>a</p>", "a")

#guard windows_have_dates_and_styles

/-- spec 070 FR16, FR17: an annotation is printed with the flag `Print` only, also where it has no appearance, and the flag `Invisible` hides one of an unknown type that has one (table 167),
but not in Chromium's viewer. -/
def flags_say_who_is_shown : Bool :=
  let place : Place := { version := ⟨2, 0⟩ }
  let shown (type : String) (flags : Int) (isPrinting hasAppearance : Bool) : List Bool := profiles.map fun profile =>
    ({ identifier := none, type, area := ⟨0, 0, 1, 1⟩, entries := [("F", .integer flags)] } : Annotation).isShown place isPrinting hasAppearance true profile
  [true, false].all (fun has => shown "Square" 0 true has == [false, false, false] && shown "Square" 4 true has == [true, true, true])
    && shown "Foo" 1 false true == [false, true, false] && shown "Foo" 1 false false == [true, true, true] && shown "Square" 1 false true == [true, true, true]

#guard flags_say_who_is_shown

end Pdf.Clause12Test
