import Protocol.Batch
import Run.ArcsTest
import Run.TransformsTest
import Run.AnimatedValuesTest
import Run.CanvasTextTest
import Run.IntervalsTest
import Run.ViewsTest
import Run.Operations
import Run.StrokesTest
import Run.TextPlacesTest
import Run.VerticesTest

/-!
# `lean-web-operations`

`lean-web-operations [--texts svg2,css-color] [--jobs 16] [--list] [--case <words>] [--trace] <scripts>…` runs the cases of some scripts and says of every operation of the texts whether a case enters it.

A script begins with functions that its cases share and calls `test(name, body)` for each case: `body` is a function without parameters, whose value is shown as text. A browser runs the same script
(`tests/operations/README.md`), but for the cases of `internal(name, body)`, which ask our steps by their names.

Without arguments it answers the suite `operations`, a line of JSON for a line of JSON (spec 004 FR18). A request is `{"script", "case"}`, a file and the name of one of its cases, and the answer has what the case
`shows`, as the page of a browser posts it. Each case begins with the realm as the script left it. A request `{"held"}` names something of the tests beside this program, which has to be so, and the answer is
whether it `holds`.
-/

open Ecma Ecma.Notation Run.Operations

/-- The texts by the names that `spec-data/` has for them, with their programs. -/
def texts : List (String × Program) := [
  ("infra", Web.Gen.Infra.R202607.program), ("webidl", Web.Gen.Webidl.R202609.program), ("html", Web.Gen.Html.R202607.program), ("url", Web.Gen.Url.R202608.program),
  ("encoding", Web.Gen.Encoding.R202612.program), ("geometry", Web.Gen.Geometry.R20251204.program), ("compositing", Web.Gen.Compositing.R20240321.program),
  ("css-color", Web.Gen.CssColor.R20261217.program), ("css-masking", Web.Gen.CssMasking.R20210805.program), ("filter-effects", Web.Gen.FilterEffects.R20181218.program),
  ("filter-effects-2", Web.Gen.FilterEffects2.R20261124.program), ("smil-animation", Web.Gen.SmilAnimation.R20010904.program), ("svg-animations", Web.Gen.SvgAnimations.R20261214.program),
  ("svg-paths", Web.Gen.SvgPaths.R20150709.program), ("svg11", Web.Gen.Svg11.R20110816.program), ("svg2", Web.Gen.Svg2.R20261006.program)]

/-- What every script begins with here. -/
def prelude : String := "
var toRun = [];
function test(name, body) { toRun.push([name, body]); }
function internal(name, body) { toRun.push([name, body]); }
function later(steps, read) {
  const said = [];
  for (const step of steps) { step(); wait(); said.push(read()); }
  return said.join(' | ');
}
function viewed(markup, fragment, width, height) {
  const root = svg('<svg xmlns=\"http://www.w3.org/2000/svg\"><image/></svg>'), image = root.find('image');
  for (const one of [root, image]) { one.setAttribute('width', width); one.setAttribute('height', height); }
  image.setAttribute('href', `data:image/svg+xml,${markup.replaceAll('%', '%25').replaceAll('#', '%23')}${fragment}`);
  return picture(root, width, height);
}
function combined(how, first, second, progress = 0.5) {
  return JSON.parse(combinedElements(how, first, second, progress)).map((n) => String(+n.toFixed(3) + 0)).join(' ');
}
function individually(how, name, first, second, progress = 0.5) {
  return individualTransform(how, name, first, second, progress).replaceAll(/-?\\d+\\.\\d+/g, (n) => String(+(+n).toFixed(3) + 0));
}
function documentWith(css, markup) {
  const parser = new DOMParser(), d = parser.parseFromString('<!doctype html><body><div>' + markup + '</div>', 'text/html');
  if (css !== null) { const sheet = d.createElement('style'); sheet.textContent = css; d.head.append(sheet); }
  return d;
}
function cascaded(css, markup, name) { return [...documentWith(css, markup).querySelectorAll('[t]')].map((e) => cascadedValue(e, name) || '0px').join(' '); }
function computed(css, markup, names) { return [...documentWith(css, markup).querySelectorAll('[t]')].map((e) => names.map((name) => computedValue(e, name))); }
function changing(css, markup, name, steps) {
  const d = documentWith(css, markup);
  const own = Object.fromEntries([...d.querySelectorAll('[id]')].map((e) => [e.id, e])), read = () => computedValue(own.t, name), said = [read()];
  for (const step of steps) { step(own); said.push(read()); }
  return said.join(' ');
}
"

structure Case where
  file : String
  number : Nat
  name : String

structure Found where
  case : Case
  /-- What it shows, or why it stopped and in which algorithms it was. -/
  answer : Except (String × List Name) String
  held : List String
  entered : Entered

def join (all more : Entered) : Entered := more.fold (fun all id n => all.alter id fun k => some (k.getD 0 + n)) all

def valueText (o : Outcome) : Except (String × List Name) String := match o.value with
  | .ok (.completion t v _) => if Nat.beq t n%"normal" then .ok (stringOf v) else .ok s!"throws {(Host.Test.describe o.live.store v).1}: {(Host.Test.describe o.live.store v).2}"
  | .ok (.list _) => .error ("a syntax error in the script", [])
  | .ok v => .ok (stringOf v)
  | .error (why, at_) => .error (Run.Interfaces.shown why, at_)

/-- The most steps of a case in the suite: a blur of a picture takes some millions. -/
def most : Nat := 60000000

/-- What a page posts for a case. -/
def posted (o : Outcome) : Protocol.Json :=
  let shows (text : String) : Protocol.Json := .obj [("shows", .str (text.replace "\n" "⏎"))]
  match o.value with
  | .ok (.completion t v _) => shows (if Nat.beq t n%"normal" then stringOf v else s!"throws {(Host.Test.describe o.live.store v).1}")
  | .ok v => shows (stringOf v)
  | .error (.unsupported what, _) => Protocol.unsupported (Name.toString what)
  | .error (.limit which, _) => Protocol.limit (Name.toString which)
  | .error (why, at_) => .obj [("stopped", .str s!"{Run.Interfaces.shown why}, in {" < ".intercalate ((at_.take 4).map Name.toString)}")]

/-- What has to be so of the steps for drawings, by its name: no browser is asked, and Lean isn't either while it builds. -/
def held : List (String × (Unit → Bool)) := Run.DrawingTest.all ++ Run.StrokesTest.all ++ Run.ArcsTest.all ++ Run.TransformsTest.all ++ Run.VerticesTest.all ++ Run.IntervalsTest.all ++ Run.CanvasTextTest.all ++ Run.AnimatedValuesTest.all ++ Run.TextPlacesTest.all ++
  Run.ViewsTest.all

/-- A request `{"held"}` names one of these, and the answer is whether it `holds`. -/
def held? (j : Protocol.Json) : Except String (Option Protocol.Json) := do
  if (j.field? "held").isNone then return none
  j.only ["held"]
  let name ← j.get "held" Protocol.Json.str?
  let some holds := held.lookup name | throw s!"nothing is held under the name `{name}`"
  return some (.obj [("holds", .bool (holds ()))])

/-- The names in `prelude` of what asks the cascade. -/
def asksTheCascade : List String := ["cascaded", "computed", "changing", "svg"]

/-- The realm for a script. One that calls one of these begins behind HTML's style sheets, which changes nothing but the time. -/
def begunFor (R : Ready) (begun : Live) (source : String) : Except String Live :=
  if asksTheCascade.any fun name => (source.splitOn (name.push '(')).length > 1 then begun.withStyleSheets R else .ok begun

/-- The scripts that were asked for, with their cases' names and the realm behind each, or why it didn't come to that. -/
abbrev Kept := List (String × Except String (List String × Live))

def answer (R : Ready) (request : Protocol.Json) (begun : Live) (kept : Kept) : Except String (IO (Protocol.Json × Kept)) := do
  request.only ["script", "case"]
  let script ← request.get "script" Protocol.Json.str?
  let name ← request.get "case" Protocol.Json.str?
  return do
    let (after, kept) ← match kept.lookup script with
      | some after => pure (after, kept)
      | none =>
        let source ← IO.FS.readFile script
        let begun ← IO.ofExcept (begunFor R begun source)
        let o := begun.run R (prelude ++ source) {}
        let names := o.live.run R "toRun.map(one => one[0]).join('\\n')" {}
        let after := match o.value, valueText names with
          | .ok (.completion t v _), .ok names => if Nat.beq t n%"normal" then .ok (names.splitOn "\n", o.live) else .error s!"the script throws {(Host.Test.describe o.live.store v).1}"
          | _, _ => .error "the script does not come to its end"
        pure (after, (script, after) :: kept)
    match after with
    | .error why => return (.obj [("stopped", .str why)], kept)
    | .ok (names, live) => match names.idxOf? name with
      | none => return (.obj [("stopped", .str "the script has no such case")], kept)
      | some i => return (posted (live.run R s!"String(toRun[{i}][1]())" {} most), kept)

def main (args : List String) : IO UInt32 := do
  let mut files : List String := []
  let mut chosen : List String := []
  let mut jobs := 16
  let mut listing := false
  let mut budget := 60000000
  let mut only : Option String := none
  let mut rest := args
  repeat
    match rest with
    | "--texts" :: names :: more => chosen := names.splitOn ","; rest := more
    | "--jobs" :: n :: more => jobs := n.toNat!; rest := more
    | "--list" :: more => listing := true; rest := more
    | "--budget" :: n :: more => budget := n.toNat!; rest := more
    | "--case" :: words :: more => only := some words; rest := more
    | file :: more => files := files ++ [file]; rest := more
    | [] => break
  let R ← match ready with
    | .ok R => pure R
    | .error why => IO.eprintln why; return 2
  -- A runner of the suite that is asked for what is held alone needs no realm.
  if args.isEmpty then
    return ← Protocol.serveFrom (none : Option (Live × Kept)) fun before request => do
      if let some said := ← held? request then return pure (said, before)
      let (begun, kept) ← match before with
        | some before => pure before
        | none => (Live.new R).map fun (begun, _) => (begun, [])
      let answered ← answer R request begun kept
      return do
        let (said, kept) ← answered
        return (said, some (begun, kept))
  let (begun, enteredAtFirst) ← match Live.new R with
    | .ok r => pure r
    | .error why => IO.eprintln why; return 2
  -- the scripts, each in the realm as it was
  let mut all : List (Case × Live) := []
  for file in files do
    let source ← IO.FS.readFile file
    let begun ← IO.ofExcept (begunFor R begun source)
    let o := begun.run R (prelude ++ source) {}
    match valueText o with
    | .error (why, at_) => IO.eprintln s!"{file}: {why}, in {" < ".intercalate ((at_.take 12).map Name.toString)}"; return 2
    | .ok _ => pure ()
    if let .ok (.completion t _ _) := o.value then
      if !Nat.beq t n%"normal" then
        IO.eprintln s!"{file}: {match valueText o with | .ok s => s | .error _ => ""}"
        return 2
    let names := o.live.run R "toRun.map(one => one[0]).join('\\n')" {}
    match valueText names with
    | .ok names => all := all ++ (names.splitOn "\n").zipIdx.map fun (name, number) => ({ file, number, name }, o.live)
    | .error (why, _) => IO.eprintln s!"{file}: {why}"; return 2
  let wanted := all.filter fun (one, _) => match only with | some words => (one.name.splitOn words).length > 1 | none => true
  let ask (one : Case × Live) : Found :=
    let o := one.2.run R s!"shown(toRun[{one.1.number}][1]())" {} budget
    { case := one.1, answer := valueText o, held := o.held, entered := o.entered }
  -- in turns, so that each task has some of the slow ones
  let groups := (List.range jobs).map fun j => (wanted.zipIdx.filter fun (_, i) => i % jobs == j).map (·.1)
  let tasks := groups.map fun group => Task.spawn (prio := .dedicated) fun _ => group.map ask
  let found := (tasks.flatMap (·.get)).toArray.qsort fun a b => a.case.file < b.case.file || (a.case.file == b.case.file && a.case.number < b.case.number)
  let mut entered : Entered := enteredAtFirst
  let mut stopped : List (Name × String × String) := []
  for one in found do
    entered := join entered one.entered
    match one.answer with
    | .ok text =>
      if listing || only.isSome then IO.println s!"{one.case.name}\t{text}"
      if only.isSome then
        let most := (one.entered.toArray.qsort fun a b => a.2 > b.2).toList.take 24
        IO.println s!"  entered most: {", ".intercalate (most.map fun (id, n) => s!"{id.toString} {n}")}"
    | .error (why, at_) =>
      IO.println s!"STOPPED {one.case.name}: {why}, in {" < ".intercalate ((at_.take 10).map Name.toString)}"
      if only.isSome then for one in one.held do IO.println s!"  {one.take 900}"
      stopped := (at_.head?.getD 0, one.case.name, why) :: stopped
  let mut (ran, stops, never) := (0, 0, 0)
  for (name, program) in texts do
    if !chosen.contains name then continue
    let mut (r, s, n) := (0, 0, 0)
    for (id, a) in program.algs.toList do
      if let .hostDefined := a.body then continue
      match entered[id]? with
      | some _ => if stopped.any (·.1 == id) then s := s + 1 else r := r + 1
      | none => n := n + 1; IO.println s!"NEVER {name}: {id.toString}"
    IO.println s!"{name}: {r + s + n} operations, {r} ran, {s} stopped, {n} never entered"
    ran := ran + r; stops := stops + s; never := never + n
  IO.println s!"all: {ran + stops + never} operations, {ran} ran, {stops} stopped, {never} never entered; {found.size} cases, {stopped.length} stopped"
  return if stopped.isEmpty then 0 else 1
