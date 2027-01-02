import Protocol.Batch
import Run.Page

/-!
# `lean-web-page`

`lean-web-page <file>.html` opens a page from a file, runs its scripts and everything that comes of them, and prints the tree that the page has when nothing waits any more. What the page asks for are files beside it, and below
the file's folder.

- What its scripts print with `print(…)` goes to the output in front of the tree.
- What nobody caught goes to the error output, a line each, and so does the reason when a page stops. Then the exit code is 1.
- `--eval <expression>` prints what an expression gives in the page at the end, in place of the tree. There can be several.
- `--throws` prints a line for each error that a step of a text throws, with the algorithms that were running.

Without arguments it answers the suite `pages`, a line of JSON for a line of JSON (spec 004 FR18). A request is `{"files"}`, a list of `[path, type, text]` whose first one is the page. The answer has what its scripts
`printed`, the classes of the `errors` that nobody caught, and its `tree`.

A suite whose files are on the disk asks with `{"page", "served", "expression", "steps"}`: the text of a page, a list of `[path, file]` for what is beside it, an expression, and how many steps a task may take. What the
expression `gives` in the page at the end is the answer.
-/

open Ecma Run Run.Interfaces
open Protocol (Json)

/-- The type of a file by the end of its name, as a server says it (RFC 9110, §8.3). -/
def typeOf (path : System.FilePath) : String := match path.extension with
  | some "html" | some "htm" => "text/html; charset=utf-8"
  | some "js" | some "mjs" | some "cjs" => "text/javascript; charset=utf-8"
  | some "css" => "text/css; charset=utf-8"
  | some "json" => "application/json"
  | some "svg" => "image/svg+xml"
  | some "wasm" => "application/wasm"
  | some "txt" => "text/plain; charset=utf-8"
  | _ => "application/octet-stream"

/-- Where the files of a page are on the web: its folder is the root of a server on this machine. -/
def root : String := "http://localhost/"

/-- Every file below a folder, with the address that it has. -/
partial def filesBelow (folder : System.FilePath) (address : String) : IO (List (String × System.FilePath)) := do
  let mut all := []
  for one in ← folder.readDir do
    if one.fileName.startsWith "." then continue
    if ← one.path.isDir then all := all ++ (← filesBelow one.path s!"{address}{one.fileName}/") else all := all ++ [(address ++ one.fileName, one.path)]
  return all

def routeOf (address type : String) (body : ByteArray) : Web.Route :=
  { method := .ofString "GET", url := .ofString address, responses := [.response { status := 200, statusText := "OK".toUTF8, headers := [("Content-Type".toUTF8, type.toUTF8)], body }] }

/-- The classes of the errors that nobody caught, and what is no error as text. -/
def classesOf (live : Live) : List String := live.state.page.ledger.errors.reverse.map fun one => if one.name.isEmpty then one.message else one.name

/-- Why a run ended before its page was idle. -/
def saidOf (over : Over) : Json := match over.stop with
  | some (.unsupported what) => Protocol.unsupported (Name.toString what)
  | some (.limit which) => Protocol.limit (Name.toString which)
  | _ => .obj [("stopped", .str over.why)]

/-- The answer to a request whose files are on the disk. -/
def answerServed (R : Ready) (begun : Thunk (Except Over Live)) (request : Json) : IO Json := do
  let asked : Except String (String × List (String × String) × String × Nat) := do
    request.only ["page", "served", "expression", "steps"]
    let served ← (← request.get "served" Json.arr?).mapM fun one => match one with
      | .arr [.str path, .str file] => .ok (path, file)
      | _ => .error "what is served is `[path, file]`"
    return (← request.get "page" Json.str?, served, ← request.get "expression" Json.str?, ← request.get "steps" Json.nat?)
  let (html, served, expression, steps) ← IO.ofExcept asked
  let routes ← served.mapM fun (path, file) => return routeOf (root ++ path) (typeOf file) (← IO.FS.readBinFile file)
  return match Page.openAt R (root ++ "index.html") html routes (budget := steps) (first := begun.get) with
  | .error over => saidOf over
  | .ok { over := some over, .. } => saidOf over
  | .ok { live, .. } => match live.run R expression with
    | .error over => saidOf over
    | .ok (t, v, _) => if Nat.beq t n%"normal" then .obj [("gives", .str (textOf v))] else .obj [("stopped", .str s!"throws {(Host.Test.describe live.store v).1}")]

def answer (R : Ready) (begun : Thunk (Except Over Live)) (each : Thunk (Except String Ready)) (request : Json) : Except String Json := do
  request.only ["files", "keeps"]
  let keeps := (request.field? "keeps").bind Json.bool? != some false
  let R ← if keeps then pure R else each.get
  let files ← (← request.get "files" Json.arr?).mapM fun file => match file with
    | .arr [.str path, .str type, .str body] => .ok (path, type, body)
    | _ => .error "a file is `[path, type, text]`"
  let (name, _, html) :: _ := files | .error "no page"
  let routes := files.map fun (path, type, body) => routeOf (root ++ path) type body.toUTF8
  match Page.openAt R (root ++ name) html routes (first := if keeps then begun.get else Live.new R "Window") with
  | .error why => return saidOf why
  | .ok { over := some why, .. } => return saidOf why
  | .ok { live, .. } => match Page.treeOf R live with
    | .error why => return saidOf why
    | .ok tree => return .obj [("printed", .arr (live.state.printed.reverse.map .str)), ("errors", .arr ((classesOf live).map .str)), ("tree", .str tree)]

def main (args : List String) : IO UInt32 := do
  let mut pages : List String := []
  let mut asked : List String := []
  let mut watched := false
  let mut rest := args
  repeat
    match rest with
    | "--eval" :: expression :: more => asked := asked ++ [expression]; rest := more
    | "--throws" :: more => watched := true; rest := more
    | file :: more => pages := pages ++ [file]; rest := more
    | [] => break
  if args.isEmpty then
    match Page.ready (keeps := true) with
    | .ok R =>
      let begun := Thunk.mk fun _ => Page.begun R
      let each := Thunk.mk fun _ => Page.ready (keeps := false)
      return ← Protocol.serve fun request => if (request.field? "served").isSome then .ok (answerServed R begun request) else pure <$> answer R begun each request
    | .error why => IO.eprintln why; return 2
  let [page] := pages | IO.eprintln "lean-web-page [--throws] [--eval <expression>] <file>.html"; return 2
  let path : System.FilePath := page
  let some name := path.fileName | IO.eprintln s!"{page} is no file"; return 2
  let folder := path.parent.getD "."
  let folder : System.FilePath := if folder.toString.isEmpty then "." else folder
  let R ← match Page.ready (keeps := true) with
    | .ok R => pure R
    | .error why => IO.eprintln why; return 2
  let routes ← (← filesBelow folder root).mapM fun (address, file) => return routeOf address (typeOf file) (← IO.FS.readBinFile file)
  match Page.openAt R (root ++ name) (← IO.FS.readFile path) routes (watched := watched) with
  | .error over => IO.eprintln s!"the page does not open: {over.why}"; return 1
  | .ok opened =>
    let live := opened.live
    (match opened.over with | some over => over.printed | none => live.state.printed.reverse).forM IO.println
    let errors := Page.errorsOf live
    errors.forM IO.eprintln
    if let some over := opened.over then IO.eprintln s!"the page ends here: {over.why}"
    if asked.isEmpty then
      match Page.treeOf R live with
      | .ok tree => IO.println tree
      | .error over => IO.eprintln s!"no tree: {over.why}"; return 1
    for expression in asked do
      match live.run R s!"String({expression})" with
      | .ok (t, v, _) => IO.println (if Nat.beq t n%"normal" then textOf v else s!"throws {(Host.Test.describe live.store v).1}")
      | .error over => IO.eprintln s!"{expression}: {over.why}"; return 1
    return if errors.isEmpty && opened.over.isNone then 0 else 1
