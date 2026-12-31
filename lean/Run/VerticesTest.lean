import Run.ArcsTest

/-!
# Where a path has vertices, and what is left out of a stroke, run

The commands of path data that come behind a closepath: which points count as vertices, where a marker stands, and which subpaths a stroke draws. `tests/operations/markers.js` and `strokes.js` show the same
in pictures, beside Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2.
-/

namespace Run.VerticesTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-- The path that commands draw, each a letter with its numbers. -/
def drawn (commands : List (Utf16 × List Int)) : List Step := [
  .let_ 1 n%"path" (.call n%"NewPath" []),
  .let_ 2 n%"pen" (.record n%"Record" [n%"x", n%"y", n%"control point", n%"last"] [int 0, int 0, .lit (.enum n%"none"), .lit (.enum n%"none")])] ++
  commands.map fun (letter, numbers) =>
    .perform 3 (.call n%"DrawACommand" [x n%"path", x n%"pen", .record n%"Record" [n%"letter", n%"parameters"] [Run.DrawingTest.text letter, .list (numbers.map int)]])

/-- A path with its vertices, each as one number, 10 times its x and its y, with how many of its subpaths a stroke has, and with the point where the segment ends that comes behind its fourth vertex, 0 for none. -/
structure Case where
  id : Name
  commands : List (Utf16 × List Int)
  vertices : List Int
  stroked : Int
  next : Int

def Case.alg (one : Case) : Alg := DrawingTest.alg one.id [] <| drawn one.commands ++ [
  .let_ 4 n%"numbers" (.list [int 0, .prim .listLength [.field (.call n%"WithoutSecondClosepaths" [x n%"path"]) n%"subpaths"]]),
  .forEach 5 n%"point" (.call n%"TheVerticesOf" [x n%"path"]) [.act 0x0501 .append [asOne (x n%"point"), x n%"numbers"]],
  .let_ 6 n%"next" (.call n%"TheSegmentAfterAVertex" [x n%"path", int 3]),
  .if_ 7 (.not (.is (x n%"next") (.lit (.enum n%"none")))) [.set 0x0700 (.index (x n%"numbers") (int 0)) (asOne (.field (.field (x n%"next") n%"segment") n%"end"))] [],
  .return_ 8 (x n%"numbers")]
where
  asOne (point : Expr) : Expr := .prim .add [.prim .mul [int 10, .index point (int 0)], .index point (int 1)]

def corner : List (Utf16 × List Int) := [(u%"M", [1, 1]), (u%"H", [4]), (u%"V", [5])]
def z : Utf16 × List Int := (u%"z", [])

def cases : List Case := [
  ⟨n%"M1 1H4V5", corner, [11, 41, 45], 1, 0⟩,
  ⟨n%"M1 1H4V5z", corner ++ [z], [11, 41, 45, 11], 1, 41⟩,
  ⟨n%"M1 1H4V5zV7", corner ++ [z, (u%"V", [7])], [11, 41, 45, 11, 17], 2, 17⟩,
  ⟨n%"M1 1H4V5zz", corner ++ [z, z], [11, 41, 45, 11, 11], 1, 11⟩,
  ⟨n%"M1 1H4V5zzV7", corner ++ [z, z, (u%"V", [7])], [11, 41, 45, 11, 11, 17], 2, 11⟩,
  ⟨n%"M1 1H4V5zM1 1z", corner ++ [z, (u%"M", [1, 1]), z], [11, 41, 45, 11, 11, 11], 2, 41⟩,
  ⟨n%"M1 1M2 2", [(u%"M", [1, 1]), (u%"M", [2, 2])], [11, 22], 2, 0⟩]

/-- The cases, and what a letter in capitals takes of ECMA-262. -/
def given : List Alg := cases.map (·.alg) ++
  [n%"StringToCodePoints", n%"CodePointAt", n%"CodePointsToString", n%"UTF16EncodeCodePoint", n%"UTF16SurrogatePairToCodePoint"].filterMap Ecma.Gen.Es2026.program.algs.find?

/-- The texts with these cases. In the other program a path has a vertex at the start of each subpath, also of one that no moveto began, as it once was here. -/
def program (_ : Unit) : Machine.Program := programWith given
def wrongProgram (_ : Unit) : Machine.Program :=
  let wrong := DrawingTest.alg n%"IsAVertex" [n%"subpath", n%"place"] [.return_ 1 yes]
  let everyEnd := DrawingTest.alg n%"TheVerticesOf" [n%"path"] [.let_ 1 n%"vertices" (.list []),
    .forEach 2 n%"subpath" (.field (x n%"path") n%"subpaths") [.forEach 0x0201 n%"segment" (.field (x n%"subpath") n%"segments") [.act 0x020101 .append [.field (x n%"segment") n%"end", x n%"vertices"]]],
    .return_ 3 (x n%"vertices")]
  programWith (wrong :: everyEnd :: given)

/-- The texts, where the segment behind a closed subpath is always that subpath's own first line, as it was here for a day. -/
def programWithTheFirstLine (_ : Unit) : Machine.Program :=
  programWith (DrawingTest.alg n%"TheSegmentBehindTheClosepathOf" [n%"path", n%"i"] [.return_ 1 (.lit (.enum n%"none"))] :: given)

def isAsCounted (program : Machine.Program) (one : Case) : Bool :=
  match gives program one.id [] with
  | .xs found => ArcsTest.areNear found (one.next :: one.stroked :: one.vertices)
  | _ => false

/-- spec 023 FR10 (SVG 2 §9.3.4, §13.7.4): a subpath that begins where the last one was closed has no vertex of its own there, a second closepath has one, and only what that makes is left out of a stroke. -/
def vertices_behind_a_closepath (_ : Unit) : Bool := cases.length == 7 && cases.all (isAsCounted (program ()))

/-- spec 023 FR10, spec 005 FR13: with a vertex at the start of every subpath, the three paths where a command that is no moveto comes behind a closepath have too many, and the others are the same. -/
def a_second_vertex_is_noticed (_ : Unit) : Bool := cases.map (isAsCounted (wrongProgram ())) == [true, true, false, false, false, true, true]

/-- spec 023 FR10, spec 005 FR13: the segment behind the vertex of a closepath is that of the command behind it, so the three paths that go on without a moveto are others when it is the first line of the closed subpath. -/
def the_first_line_is_noticed (_ : Unit) : Bool := cases.map (isAsCounted (programWithTheFirstLine ())) == [true, true, false, false, false, true, true]

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) :=
  [("vertices_behind_a_closepath", vertices_behind_a_closepath), ("a_second_vertex_is_noticed", a_second_vertex_is_noticed), ("the_first_line_is_noticed", the_first_line_is_noticed)]

end Run.VerticesTest
