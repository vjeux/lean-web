import Rust.Syntax.Input

/-!
# Reading Rust (spec 073 FR22)

`lean-web-rust read [--edition <2015|2018|2021|2024>] <file> …` reads each file by the Reference's lexer and grammar and says of each that it can't read where and by which rule that is.
-/

open Rust Rust.Lexer Rust.Grammar Rust.Grammar.Reference Rust.Syntax

def editionOf : String → Option Edition
  | "2015" => some .e2015
  | "2018" => some .e2018
  | "2021" => some .e2021
  | "2024" => some .e2024
  | _ => none

/-- The words around a place of a text, on one line. -/
def around (text : String) (offset : Nat) : String :=
  let signs := ((text.toList.drop (offset - 50)).take 80).map fun c => if c == '\n' then ' ' else c
  String.ofList signs

def readFiles (edition : Edition) (paths : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let grammar := ready edition
  let mut size := 0
  let mut count := 0
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    size := size + bytes.size
    match readFile grammar bytes with
    | .ok _ => count := count + 1
    | .refused why => IO.println s!"{path} breaks {why.rule} at {why.place.offset}: {around ((String.fromUTF8? bytes).getD "") why.place.offset}"
    | .undecided _ place => IO.println s!"{path}: undecided at {place.offset}"
    | .unsupported rule place => IO.println s!"{path}: {rule} is not written yet, at {place.offset}"
  IO.println s!"{count} of {paths.length} files read, {size} bytes in {(← IO.monoMsNow) - start} ms"
  return if count == paths.length then 0 else 1

def main : List String → IO UInt32
  | "read" :: "--edition" :: year :: paths => match editionOf year with
    | some edition => readFiles edition paths
    | none => do IO.eprintln s!"`{year}` names none of the four editions"; return 2
  | "read" :: paths => readFiles .e2024 paths
  | _ => do IO.eprintln "lean-web-rust read [--edition <2015|2018|2021|2024>] <file> …"; return 2
