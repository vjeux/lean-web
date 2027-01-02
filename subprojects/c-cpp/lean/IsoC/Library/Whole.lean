import IsoC.Library.Bits
import IsoC.Library.Bounds
import IsoC.Library.Characters
import IsoC.Library.ComplexNumbers
import IsoC.Library.Encodings
import IsoC.Library.Locales
import IsoC.Library.Math
import IsoC.Library.Print
import IsoC.Library.Scan
import IsoC.Library.Threads
import IsoC.Library.Times
import IsoC.Library.Utilities
import IsoC.Library.WideStrings

/-!
# The library whole

Every function by its name, and what goes on when a function of the program returns that the library has called.
-/

namespace IsoC.Library

/-- All functions of the library by their names (C23 7). -/
def entries : Std.HashMap String Implementation :=
  Std.HashMap.ofList (Strings.entries ++ Characters.entries ++ multibyteEntries ++ streamEntries ++ argumentEntries ++ printEntries ++ scanEntries ++ WideStrings.entries ++ Times.entries ++ utilityEntries ++ controlEntries
    ++ localeEntries ++ Math.entries ++ ComplexNumbers.entries ++ Bits.entries ++ threadEntries ++ Encodings.entries ++ Bounds.entries)

/-- The floating-point numbers among the arguments of a function. -/
def realNumbersOf (arguments : List (Value × Ty)) : List Floating.Number := arguments.filterMap fun (own, _) => match own with | .floating x => some x | _ => none

/-- A function that the library has called has returned this. -/
def goOn (task : Task) (value : Value) : Lib (Outcome OfLibrary) := do
  match task, value with
  | .exiting status, _ => exitOn status
  | .quickExiting status, _ => quickExitOn status
  | .sorting own, .integer result => sortWith own result
  | .searching own, .integer result => searchWith own result
  | .signal number isAbort, _ => handled number isAbort
  | .returning value, _ => return .returned value
  | .constraint value, _ => return .returned value
  | .interrupted number environment, _ => interruptedBy number environment
  | _, _ => goOnWaiting task value

/-- The library with what comes from outside: files, the environment, the time, and what stands in the standard input. -/
def whole (outside : Data) : Library OfLibrary where
  call types program pragmas name := (entries[name]?).map fun own arguments => (do
      checkHandler name arguments
      let arguments ← Math.heard name arguments
      fun context => own arguments { context with numbers := realNumbersOf arguments } : Lib _)
    { types, program, pragmas, name, numbers := realNumbersOf arguments }
  receive types program number := signalled number { types, program }
  resume types program task value := goOn task value { types, program }
  exit types program status := exitWith status { types, program }
  isReady := canGoOn
  pass := spend
  idle := skip
  isChanged := isOtherData
  objects := ["__iso_streams", "__iso_errno"]
  settings := outside.environment.map fun (name, value) => bytesOfText (name ++ "=" ++ value)
  initial := outside

/-- What a program finds when it starts: its name, files, the environment, and its input. The three standard streams are open (C23 7.23.3p7/1, 7.23.3p7/2); one that goes to a device that is interactive, as `isInteractive` says (C23
5.2.2.4p7), is buffered by the line, and that for errors not at all. -/
def outside (program : String) (files : List (String × Array UInt8)) (input : Array UInt8) (environment : List (String × String)) (isInteractive : Bool) : Data :=
  let contents := #[input, #[], #[]] ++ (files.map (·.2)).toArray
  { program, environment, contents, isInteractive, names := Std.HashMap.ofList (files.zipIdx.map fun ((name, _), number) => (name, number + 3))
    streams := #[{ file := 0, canRead := true, canWrite := false, buffering := if isInteractive then .line else .full }, { file := 1, canRead := false, canWrite := true, buffering := if isInteractive then .line else .full },
      { file := 2, canRead := false, canWrite := true, buffering := .none }] }

end IsoC.Library
