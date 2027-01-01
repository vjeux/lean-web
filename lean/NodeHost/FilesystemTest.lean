import NodeHost.ApiTest
import NodeHost.Filesystem

/-!
# `std::filesystem`, as GNU's library has it

`crates/node-source/tests/filesystem.cc` is a small program of C++, and here are the same calls on a file system that is empty but for `/r`. Each line is what the program prints when the compiler of the system makes it
(`the_library_gives_these_lines` of that crate runs it and compares).
-/

namespace NodeHost.FilesystemTest

open Ecma Ecma.Machine
open Node.Cpp
open NodeHost.ApiTest (made)

section
variable [Runner]

/-- A path. -/
def at_ (text : String) : M Ptr := made 40 fun p => Filesystem.putPath p text
def under (name : String) : M Ptr := at_ ("/r/" ++ name)

/-- A file with a text. -/
def write (name text : String) : M Unit := do
  let _ ← onFiles (-1) do
    let fd ← Disk.openFile ("/r/" ++ name) 0o1101 0o644
    let _ ← Disk.writeOpen fd text.toUTF8 none
    Disk.close fd
def read (name : String) : M String := do
  match ← onFiles (-1) (do return (← Disk.inode (← Disk.numberOf ("/r/" ++ name))).content) with
  | .ok (.file bytes) => return String.fromUTF8! bytes
  | _ => return "nothing"

/-- The lines of the program: what each call gives, and the number of its error. -/
def lines : M (List String) := do
  let error ← alloc 16
  Std.ErrorCode.empty error
  let code : M String := return toString (← Std.ErrorCode.value error)
  let truth (what : String) (call : M Bool) : M String := do let b ← call; return s!"{what}: {if b then 1 else 0} {← code}"
  let path (what : String) (call : Ptr → M Unit) : M String := do let p ← made 40 call; return s!"{what}: \"{← Filesystem.pathOf p}\" {← code}"
  let kind (what : String) (call : Ptr → M Unit) : M String := do
    let s ← made 8 call
    return s!"{what}: {← Std.PathOf.type s} {← Std.PathOf.permissions s} {← code}"
  let nothing (what : String) (call : M Unit) : M String := do call; return s!"{what}: {← code}"
  let _ ← Filesystem.createDirectories (← under "d/e") error
  write "a" "one"
  write "b" "two"
  Filesystem.createSymlink (← at_ "nowhere") (← under "l") error
  let copy (what from_ to : String) (options : UInt16 := 0) : M String := do truth what (Filesystem.copyFile (← under from_) (← under to) options error)
  let mut out := #[← copy "copy to itself" "a" "a", ← copy "copy on another" "a" "b", ← copy "copy a directory" "d" "x", ← copy "copy on a directory" "a" "d", ← copy "copy nothing" "no" "x",
    ← copy "copy and let be" "a" "b" 1, s!"b has {← read "b"}", ← copy "copy over" "a" "b" 2, s!"b has {← read "b"}", ← copy "copy a link" "l" "x", ← copy "copy into nothing" "a" "no/x", ← copy "copy itself over" "a" "a" 2]
  out := out.push (← truth "equal without both" (do Filesystem.equivalent (← under "no") (← under "other") error))
  out := out.push (← truth "equal without one" (do Filesystem.equivalent (← under "a") (← under "other") error))
  out := out.push (← truth "equal" (do Filesystem.equivalent (← under "a") (← under "d/../a") error))
  out := out.push (← kind "status of nothing" fun r => do Filesystem.status true r (← under "no") error)
  out := out.push (← kind "link status of nothing" fun r => do Filesystem.status false r (← under "no") error)
  out := out.push (← kind "link status below a file" fun r => do Filesystem.status false r (← under "a/b") error)
  out := out.push (← kind "status of a link" fun r => do Filesystem.status true r (← under "l") error)
  out := out.push (← kind "link status of a link" fun r => do Filesystem.status false r (← under "l") error)
  out := out.push (← kind "status of a file" fun r => do Filesystem.status true r (← under "a") error)
  out := out.push (← truth "a directory again" (do Filesystem.createDirectory (← under "d") error))
  out := out.push (← truth "a directory on a file" (do Filesystem.createDirectory (← under "a") error))
  out := out.push (← truth "directories" (do Filesystem.createDirectories (← under "m/n/") error))
  out := out.push (← truth "directories again" (do Filesystem.createDirectories (← under "m/n") error))
  out := out.push (← truth "directories below a file" (do Filesystem.createDirectories (← under "a/n") error))
  out := out.push (← truth "directories with points" (do Filesystem.createDirectories (← under "m/../q/./r") error))
  out := out.push (← path "canonical" fun r => do Filesystem.weaklyCanonical r (← under "d/../l/../zz/./y") error)
  out := out.push (← path "canonical from here" fun r => do Filesystem.weaklyCanonical r (← at_ "nope/x") error)
  out := out.push (← path "canonical of nothing" fun r => do Filesystem.weaklyCanonical r (← at_ "") error)
  out := out.push (← path "whole" fun r => do Filesystem.absolute r (← at_ "x/../y") error)
  out := out.push (← path "whole of nothing" fun r => do Filesystem.absolute r (← at_ "") error)
  out := out.push (← path "a link" fun r => do Filesystem.readSymlink r (← under "l") error)
  out := out.push (← path "a link of a file" fun r => do Filesystem.readSymlink r (← under "a") error)
  out := out.push (← path "a link of nothing" fun r => do Filesystem.readSymlink r (← under "no") error)
  out := out.push (← truth "remove nothing" (do Filesystem.remove (← under "no") error))
  out := out.push (← truth "remove a directory" (do Filesystem.remove (← under "d") error))
  out := out.push (← truth "remove a file" (do Filesystem.remove (← under "b") error))
  out := out.push s!"remove all of nothing: {← Filesystem.removeAll (← under "no") error} {← code}"
  out := out.push s!"remove all: {← Filesystem.removeAll (← under "d") error} {← code}"
  out := out.push (← nothing "permissions" (do Filesystem.permissions (← under "a") 0o400 1 error))
  out := out.push (← nothing "more permissions" (do Filesystem.permissions (← under "a") 0o022 2 error))
  out := out.push (← nothing "fewer permissions" (do Filesystem.permissions (← under "a") 0o020 4 error))
  out := out.push (← kind "and then" fun r => do Filesystem.status true r (← under "a") error)
  out := out.push (← nothing "permissions of a link" (do Filesystem.permissions (← under "l") 0o400 9 error))
  out := out.push (← nothing "permissions of nothing" (do Filesystem.permissions (← under "no") 0o400 1 error))
  let iterator ← alloc 16
  let isOver : M Bool := return (← load Ptr iterator) == .null
  out := out.push (← truth "entries of nothing" (do Filesystem.iterate iterator (← under "no") error 0; isOver))
  out := out.push (← truth "entries of a file" (do Filesystem.iterate iterator (← under "a") error 0; isOver))
  out := out.push (← truth "entries of an empty directory" (do Filesystem.iterate iterator (← under "q/r") error 0; isOver))
  out := out.push (← truth "entries" (do Filesystem.iterate iterator (← under "q") error 0; isOver))
  out := out.push s!"an entry: \"{← Filesystem.pathOf (← Filesystem.entry iterator)}\""
  out := out.push (← truth "the next one" (do let _ ← Filesystem.next iterator error; isOver))
  out := out.push (← nothing "a link on a file" (do Filesystem.createSymlink (← at_ "x") (← under "a") error))
  out := out.push (← nothing "a link to nothing" (do Filesystem.createSymlink (← at_ "") (← under "s") error))
  out := out.push (← nothing "copy a link as one" (do Filesystem.copySymlink (← under "l") (← under "k") error))
  out := out.push (← path "and that" fun r => do Filesystem.readSymlink r (← under "k") error)
  return out.toList

end

/-- The lines, or why there are none. -/
def given : List String := match NodeHost.program? with
  | .error why => [why]
  | .ok P =>
    letI := runner P
    let s := ApiTest.nothing P
    let files : Disk.Files := { inodes := #[{ content := .link "", mode := 0 }, { content := .directory 1 [("r", 2)] true, mode := 0o755 }, { content := .directory 1 [] true, mode := 0o755 }] }
    match lines { s with world := { s.world with inner := { s.world.inner with kernel := { files } } } } with
    | .ok all _ => all
    | .error why _ => [s!"{repr why}"]

/-- What the compiled program prints. -/
def expected : List String := [
  "copy to itself: 0 17",
  "copy on another: 0 17",
  "copy a directory: 0 22",
  "copy on a directory: 0 22",
  "copy nothing: 0 2",
  "copy and let be: 0 0",
  "b has two",
  "copy over: 1 0",
  "b has one",
  "copy a link: 0 2",
  "copy into nothing: 0 2",
  "copy itself over: 0 17",
  "equal without both: 0 2",
  "equal without one: 0 2",
  "equal: 1 0",
  "status of nothing: -1 65535 2",
  "link status of nothing: -1 65535 2",
  "link status below a file: -1 65535 20",
  "status of a link: -1 65535 2",
  "link status of a link: 3 511 0",
  "status of a file: 1 420 0",
  "a directory again: 0 0",
  "a directory on a file: 0 17",
  "directories: 1 0",
  "directories again: 0 0",
  "directories below a file: 0 20",
  "directories with points: 1 0",
  "canonical: \"/r/zz/y\" 0",
  "canonical from here: \"nope/x\" 0",
  "canonical of nothing: \"\" 0",
  "whole: \"/x/../y\" 0",
  "whole of nothing: \"\" 22",
  "a link: \"nowhere\" 0",
  "a link of a file: \"\" 22",
  "a link of nothing: \"\" 2",
  "remove nothing: 0 0",
  "remove a directory: 0 39",
  "remove a file: 1 0",
  "remove all of nothing: 0 0",
  "remove all: 2 0",
  "permissions: 0",
  "more permissions: 0",
  "fewer permissions: 0",
  "and then: 1 258 0",
  "permissions of a link: 95",
  "permissions of nothing: 2",
  "entries of nothing: 1 2",
  "entries of a file: 1 20",
  "entries of an empty directory: 1 0",
  "entries: 0 0",
  "an entry: \"/r/q/r\"",
  "the next one: 1 0",
  "a link on a file: 17",
  "a link to nothing: 2",
  "copy a link as one: 0",
  "and that: \"nowhere\" 0"]

-- spec 021 FR25
#guard given == expected

end NodeHost.FilesystemTest
