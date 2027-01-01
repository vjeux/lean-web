import NodeHost.C
import Node.Cpp.Std.Path

/-!
# What `std::filesystem` asks the system

[fs.op.funcs] and [fs.class.directory.iterator] say of each function which call of POSIX does it, and `Files.lean` has these. What needs no system, such as the parts of a path, stands in
`Node/Cpp/Std/Path.lean`. Which number an error of `copy_file` has is open, and so is the order of a directory (`docs/open-points.md`).

Every function has the place of an `error_code`, or null when its caller gave none: then an exception is thrown, and that ends the program.
-/

namespace NodeHost.Filesystem

open Node.Cpp (M Ptr load store alloc undefined toInt limit)
open Node.Cpp.Std (ErrorCode.set ErrorCode.clear ErrorCode.generic thrown)
open Node.Cpp.Std.PathOf (Bytes)
open NodeHost.Disk (ENOENT ENOTDIR EEXIST EACCES EINVAL hasFlag)

/-- "Operation not supported" of Linux. -/
def ENOTSUP : Nat := 95

/-- The number that GNU's library gives an error that no call of the system has reported, where the draft only asks for one (`docs/open-points.md`): a file of `copy_file` that is no regular one. -/
def irregular : Nat := EINVAL

/-! ## Paths and errors -/

def textOf (path : Bytes) : String := .ofList (path.map fun b => Char.ofNat b.toNat)
def bytesOf (s : String) : Bytes := s.toList.map fun c => c.toNat.toUInt8
/-- A path of the program, with a character for each byte as `Files.lean` has them. -/
def pathOf (p : Ptr) : M String := return textOf (← Node.Cpp.Std.PathOf.read p)
def putPath (result : Ptr) (s : String) : M Unit := Node.Cpp.Std.PathOf.make result (bytesOf s)

/-- [fs.err.report]: the `error_code` of the caller says what the system has reported, or that it has reported nothing. What a function gives then is `otherwise`. The number is of `generic_category()`, as in GNU's library: the draft leaves the
category to it, and a number of POSIX is the same condition by either. -/
def reported {α : Type} (error : Ptr) (otherwise : α) : Except Nat α → M α
  | .ok a => do
    if error ≠ .null then ErrorCode.clear error
    return a
  | .error n => do
    if error = .null then thrown "`filesystem_error`" else
    ErrorCode.set error (Int32.ofNat n) (← ErrorCode.generic)
    return otherwise

/-- What a call on files gives, with its error reported. -/
def asked {α : Type} (error : Ptr) (otherwise : α) (act : Disk.Action α) : M α := do reported error otherwise (← onFiles (-1) act)

/-! ## What a file is -/

/-- [fs.enum.file.type], as the header has them from which the program is made. -/
def kindOf (i : Disk.Inode) : Int8 := match i.content with
  | .file _ => 1
  | .directory .. => 2
  | .link _ => 3
  | .device .. => 5

def isFile (i : Disk.Inode) : Bool := kindOf i == 1

/-- `__status`, `__symlink_status`: [fs.op.status], [fs.op.symlink.status]. A path whose elements aren't all there gives `not_found`, also for the second one, although that section ends with the words that it gives `none` for every
error: it begins by saying that it does the same as the first. -/
def status (follows : Bool) (result path error : Ptr) : M Unit := do
  let p ← pathOf path
  match ← onFiles (-1) (do Disk.inode (← Disk.numberOf p follows)) with
  | .ok i =>
    if error ≠ .null then ErrorCode.clear error
    Node.Cpp.Std.PathOf.ofStatus result (kindOf i) (UInt32.ofNat i.mode)
  | .error n =>
    let isMissing := n == ENOENT || n == ENOTDIR
    if error ≠ .null || !isMissing then reported error () (.error n)
    Node.Cpp.Std.PathOf.ofStatus result (if isMissing then -1 else 0) 0xFFFF

/-- `__equivalent`: [fs.op.equivalent] -/
def equivalent (p q error : Ptr) : M Bool := do
  let (p, q) := (← pathOf p, ← pathOf q)
  asked error false (do return (← Disk.numberOf p) == (← Disk.numberOf q))

/-- `__read_symlink`: [fs.op.read.symlink] -/
def readSymlink (result path error : Ptr) : M Unit := do
  let p ← pathOf path
  putPath result (← asked error "" (do match (← Disk.inode (← Disk.numberOf p false)).content with | .link to => return to | _ => Disk.Action.fail EINVAL))

/-! ## Whole paths -/

/-- `__current_path`: [fs.op.current.path] -/
def currentPath (result error : Ptr) : M Unit := do putPath result (← asked error "" (Disk.realPath "."))

/-- `__absolute`: [fs.op.absolute]: a path from where the process is. An empty one leads to nothing, which is an error. -/
def absolute (result path error : Ptr) : M Unit := do
  let p ← pathOf path
  if p.isEmpty then
    let _ ← reported error () (.error EINVAL)
    return ← putPath result ""
  let here ← asked error "" (Disk.realPath ".")
  Node.Cpp.Std.PathOf.make result (if here.isEmpty then [] else Node.Cpp.Std.PathOf.append (bytesOf here) (bytesOf p))

/-- The first elements of a path that lead to something, and those behind them. -/
def leading (known : Bytes) : List Bytes → M (Bytes × List Bytes)
  | [] => return (known, [])
  | one :: rest => do
    let more := Node.Cpp.Std.PathOf.append known one
    match ← onFiles (-1) (Disk.numberOf (textOf more)) with
    | .ok _ => leading more rest
    | .error _ => return (known, one :: rest)

/-- `__weakly_canonical`: [fs.op.weakly.canonical]: as many of the first elements as there are without links in them, and the others behind that, in normal form. -/
def weaklyCanonical (result path error : Ptr) : M Unit := do
  let (known, rest) ← leading [] (Node.Cpp.Std.PathOf.elements (← Node.Cpp.Std.PathOf.read path))
  let real ← if known.isEmpty then reported error (some "") (.ok (some "")) else asked error none (do return some (← Disk.realPath (textOf known)))
  match real with
  | none => putPath result ""
  | some real => Node.Cpp.Std.PathOf.make result (Node.Cpp.Std.PathOf.normal (rest.foldl Node.Cpp.Std.PathOf.append (bytesOf real)))

/-! ## New files -/

/-- [fs.op.create.directory]: whether there is a new one. One that is there already is no error. -/
def newDirectory (path : String) : M (Except Nat Bool) := do
  match ← onFiles (-1) (Disk.makeDirectory path 0o777) with
  | .ok _ => return .ok true
  | .error n => match ← onFiles (-1) (do Disk.inode (← Disk.numberOf path)) with
    | .ok i => return if n == EEXIST && kindOf i == 2 then .ok false else .error n
    | .error _ => return .error n

/-- `__create_directory` -/
def createDirectory (path error : Ptr) : M Bool := do reported error false (← newDirectory (← pathOf path))

/-- `__create_directories`: [fs.op.create.directories]: one for each element that leads to nothing. It gives whether the last one is new. -/
def createDirectories (path error : Ptr) : M Bool := do
  let (known, rest) ← leading [] (Node.Cpp.Std.PathOf.elements (← Node.Cpp.Std.PathOf.read path))
  let mut (at_, made) := (known, false)
  for one in rest do
    at_ := Node.Cpp.Std.PathOf.append at_ one
    match ← newDirectory (textOf at_) with
    | .ok isNew => made := isNew || one.isEmpty && made
    | .error n => return ← reported error false (.error n)
  reported error false (.ok made)

/-- `__create_symlink`, `__create_directory_symlink`: [fs.op.create.symlink] -/
def createSymlink (to path error : Ptr) : M Unit := do
  let (to, p) := (← pathOf to, ← pathOf path)
  asked error () (Disk.makeLink to p)

/-- `__copy_symlink`: [fs.op.copy.symlink] -/
def copySymlink (from_ to error : Ptr) : M Unit := do
  let (p, q) := (← pathOf from_, ← pathOf to)
  asked error () do
    let .link text := (← Disk.inode (← Disk.numberOf p false)).content | Disk.Action.fail EINVAL
    Disk.makeLink text q

/-- `__copy_file`: [fs.op.copy.file]. Of the options, 1 lets a file be that is there, 2 writes over it, and 4 does that to an older one. -/
def copyFile (from_ to : Ptr) (options : UInt16) (error : Ptr) : M Bool := do
  let (p, q) := (← pathOf from_, ← pathOf to)
  let options := options.toNat
  let look (path : String) := onFiles (-1) (do let n ← Disk.numberOf path; return (n, ← Disk.inode n))
  let (n, i) ← match ← look p with
    | .ok found => pure found
    | .error number => return ← reported error false (.error number)
  if !isFile i then return ← reported error false (.error irregular)
  if let .ok (m, old) := ← look q then
    if !isFile old then return ← reported error false (.error irregular)
    if m == n || options % 8 == 0 then return ← reported error false (.error EEXIST)
    if !hasFlag options 2 && !(hasFlag options 4 && i.times.2.1 > old.times.2.1) then return ← reported error false (.ok false)
  let .file bytes := i.content | return ← reported error false (.error irregular)
  -- for writing, new or emptied
  match ← onFiles (-1) (Disk.openFile q 0o1101 0o600) with
  | .error number => reported error false (.error number)
  | .ok fd =>
    if bytes.size > 0 then let _ ← C.put fd bytes.toList none
    asked error false do
      Disk.setMode (← Disk.fileOf fd) i.mode
      Disk.close fd
      return true

/-! ## Changes -/

/-- `__permissions`: [fs.op.permissions]: 1 takes other ones, 2 adds them, 4 takes them away, and with 8 a symbolic link is meant itself: Linux has no permissions for one (chmod(2)). -/
def permissions (path : Ptr) (perms : UInt32) (options : UInt8) (error : Ptr) : M Unit := do
  let p ← pathOf path
  let (perms, options) := (perms.toNat &&& 0o7777, options.toNat)
  asked error () do
    let n ← Disk.numberOf p (!hasFlag options 8)
    let i ← Disk.inode n
    if kindOf i == 3 then Disk.Action.fail ENOTSUP
    Disk.setMode n (if hasFlag options 2 then i.mode ||| perms else if hasFlag options 4 then i.mode &&& (0o7777 ^^^ perms) else perms)

/-- The names in a directory without those of itself and the one above it, or nothing for another file. -/
def namesBelow (path : String) : Disk.Action (Option (List String)) := do
  let n ← Disk.numberOf path false
  match (← Disk.inode n).content with
  | .directory .. => return some (((← Disk.namesIn n).map (·.1)).filter fun name => name != "." && name != "..")
  | _ => return none

/-- Takes away what a path leads to, and everything in it. It gives how many files that were. -/
def removeTree : (deepest : Nat) → (path : String) → M (Except Nat Nat)
  | 0, _ => limit "directories in directories"
  | deepest + 1, path => do
    match ← onFiles (-1) (namesBelow path) with
    | .error n => return .error n
    | .ok none => return (← onFiles (-1) (Disk.removeName path false)).map fun _ => 1
    | .ok (some names) =>
      let mut count := 1
      for name in names do
        match ← removeTree deepest (path ++ "/" ++ name) with
        | .ok n => count := count + n
        | .error n => return .error n
      return (← onFiles (-1) (Disk.removeName path true)).map fun _ => count

/-- What removing gives: that nothing is there is no error ([fs.op.remove], [fs.op.remove.all]). -/
def orNothing (removed : Except Nat Nat) : Except Nat Nat := match removed with
  | .error n => if n == ENOENT || n == ENOTDIR then .ok 0 else .error n
  | .ok n => .ok n

/-- `__remove`: [fs.op.remove]: a file, or an empty directory. -/
def remove (path error : Ptr) : M Bool := do
  let p ← pathOf path
  let removed ← onFiles (-1) do
    let isDirectory := kindOf (← Disk.inode (← Disk.numberOf p false)) == 2
    Disk.removeName p isDirectory
    return 1
  return (← reported error 0 (orNothing removed)) == 1

/-- `__remove_all`: [fs.op.remove.all] -/
def removeAll (path error : Ptr) : M UInt64 := do
  let removed ← removeTree 4096 (← pathOf path)
  match ← reported error none ((orNothing removed).map some) with
  | some n => return UInt64.ofNat n
  | none => return 0xFFFFFFFFFFFFFFFF

/-! ## Directories

[fs.class.directory.iterator]: an iterator has a pointer to what several of them share, null at the end: how many entries there are, which one is next, and the entries. All names are read at the beginning, for what a program sees of a later
change is open. An entry is its path: the draft lets a library keep more of a file there, and this one asks the system each time. The entries go as the iterator goes on, for none that is copied from it is good any more then
([input.iterators]). -/

/-- How many bytes an entry has (`sizeof(filesystem::directory_entry)` in `Std/Path.lean`). -/
def entrySize : Nat := Node.Cpp.Std.PathOf.size_of_entry
def entryAt (all : Ptr) (i : Nat) : Ptr := all +ₚ (16 + entrySize * i)

/-- `directory_iterator::directory_iterator(const path &, error_code *, directory_options)`. 2 makes an end of a directory that nobody may read. -/
def iterate (this path error : Ptr) (options : UInt8) : M Unit := do
  let p ← Node.Cpp.Std.PathOf.read path
  store this Ptr.null
  store (this +ₚ 8) Ptr.null
  let names ← onFiles (-1) do
    let n ← Disk.numberOf (textOf p)
    return ((← Disk.namesIn n).map (·.1)).filter fun name => name != "." && name != ".."
  let names := match names with
    | .error n => if n == EACCES && hasFlag options.toNat 2 then .ok [] else .error n
    | names => names
  let names ← reported error [] names
  if names.isEmpty then return
  let all ← alloc (16 + entrySize * names.length)
  store all (UInt64.ofNat names.length)
  store (all +ₚ 8) (0 : UInt64)
  for (name, i) in names.zipIdx do Node.Cpp.Std.PathOf.make (entryAt all i) (Node.Cpp.Std.PathOf.append p (bytesOf name))
  store this all

/-- `directory_iterator::__dereference()` -/
def entry (this : Ptr) : M Ptr := do
  let all ← load Ptr this
  if all = .null then undefined "what the end of a directory leads to" else
  return entryAt all (← load UInt64 (all +ₚ 8)).toNat

/-- `directory_iterator::__increment(error_code *)` -/
def next (this error : Ptr) : M Ptr := do
  let all ← load Ptr this
  if all = .null then undefined "what is behind the end of a directory" else
  let (count, i) := ((← load UInt64 all).toNat, (← load UInt64 (all +ₚ 8)).toNat)
  Node.Cpp.Std.PathOf.finish (entryAt all i)
  if i + 1 < count then store (all +ₚ 8) (UInt64.ofNat (i + 1)) else
    Node.Cpp.free all
    store this Ptr.null
  reported error this (.ok this)

end NodeHost.Filesystem
