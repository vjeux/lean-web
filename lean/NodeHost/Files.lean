import Host.Choice

/-!
# The file system that a Node process has

Inodes, directories and open files as Linux has them, without anything of the machine: what a system call does to them is a function from the files to
an answer, an error by its number, or a question to the outside. A run starts with nothing but the root; whatever else there is comes from outside
when it is asked for (spec 021 FR6), so a run needs only what it looks at.

A path is a text with a character for each byte.
-/

namespace NodeHost.Disk

open Host

/-- Numbers of errors, as `errno.h` has them. -/
def ENOENT : Nat := 2
def EIO : Nat := 5
def EBADF : Nat := 9
def EAGAIN : Nat := 11
def EACCES : Nat := 13
def EEXIST : Nat := 17
def EXDEV : Nat := 18
def ENOTDIR : Nat := 20
def EISDIR : Nat := 21
def EINVAL : Nat := 22
def ENOTTY : Nat := 25
def ESPIPE : Nat := 29
def EPIPE : Nat := 32
def EPERM : Nat := 1
def ENOTEMPTY : Nat := 39
def ELOOP : Nat := 40

/-- What stands in a place of the file system. -/
inductive Content where
  | file (bytes : ByteArray)
  /-- The names in a directory, each with the number of what it leads to; 0 stands for a name that is known not to be there. `isWhole` when no other name
  is there. -/
  | directory (parent : Nat) (entries : List (String × Nat)) (isWhole : Bool)
  | link (to : String)
  /-- A character device by its numbers: `/dev/null` is 1 and 3. -/
  | device (major minor : Nat)
deriving Inhabited

/-- A file, a directory or something else. -/
structure Inode where
  content : Content
  /-- The permission bits. -/
  mode : Nat
  uid : Nat := 1000
  gid : Nat := 1000
  links : Nat := 1
  /-- When it was read, written, changed and made, in nanoseconds. -/
  times : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
  /-- Where the outside has it. -/
  outside : Option String := none
  /-- The names that the outside has in this directory, once somebody has asked for them. -/
  listed : Option (List String) := none
deriving Inhabited

/-- What an open file is for. -/
inductive Opened where
  | inode (number : Nat)
  /-- Where the output of the process goes. -/
  | output (stream : Stream)
  /-- Its input: what has come and was not read, and whether more can come. -/
  | input (bytes : ByteArray) (isOver : Bool)
  /-- One end of a pipe or a pair of sockets: the number of the buffer that it reads from, and of the one that it writes to. -/
  | channel (reads writes : Option Nat)
  | event (count : Nat)
  /-- The descriptors that it watches, each with the events and the number that comes back with them. -/
  | epoll (watched : List (Nat × Nat × Nat))
deriving Inhabited

/-- An open file, which several descriptors can have. -/
structure Description where
  what : Opened
  flags : Nat := 0
  offset : Nat := 0
  path : String := ""
  /-- How many descriptors have it. -/
  users : Nat := 1
deriving Inhabited

/-- What the run asks the outside. -/
inductive Asked where
  /-- What a path leads to. -/
  | entry (directory : Nat) (name path : String)
  /-- All names of a directory. -/
  | names (directory : Nat) (path : String)
deriving DecidableEq, Repr, Inhabited

/-- All files and all that is open. -/
structure Files where
  /-- By their numbers from 0 on; 1 is the root, and nothing has the number 0. -/
  inodes : Array Inode := #[{ content := .link "", mode := 0 }, { content := .directory 1 [] false, mode := 0o755, uid := 0, gid := 0, outside := some "" }]
  cwd : Nat := 1
  /-- The open files by their numbers. -/
  open_ : Array Description := #[]
  /-- Each descriptor with the number of its open file, and whether a program that takes the place of this one loses it. -/
  descriptors : List (Nat × Nat × Bool) := []
  /-- What pipes have in them, and how many ends that write each has. -/
  buffers : Array (ByteArray × Nat) := #[]
  /-- What the mode of a new file does not get. -/
  umask : Nat := 0o022
  /-- The time at which something happens to a file. -/
  now : Nat := 0
deriving Inhabited

/-- What came of a system call. -/
inductive Outcome (α : Type) where
  | ok (a : α) (files : Files)
  | error (number : Nat)
  | asks (what : Asked)
  /-- It waits until something else has happened. -/
  | waits

/-- What a system call does to files. -/
def Action (α : Type) := Files → Outcome α

namespace Action

instance : Monad Action where
  pure a := fun f => .ok a f
  bind x g := fun f => match x f with
    | .ok a f => g a f
    | .error n => .error n
    | .asks what => .asks what
    | .waits => .waits

def fail {α : Type} (number : Nat) : Action α := fun _ => .error number
def ask {α : Type} (what : Asked) : Action α := fun _ => .asks what
def wait {α : Type} : Action α := fun _ => .waits
def get : Action Files := fun f => .ok f f
def set (f : Files) : Action Unit := fun _ => .ok () f
def modify (g : Files → Files) : Action Unit := fun f => .ok () (g f)

end Action

open Action

/-! ## Inodes and paths -/

def inode (n : Nat) : Action Inode := do
  let f ← get
  match f.inodes[n]? with
  | some i => return i
  | none => fail EIO

def setInode (n : Nat) (i : Inode) : Action Unit := modify fun f => { f with inodes := f.inodes.setIfInBounds n i }

/-- A new inode, whose number comes back. -/
def newInode (i : Inode) : Action Nat := fun f =>
  let i := { i with times := (f.now, f.now, f.now, f.now) }
  .ok f.inodes.size { f with inodes := f.inodes.push i }

/-- The parts of a path between its slashes, without empty ones. -/
def partsOf (path : String) : List String := go path.toList [] where
  go : List Char → List Char → List String
    | [], part => own part
    | '/' :: rest, part => own part ++ go rest []
    | c :: rest, part => go rest (c :: part)
  own (part : List Char) : List String := if part.isEmpty then [] else [.ofList part.reverse]

/-- Where a path leads: the directory, the last name in it, and what is there, if anything is. -/
structure Place where
  directory : Nat
  name : String
  found : Option Nat
deriving Inhabited

/-- What a name leads to in a directory. -/
def lookUp (d : Nat) (name : String) : Action (Option Nat) := do
  let i ← inode d
  match i.content with
  | .directory _ entries isWhole => match entries.lookup name with
    | some 0 => return none
    | some n => return some n
    | none => match isWhole, i.outside with
      | false, some path => ask (.entry d name (path ++ "/" ++ name))
      | _, _ => return none
  | _ => fail ENOTDIR

/-- Follows the parts of a path from a directory, through so many symbolic links at most. One at the end is followed when `followsLast`. -/
def walk (followsLast : Bool) (links d : Nat) : List String → Action Place
  | [] => return { directory := d, name := ".", found := some d }
  | name :: rest => do
    let i ← inode d
    let .directory parent .. := i.content | fail ENOTDIR
    if name == "." then return ← walk followsLast links d rest
    if name == ".." then return ← walk followsLast links parent rest
    match ← lookUp d name with
    | none => if rest.isEmpty then return { directory := d, name, found := none } else fail ENOENT
    | some n => do
      let i ← inode n
      match i.content, links with
      | .link to, fewer + 1 =>
        if rest.isEmpty && !followsLast then return { directory := d, name, found := some n }
        walk followsLast fewer (if to.startsWith "/" then 1 else d) (partsOf to ++ rest)
      | .link _, 0 => fail ELOOP
      | _, links => if rest.isEmpty then return { directory := d, name, found := some n } else walk followsLast links n rest
termination_by rest => (links, rest.length)

/-- How many symbolic links a path can go through. -/
def mostLinks : Nat := 40

/-- Where a path leads from the working directory. -/
def place (path : String) (followsLast : Bool := true) : Action Place := do
  if path.isEmpty then fail ENOENT
  let f ← get
  let p ← walk followsLast mostLinks (if path.startsWith "/" then 1 else f.cwd) (partsOf path)
  -- `a/` has to be a directory
  if path.endsWith "/" then
    match p.found with
    | some n => match (← inode n).content with
      | .directory .. => return p
      | _ => fail ENOTDIR
    | none => return p
  return p

/-- The number of what a path leads to. -/
def numberOf (path : String) (followsLast : Bool := true) : Action Nat := do
  match (← place path followsLast).found with
  | some n => return n
  | none => fail ENOENT

/-- Changes the names of a directory. -/
def changeNames (d : Nat) (g : List (String × Nat) → List (String × Nat)) : Action Unit := do
  let i ← inode d
  let f ← get
  match i.content with
  | .directory parent entries isWhole =>
    let (read, _, _, made) := i.times
    setInode d { i with content := .directory parent (g entries) isWhole, times := (read, f.now, f.now, made) }
  | _ => fail ENOTDIR

def enter (d : Nat) (name : String) (n : Nat) : Action Unit := changeNames d fun es => es.filter (·.1 ≠ name) ++ [(name, n)]

/-- The whole path of a directory. -/
def pathOf (fuel : Nat) (d : Nat) : Action String := match fuel with
  | 0 => fail ENOENT
  | fuel + 1 => do
    if d == 1 then return ""
    let .directory parent .. := (← inode d).content | fail ENOTDIR
    let .directory _ entries _ := (← inode parent).content | fail ENOTDIR
    match entries.find? (·.2 == d) with
    | some (name, _) => return (← pathOf fuel parent) ++ "/" ++ name
    | none => fail ENOENT

/-- The path of a place, without any link in it. -/
def realPath (path : String) : Action String := do
  let p ← place path
  let some n := p.found | fail ENOENT
  match (← inode n).content with
  | .directory .. =>
    let whole ← pathOf 4096 n
    return if whole.isEmpty then "/" else whole
  | _ => return (← pathOf 4096 p.directory) ++ "/" ++ p.name

/-! ## Descriptors -/

/-- The open file of a descriptor, by its number. -/
def numberOfDescriptor (fd : Int) : Action Nat := do
  match fd, (← get).descriptors.lookup fd.toNat with
  | .ofNat _, some (n, _) => return n
  | _, _ => fail EBADF

def description (fd : Int) : Action (Nat × Description) := do
  let n ← numberOfDescriptor fd
  match (← get).open_[n]? with
  | some d => return (n, d)
  | none => fail EBADF

def setDescription (n : Nat) (d : Description) : Action Unit := modify fun f => { f with open_ := f.open_.setIfInBounds n d }

/-- The smallest descriptor from a number on that nothing has. -/
def free (f : Files) (least : Nat) : Nat :=
  ((List.range (f.descriptors.length + 1)).map (· + least)).find? (fun n => (f.descriptors.lookup n).isNone) |>.getD least

/-- A new descriptor for an open file. -/
def newDescriptor (d : Description) (closes : Bool) : Action Nat := fun f =>
  let fd := free f 0
  .ok fd { f with open_ := f.open_.push d, descriptors := f.descriptors ++ [(fd, f.open_.size, closes)] }

/-- Another descriptor for the same open file, from a number on. -/
def another (fd : Int) (least : Nat) (closes : Bool) : Action Nat := do
  let (n, d) ← description fd
  setDescription n { d with users := d.users + 1 }
  let f ← get
  let new := free f least
  Action.set { f with descriptors := f.descriptors ++ [(new, n, closes)] }
  return new

/-- `close` -/
def close (fd : Int) : Action Unit := do
  let (n, d) ← description fd
  setDescription n { d with users := d.users - 1 }
  modify fun f => { f with descriptors := f.descriptors.filter (·.1 ≠ fd.toNat) }
  if d.users ≤ 1 then
    match d.what with
    | .channel _ (some b) => modify fun f => { f with buffers := f.buffers.modify b fun (bytes, writers) => (bytes, writers - 1) }
    | _ => return
    -- nobody watches what is closed
  modify fun f => { f with open_ := f.open_.map fun o => match o.what with
    | .epoll watched => { o with what := .epoll (watched.filter fun w => w.1 ≠ fd.toNat || d.users > 1) }
    | _ => o }

/-- `dup2`, `dup3` -/
def duplicate (fd to : Int) (closes : Bool) : Action Nat := do
  let _ ← description fd
  if fd == to then return to.toNat
  let f ← get
  if (f.descriptors.lookup to.toNat).isSome then close to
  let (n, d) ← description fd
  setDescription n { d with users := d.users + 1 }
  modify fun f => { f with descriptors := f.descriptors ++ [(to.toNat, n, closes)] }
  return to.toNat

/-! ## What a file has -/

/-- What `stat` says: device, number, mode, links, owner, group, device of a device, size, block size, blocks, and the times. -/
def statOf (n : Nat) : Action (List Nat) := do
  let i ← inode n
  let (kind, size, device) := match i.content with
    | .file bytes => (0o100000, bytes.size, 0)
    | .directory .. => (0o040000, 4096, 0)
    | .link to => (0o120000, to.length, 0)
    | .device major minor => (0o020000, 0, major * 256 + minor)
  let (read, written, changed, made) := i.times
  return [2049, n, kind + i.mode, i.links, i.uid, i.gid, device, size, 4096, (size + 511) / 512, read, written, changed, made]

/-- `fstat` -/
def statOpen (fd : Int) : Action (List Nat) := do
  let (_, d) ← description fd
  let user := 1000
  let as (mode number : Nat) : List Nat := [13, number, mode, 1, user, user, 0, 0, 4096, 0, 0, 0, 0, 0]
  match d.what with
  | .inode n => statOf n
  | .output (.file _) => return as 0o100644 1
  | .output .stdout => return as 0o100644 2
  | .output .stderr => return as 0o100644 3
  | .input .. => return as 0o020666 4
  | .channel .. => return as 0o010600 5
  | .event _ | .epoll _ => return as 0o600 6

/-- Whether a flag of `open` is there. -/
def hasFlag (flags flag : Nat) : Bool := flags / flag % 2 == 1

/-- `open` -/
def openFile (path : String) (flags mode : Nat) : Action Nat := do
  let follows := !hasFlag flags 0o400000 && !(hasFlag flags 0o100 && hasFlag flags 0o200)
  let p ← place path follows
  let f ← get
  let n ← match p.found with
    | some n =>
      if hasFlag flags 0o100 && hasFlag flags 0o200 then fail EEXIST
      return ← opened n p f
    | none =>
      if !hasFlag flags 0o100 then fail ENOENT
      if path.endsWith "/" then fail EISDIR
      let n ← newInode { content := .file .empty, mode := mode &&& (0o7777 ^^^ (f.umask &&& 0o7777)) }
      enter p.directory p.name n
      pure n
  opened n p f
where
  opened (n : Nat) (p : Place) (f : Files) : Action Nat := do
    let i ← inode n
    match i.content with
    | .directory .. => if flags % 4 ≠ 0 then fail EISDIR
    | .link _ => fail ELOOP
    | .file _ =>
      if hasFlag flags 0o200000 then fail ENOTDIR
      if hasFlag flags 0o1000 && flags % 4 ≠ 0 then
        let (read, _, _, made) := i.times
        setInode n { i with content := .file .empty, times := (read, f.now, f.now, made) }
    | .device .. => if hasFlag flags 0o200000 then fail ENOTDIR
    let directory ← pathOf 4096 p.directory
    newDescriptor { what := .inode n, flags := flags &&& (0o7777777 ^^^ 0o2001300), path := directory ++ "/" ++ p.name } (hasFlag flags 0o2000000)

/-- `count` bytes from a place on, as many as there are. -/
def bytesFrom (bytes : ByteArray) (at_ count : Nat) : ByteArray := bytes.extract at_ (at_ + count)

/-- Bytes put into a file at a place, which is as long as it has to be then. -/
def putBytes (bytes : ByteArray) (at_ : Nat) (new : ByteArray) : ByteArray :=
  let bytes := if bytes.size < at_ then bytes ++ ⟨Array.replicate (at_ - bytes.size) 0⟩ else bytes
  bytes.extract 0 at_ ++ new ++ bytes.extract (at_ + new.size) bytes.size

/-- `read`, and `pread` where it says at which place. -/
def readOpen (fd : Int) (count : Nat) (at_ : Option Nat) : Action ByteArray := do
  let (n, d) ← description fd
  if d.flags % 4 == 1 then fail EBADF
  match d.what with
  | .inode i => match (← inode i).content with
    | .file bytes =>
      let from_ := at_.getD d.offset
      let got := bytesFrom bytes from_ count
      if at_.isNone then setDescription n { d with offset := from_ + got.size }
      return got
    | .directory .. => fail EISDIR
    | .device 1 3 => return .empty
    | .device 1 5 => return ⟨Array.replicate count 0⟩
    | _ => fail EINVAL
  | .input bytes isOver =>
    if at_.isSome then fail ESPIPE
    if bytes.isEmpty && !isOver then if hasFlag d.flags 0o4000 then fail EAGAIN else wait
    setDescription n { d with what := .input (bytes.extract count bytes.size) isOver }
    return bytesFrom bytes 0 count
  | .channel (some b) _ =>
    if at_.isSome then fail ESPIPE
    match (← get).buffers[b]? with
    | some (bytes, writers) =>
      if bytes.isEmpty && writers > 0 then if hasFlag d.flags 0o4000 then fail EAGAIN else wait
      modify fun f => { f with buffers := f.buffers.setIfInBounds b (bytes.extract count bytes.size, writers) }
      return bytesFrom bytes 0 count
    | none => fail EIO
  | .event value =>
    if count < 8 then fail EINVAL
    if value == 0 then if hasFlag d.flags 0o4000 then fail EAGAIN else wait
    setDescription n { d with what := .event 0 }
    return ⟨((List.range 8).map fun i => (value / 256 ^ i % 256).toUInt8).toArray⟩
  | _ => fail EBADF

/-- What a write did to the world outside. -/
inductive Written where
  | inside (count : Nat)
  | outside (stream : Stream) (bytes : ByteArray)

/-- `write`, and `pwrite` where it says at which place. -/
def writeOpen (fd : Int) (bytes : ByteArray) (at_ : Option Nat) : Action Written := do
  let (n, d) ← description fd
  match d.what with
  | .output stream => return .outside stream bytes
  | .inode i =>
    if d.flags % 4 == 0 then fail EBADF
    let node ← inode i
    match node.content with
    | .file old =>
      let start := if hasFlag d.flags 0o2000 then old.size else at_.getD d.offset
      let (read, _, _, made) := node.times
      let now := (← get).now
      setInode i { node with content := .file (putBytes old start bytes), times := (read, now, now, made) }
      if at_.isNone then setDescription n { d with offset := start + bytes.size }
      return .outside (.file d.path) bytes
    | .device .. => return .inside bytes.size
    | _ => fail EINVAL
  | .channel _ (some b) =>
    let readers := (← get).open_.toList.any fun o => o.users > 0 && match o.what with
      | .channel (some r) _ => r == b
      | _ => false
    if !readers then fail EPIPE
    modify fun f => { f with buffers := f.buffers.modify b fun (old, writers) => (old ++ bytes, writers) }
    return .inside bytes.size
  | .event value =>
    if bytes.size < 8 then fail EINVAL
    let more := (List.range 8).foldl (fun n i => n + bytes[i]!.toNat * 256 ^ i) 0
    setDescription n { d with what := .event (value + more) }
    return .inside 8
  | _ => fail EBADF

/-- `lseek`: from the start, from where it is, or from the end. -/
def seek (fd to : Int) (whence : Nat) : Action Nat := do
  let (n, d) ← description fd
  let .inode i := d.what | fail ESPIPE
  let size := match (← inode i).content with
    | .file bytes => bytes.size
    | _ => 0
  let start : Int := match whence with
    | 0 => 0
    | 1 => d.offset
    | _ => size
  if start + to < 0 then fail EINVAL
  setDescription n { d with offset := (start + to).toNat }
  return (start + to).toNat

/-- The names in a directory, each with its number and its kind, for `readdir`. -/
def namesIn (d : Nat) : Action (List (String × Nat × Nat)) := do
  let i ← inode d
  let .directory parent entries isWhole := i.content | fail ENOTDIR
  match isWhole, i.outside, i.listed with
  | false, some path, none => ask (.names d path)
  | _, _, listed =>
    -- What the outside has under each of its names is known one after the other.
    for name in listed.getD [] do let _ ← lookUp d name
    let mut out := [(".", d, 4), ("..", parent, 4)]
    for (name, n) in entries do
      if n ≠ 0 then
        let kind := match (← inode n).content with
          | .file _ => 8
          | .directory .. => 4
          | .link _ => 10
          | .device .. => 2
        out := out ++ [(name, n, kind)]
    return out

/-- A new directory in a place where nothing is. -/
def makeDirectory (path : String) (mode : Nat) : Action Unit := do
  let p ← place (String.ofList (path.toList.reverse.dropWhile (· == '/')).reverse)
  if p.found.isSome then fail EEXIST
  let f ← get
  let n ← newInode { content := .directory p.directory [] true, mode := mode &&& (0o7777 ^^^ (f.umask &&& 0o7777)), links := 2 }
  enter p.directory p.name n

/-- Takes a name away: `unlink`, or `rmdir` for an empty directory. -/
def removeName (path : String) (isDirectory : Bool) : Action Unit := do
  let p ← place path (followsLast := false)
  let some n := p.found | fail ENOENT
  let i ← inode n
  match i.content, isDirectory with
  | .directory .., false => fail EISDIR
  | .directory .., true => if (← namesIn n).length > 2 then fail ENOTEMPTY
  | _, true => fail ENOTDIR
  | _, false => setInode n { i with links := i.links - 1 }
  -- the outside may have it still
  enter p.directory p.name 0

/-! ## What changes files -/

/-- The inode of an open file. -/
def fileOf (fd : Int) : Action Nat := do
  match (← description fd).2.what with
  | .inode n => return n
  | _ => fail EINVAL

/-- Changes an inode, which gets the time of the change. -/
def change (n : Nat) (g : Inode → Inode) : Action Unit := do
  let i ← inode n
  let now := (← get).now
  let i := g i
  let (read, written, _, made) := i.times
  setInode n { i with times := (read, written, now, made) }

/-- `chmod` -/
def setMode (n mode : Nat) : Action Unit := change n fun i => { i with mode := mode &&& 0o7777 }

/-- `chown`; -1 leaves an owner or a group as it is. -/
def setOwner (n : Nat) (user group : Int) : Action Unit :=
  change n fun i => { i with uid := if user < 0 || user == 4294967295 then i.uid else user.toNat, gid := if group < 0 || group == 4294967295 then i.gid else group.toNat }

/-- `utimensat`: when it was read and written; none leaves that as it is. -/
def setTimes (n : Nat) (read written : Option Nat) : Action Unit :=
  change n fun i => { i with times := (read.getD i.times.1, written.getD i.times.2.1, i.times.2.2) }

/-- `truncate`: as many bytes as asked for, with zeros at the end when there were fewer. -/
def truncate (n size : Nat) : Action Unit := do
  let i ← inode n
  let .file bytes := i.content | fail EINVAL
  let now := (← get).now
  let bytes := bytes.extract 0 size
  let (read, _, _, made) := i.times
  setInode n { i with content := .file (bytes ++ ⟨Array.replicate (size - bytes.size) 0⟩), times := (read, now, now, made) }

/-- `link`: another name for a file. -/
def makeName (from_ to : String) : Action Unit := do
  let some n := (← place from_ (followsLast := false)).found | fail ENOENT
  let i ← inode n
  if let .directory .. := i.content then fail EPERM
  let p ← place to (followsLast := false)
  if p.found.isSome then fail EEXIST
  change n fun i => { i with links := i.links + 1 }
  enter p.directory p.name n

/-- `symlink` -/
def makeLink (to path : String) : Action Unit := do
  if to.isEmpty then fail ENOENT
  let p ← place path (followsLast := false)
  if p.found.isSome then fail EEXIST
  enter p.directory p.name (← newInode { content := .link to, mode := 0o777 })

/-- Whether a directory is another one or has it in it. -/
def isIn (fuel : Nat) (d above : Nat) : Action Bool := match fuel with
  | 0 => return false
  | fuel + 1 => do
    if d == above then return true
    if d == 1 then return false
    match (← inode d).content with
    | .directory parent .. => isIn fuel parent above
    | _ => return false

/-- `rename`: what stands under the new name before is gone. -/
def rename (from_ to : String) : Action Unit := do
  let p ← place from_ (followsLast := false)
  let some n := p.found | fail ENOENT
  let q ← place to (followsLast := false)
  if q.found == some n then return
  let isDirectory (i : Inode) : Bool := match i.content with
    | .directory .. => true
    | _ => false
  let i ← inode n
  if isDirectory i && (← isIn 4096 q.directory n) then fail EINVAL
  if let some old := q.found then
    let o ← inode old
    match isDirectory i, isDirectory o with
    | true, false => fail ENOTDIR
    | false, true => fail EISDIR
    | true, true => if (← namesIn old).length > 2 then fail ENOTEMPTY
    | false, false => setInode old { o with links := o.links - 1 }
  enter p.directory p.name 0
  enter q.directory q.name n
  if let .directory _ entries isWhole := i.content then setInode n { i with content := .directory q.directory entries isWhole }

/-! ## Waiting for descriptors -/

/-- What is ready on a descriptor: 1 for something to read, 4 for room to write, 16 when the other end is gone. -/
def ready (f : Files) (d : Description) : Nat :=
  match d.what with
  | .inode _ | .output _ => 5
  | .input bytes isOver => if bytes.isEmpty && !isOver then 0 else 1
  | .event count => 4 + (if count > 0 then 1 else 0)
  | .channel reads writes =>
    let read := match reads.bind fun b => f.buffers[b]? with
      | some (bytes, writers) => (if bytes.isEmpty then 0 else 1) + (if writers == 0 then 16 else 0)
      | none => 0
    read + (if writes.isSome then 4 else 0)
  | .epoll _ => 0

/-- `epoll_ctl`: 1 adds, 2 takes away, 3 changes. -/
def control (epoll : Int) (operation : Nat) (fd : Int) (events data : Nat) : Action Unit := do
  let (n, d) ← description epoll
  let .epoll watched := d.what | fail EINVAL
  let (_, other) ← description fd
  if let .inode _ := other.what then fail 1
  let isThere := (watched.lookup fd.toNat).isSome
  let rest := watched.filter (·.1 ≠ fd.toNat)
  match operation, isThere with
  | 1, false => setDescription n { d with what := .epoll (watched ++ [(fd.toNat, events, data)]) }
  | 1, true => fail EEXIST
  | 3, true => setDescription n { d with what := .epoll (rest ++ [(fd.toNat, events, data)]) }
  | 2, true => setDescription n { d with what := .epoll rest }
  | _, _ => fail ENOENT

/-- What is ready of all that an epoll watches: the events, and the number that comes with them. -/
def readyOf (epoll : Int) (most : Nat) : Action (List (Nat × Nat)) := do
  let (_, d) ← description epoll
  let .epoll watched := d.what | fail EINVAL
  let f ← get
  let all := watched.filterMap fun (fd, events, data) =>
    match (f.descriptors.lookup fd).bind fun (n, _) => f.open_[n]? with
    | some o =>
      let now := ready f o &&& (events ||| 24)
      if now == 0 then none else some (now, data)
    | none => none
  return all.take most

/-! ## What the outside says -/

/-- Gives a directory a name for the inode `n`. -/
def Inode.withName (i : Inode) (name : String) (n : Nat) : Inode :=
  match i.content with
  | .directory parent entries isWhole => { i with content := .directory parent ((name, n) :: entries) isWhole }
  | _ => i

/-- The files with a working directory that the outside has, and all directories on the way to it. -/
def Files.startIn (f : Files) (path : String) : Files :=
  go f 1 "" (partsOf path)
where
  go (f : Files) (d : Nat) (whole : String) : List String → Files
    | [] => { f with cwd := d }
    | name :: rest =>
      let whole := whole ++ "/" ++ name
      let n := f.inodes.size
      let inodes := f.inodes.modify d (·.withName name n)
      go { f with inodes := inodes.push { content := .directory d [] false, mode := 0o755, outside := some whole } } n whole rest

/-- What a path leads to outside: the text that the runner gives has the kind (`f`, `d`, `l`, `c`), the mode as an octal number, a line end, and then the
bytes of a file or what a link says. For the names of a directory it is all of them, with a zero between two. -/
def Files.learn (f : Files) (asked : Asked) (said : IoResult) : Files :=
  match asked with
  | .entry d name path =>
    let add (n : Nat) (f : Files) : Files := { f with inodes := f.inodes.modify d (·.withName name n) }
    match said with
    | .error _ => add 0 f
    | .ok bytes =>
      let head := (bytes.toList.takeWhile (· ≠ 10)).map fun b => Char.ofNat b.toNat
      let rest := bytes.extract (head.length + 1) bytes.size
      let mode := head.drop 1 |>.foldl (fun n c => n * 8 + (c.toNat - 48)) 0
      let content : Content := match head.head? with
        | some 'd' => .directory d [] false
        | some 'l' => .link (.ofList (rest.toList.map fun b => Char.ofNat b.toNat))
        | some 'c' => .device 1 mode
        | _ => .file rest
      add f.inodes.size { f with inodes := f.inodes.push { content, mode := if head.head? == some 'c' then 0o666 else mode, outside := some path } }
  | .names d _ => match said with
    | .error _ => { f with inodes := f.inodes.modify d fun i => { i with outside := none } }
    | .ok bytes =>
      let all := (String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)).splitOn "\x00"
      { f with inodes := f.inodes.modify d fun i => { i with listed := some (all.filter (· ≠ "")) } }

end NodeHost.Disk
