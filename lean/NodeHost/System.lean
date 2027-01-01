import NodeHost.Memory

/-!
# The system that a process runs on

What the functions of C's library need of Linux. Most is done at once, on what the kernel keeps (`Kernel`). Something that has to wait for another thread or for a time, and something that nobody
knows before the outside is asked, is a question, whose steps are `cpp::system` in the notation: the operation `tries` tries the same again in a step of its own, as often as something has changed.
-/

namespace NodeHost

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Byte Stop State Answer load store alloc missing undefined writeBytes broken limit)

/-- What a thread needs from outside to go on. -/
inductive Need where
  | random
  /-- This time, in nanoseconds, or a later one. -/
  | time (t : Nat)
  | ask (number : Nat) (what : Disk.Asked)
  /-- A file of Node's own JavaScript, by its number among them. -/
  | source (number : Nat) (file : Nat)
  /-- So many whole numbers for something that is measured, such as the memory that V8 has. -/
  | measure (number : Nat) (what : String) (count : Nat)
  /-- Which of these objects and symbols the garbage collector takes. -/
  | garbage (objects : List Ref)
  /-- Something that another thread does. -/
  | others
  /-- The process is over. -/
  | nothing

/-- What came of trying something. -/
inductive Try where
  | done (v : Val)
  /-- It waits for what another thread does, or for a time, at which it is tried again. -/
  | waits (until_ : Option Nat)
  /-- It asks the outside, and goes on with the answer. -/
  | asks (what : Nat → Need) (use : Host.IoResult → M Val)
  /-- It asks for 64 random bits. -/
  | random

def num (n : Int) : Val := .math (.int n)

/-- A text with a character for each byte. -/
def text (s : String) : Val := strOf (s.toList.map (·.toNat))
def textOf : Val → Option String
  | .str s => some (.ofList ((Js.strUnits s).map Char.ofNat))
  | _ => none

/-- Asks for something of the system. -/
def askSystem (what : Name) (args : List Val) : M Val := do ask ⟨n%"cpp::system", [.enum what, ← newList args]⟩

/-- The time in nanoseconds since 1970. Each reading is a little later than the one before. -/
def clock : M Nat := do
  let now := (← kernel).now + 100
  modifyKernel fun k => { k with now }
  return now

/-! ## Files -/

/-- What the outside is asked, as values. -/
def asked : Disk.Asked → List Val
  | .entry d name path => [num d, text path, text name]
  | .names d path => [num d, text path]

def asked? : List Val → Option Disk.Asked
  | [.math (.int d), path] => (textOf path).map (.names d.toNat)
  | [.math (.int d), path, name] => do return .entry d.toNat (← textOf name) (← textOf path)
  | _ => none

/-- A system call on files: what it gives, or the number of an error. What nobody has looked at yet is asked first, and a read waits until there is something. -/
def onFiles {α : Type} (fd : Int) (act : Disk.Action α) : M (Except Nat α) := do
  let k ← kernel
  match act { k.files with now := k.now } with
  | .ok a files =>
    modifyKernel fun k => { k with files }
    return .ok a
  | .error n => return .error n
  | .asks what =>
    let _ ← askSystem n%"learn" (asked what)
    onFiles fd act
  | .waits =>
    let _ ← askSystem n%"readable" [num fd]
    onFiles fd act
partial_fixpoint

/-- An effect on the world outside. -/
def logged (e : Host.Effect) : M Unit := modifyKernel fun k => { k with effects := e :: k.effects }

/-! ## What another thread may have, in the memory of C++

The form of each is this library's own, as it is glibc's own there: a program knows only how many bytes each has, and that one begins as zeros (`PTHREAD_MUTEX_INITIALIZER`). -/

/-- `pthread_mutex_t`: 4 bytes say who has it, one more than the number of the thread, or 0. Whether it was free and is taken now. -/
def takesMutex (mutex : Ptr) : M Bool := do
  if (← load UInt32 mutex) != 0 then return false
  store mutex (UInt32.ofNat ((← inner).thread + 1))
  return true

/-- `pthread_rwlock_t`: how many read, or -1 for one that writes. -/
def takesToRead (lock : Ptr) : M Bool := do
  let n ← load Int32 lock
  if n < 0 then return false
  store lock (n + 1)
  return true
def takesToWrite (lock : Ptr) : M Bool := do
  if (← load Int32 lock) != 0 then return false
  store lock (-1 : Int32)
  return true

/-- `sem_t`: its value. -/
def takesOne (semaphore : Ptr) : M Bool := do
  let n ← load UInt32 semaphore
  if n == 0 then return false
  store semaphore (n - 1)
  return true

/-! ## Trying again -/

/-- What an epoll has ready, as a List of the events and the number for each. -/
def readyIn (epoll : Int) (most : Nat) : M (Option Val) := do
  let k ← kernel
  match Disk.readyOf epoll most k.files with
  | .ok [] _ => return none
  | .ok all _ => return some (← newList (← all.mapM fun (events, data) => newList [num events, num data]))
  | _ => broken "epoll_pwait on what is no epoll"

/-- What is ready of some descriptors, each with the events that are asked for (`poll`): a List of the number of each and its events. -/
def polled : List Val → M (List (Nat × Nat)) := go 0
where
  go (i : Nat) : List Val → M (List (Nat × Nat))
    | fd :: events :: rest => do
      let more ← go (i + 1) rest
      let (.math (.int fd), .math (.int events)) := (fd, events) | return more
      if fd < 0 then return more
      let f := (← kernel).files
      match (f.descriptors.lookup fd.toNat).bind fun (n, _) => f.open_[n]? with
      | none => return (i, 32) :: more
      | some d => let now := Disk.ready f d &&& (events.toNat ||| 24); return if now == 0 then more else (i, now) :: more
    | _ => return []

/-- Tries something of the system. -/
def tries (what : Name) (args : List Val) : M Try := do
  let is (name : Name) : Bool := Nat.beq what name
  let when_ (b : Bool) : Try := if b then .done unused else .waits none
  let untilOf : Val → Option Nat := fun | .math (.int t) => some t.toNat | _ => none
  if is n%"learn" then
    match asked? args with
    | some a => return .asks (fun n => .ask n a) fun r => do
      modifyKernel fun k => { k with files := k.files.learn a r }
      return unused
    | none => broken "a question about files"
  if is n%"random" then return if (← kernel).random.isEmpty then .random else .done unused
  match args with
  | [.math (.int fd)] =>
    if is n%"readable" then
      let f := (← kernel).files
      return when_ (match (f.descriptors.lookup fd.toNat).bind fun (n, _) => f.open_[n]? with
        | some d => Disk.ready f d % 2 == 1 || Disk.ready f d / 16 % 2 == 1
        | none => true)
    if is n%"join" then return when_ (((← kernel).threads[fd.toNat - 1]?).all (·.isOver))
    let p ← toPtr (num fd)
    if is n%"lock" then return when_ (← takesMutex p)
    if is n%"read lock" then return when_ (← takesToRead p)
    if is n%"write lock" then return when_ (← takesToWrite p)
    if is n%"down" then return when_ (← takesOne p)
    broken s!"the system's {Name.toString what}"
  | [.math (.int n), until_] =>
    if is n%"await" then
      let k ← kernel
      if !k.waits.any (Nat.beq ·.2 n.toNat) then return .done (.bool true)
      match untilOf until_ with
      | some t =>
        if k.now < t then return .waits (some t)
        modifyKernel fun k => { k with waits := k.waits.filter fun w => !Nat.beq w.2 n.toNat }
        return .done (.bool false)
      | none => return .waits none
    broken s!"the system's {Name.toString what}"
  | [.math (.int epoll), .math (.int most), until_] =>
    if is n%"ready" then
      match ← readyIn epoll most.toNat with
      | some v => return .done v
      | none => match untilOf until_ with
        | some t => if (← kernel).now < t then return .waits (some t) else return .done (← newList [])
        | none => return .waits none
    broken s!"the system's {Name.toString what}"
  | until_ :: rest =>
    if is n%"poll" then
      let rows ← polled rest
      let now := (← kernel).now
      match rows, untilOf until_ with
      | [], some t => if now < t then return .waits (some t) else return .done (← newList [])
      | [], none => return .waits none
      | rows, _ => return .done (← newList (← rows.mapM fun (i, events) => newList [num i, num events]))
    broken s!"the system's {Name.toString what}"
  | _ => broken s!"the system's {Name.toString what}"

end NodeHost
