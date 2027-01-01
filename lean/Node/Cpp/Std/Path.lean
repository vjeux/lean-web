import Node.Cpp.Std.Text

/-!
# `std::error_code` and `std::filesystem::path`

[syserr], and what [fs.class.path] says of the names of files; what asks the system for a file isn't here. A path is its text, and Linux has no root name ([fs.path.generic] leaves that to
the system), so the only separator is `/`. In memory it is a string, with 8 bytes behind it as in GNU's library.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.ErrorCode

/-! ## Numbers of errors: 16 bytes, the number and which category it is of -/

/-- `system_category()`: [syserr.errcat.objects]: an object that is only told from another one. -/
def system : M Ptr := pure (.address 2)
/-- `generic_category()` -/
def generic : M Ptr := pure (.address 3)

def set (this : Ptr) (n : Int32) (category : Ptr) : M Unit := do
  store this n
  store (this +ₚ 8) category

/-- `error_code::error_code()`: [syserr.errcode.constructors] -/
def empty (this : Ptr) : M Unit := do set this 0 (← system)
/-- `error_code::error_code(int, const error_category &)`, `error_condition::error_condition(int, const error_category &)` -/
def ofNumber (this : Ptr) (n : Int32) (category : Ptr) : M Unit := set this n category
/-- `error_code::error_code(const error_code &)`, `error_code::error_code(error_code &&)`, `error_condition::error_condition(const error_condition &)` -/
def ofOther (this other : Ptr) : M Unit := copy 16 this other
/-- `error_condition::error_condition(Ep)`, `error_code::error_code(Ep)`: [syserr.errcondition.constructors]: of an `errc`, whose category is the generic one. -/
def ofErrc (this : Ptr) (n : Int32) : M Unit := do set this n (← generic)
/-- `error_code::operator=(const error_code &)`, `error_code::operator=(error_code &&)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 16 this other
  return this
/-- `error_code::~error_code()`, `error_condition::~error_condition()` -/
def finish (_this : Ptr) : M Unit := pure ()
/-- `error_code::assign(int, const error_category &)`: [syserr.errcode.modifiers] -/
def assignNumber (this : Ptr) (n : Int32) (category : Ptr) : M Unit := set this n category
/-- `error_code::clear()` -/
def clear (this : Ptr) : M Unit := empty this
/-- `error_code::value()`, `error_condition::value()`: [syserr.errcode.observers] -/
def value (this : Ptr) : M Int32 := load Int32 this
/-- `error_code::category()`, `error_condition::category()` -/
def category (this : Ptr) : M Ptr := load Ptr (this +ₚ 8)
/-- `error_code::message()`: [syserr.errcode.observers]: what the category says of the number. Of the two that there are here, both say what `strerror` does, as GNU's library has it ([syserr.errcat.objects] leaves that open). -/
def message (strerror : (n : Int32) → M Ptr) (result this : Ptr) : M Unit := do Text.ofView 1 result (← View.ofText 1 (← strerror (← value this)))
/-- `error_code::operator bool()`, `error_condition::operator bool()` -/
def isThere (this : Ptr) : M Bool := return (← value this) != 0
/-- `make_error_code(errc)`: [syserr.errcode.nonmembers] -/
def ofErrcInto (result : Ptr) (n : Int32) : M Unit := ofErrc result n

/-- The numbers of errors that are none of POSIX's among those of Linux (`errno(3)`), up to the last one. -/
def isPosix (n : Int32) : Bool := decide (0 ≤ n ∧ n ≤ 133)

/-- `operator==(const error_code &, const error_condition &)`: [syserr.compare], with [syserr.errcat.nonvirtuals]: the category of the first one says which condition its number is: a number
of POSIX is one of the generic category. Or the category of the second one says that it is a code of its own with that number. -/
def isCondition (code condition : Ptr) : M Bool := do
  let (n, c) := (← value code, ← category code)
  let (m, d) := (← value condition, ← category condition)
  let (own, common) := (← system, ← generic)
  let of := if c = own ∧ isPosix n then common else c
  return (of == d && n == m) || (c == d && n == m)
/-- `operator==(const error_code &, const error_code &)` -/
def equal (a b : Ptr) : M Bool := return (← value a) == (← value b) && (← category a) == (← category b)

/-- `sizeof(error_code)`, `sizeof(error_condition)` -/
def size_of : Nat := 16

end Node.Cpp.Std.ErrorCode

namespace Node.Cpp.Std.PathOf

/-- `sizeof(filesystem::path)` -/
def size_of : Nat := 40

/-! ## What a text is as a path ([fs.path.generic]) -/

abbrev Bytes := List UInt8

/-- A path as its elements: whether it begins at the root, its names, and whether separators stand behind the last name ([fs.path.itr]). -/
structure Names where
  isRooted : Bool
  names : List Bytes
  hasEnd : Bool
deriving BEq

/-- How many separators are the root. The draft takes several of them for one; GNU's library keeps the text of a path that has nothing else (Node's `DIFFERENCES.md`). -/
def root (path : Bytes) : Bytes := if path.all (· == 47) then path else path.take 1

/-- The texts between separators, without empty ones. -/
def split : Bytes → (one : Bytes) → List Bytes
  | [], one => if one.isEmpty then [] else [one.reverse]
  | b :: rest, one => if b == 47 then (if one.isEmpty then split rest [] else one.reverse :: split rest []) else split rest (b :: one)

def names (path : Bytes) : Names :=
  let all := split path []
  ⟨path.head? == some 47, all, !all.isEmpty && path.getLast? == some 47⟩

/-- The elements one after the other: the root, the names, and an empty one when separators stand at the end. -/
def elements (path : Bytes) : List Bytes :=
  let n := names path
  (if n.isRooted then [root path] else []) ++ n.names ++ if n.hasEnd then [[]] else []

/-- The last name, or nothing when a path ends in a separator ([fs.path.decompose]). -/
def filename (path : Bytes) : Bytes := (path.reverse.takeWhile (· != 47)).reverse

/-- [fs.path.decompose]: a path without its last element, and without the separators before that; of one that has nothing but the root, itself. -/
def parent (path : Bytes) : Bytes :=
  if (names path).names.isEmpty then path else
  let before := path.take (path.length - (filename path).length)
  let cut := (before.reverse.dropWhile (· == 47)).reverse
  if cut.isEmpty then before.take 1 else cut

/-- How many bytes at the end are the extension: from the last period on, when something is before it and the name isn't `..` ([fs.path.decompose]). -/
def extension (path : Bytes) : Bytes :=
  let name := filename path
  if name == [46] || name == [46, 46] then [] else
  match name.reverse.span (· != 46) with
  | (_, []) => []
  | (behind, _ :: before) => if before.isEmpty then [] else 46 :: behind.reverse

/-- [fs.path.append]: one path behind another one: the second one alone when it begins at the root, and else with a separator between when the first one ends in a name. -/
def append (p q : Bytes) : Bytes :=
  if q.head? == some 47 then q else if (filename p).isEmpty then p ++ q else p ++ 47 :: q

/-- [fs.path.generic], *normalization*. -/
def normal (path : Bytes) : Bytes :=
  let n := names path
  if n.names.isEmpty then path else
  let dots : Bytes := [46, 46]
  -- Whether a separator stands behind the last name, also when that was a dot or two that have gone.
  let (kept, hasEnd) := (n.names.zipIdx).foldl (fun (kept, _) (name, i) =>
    let isBetween := decide (i + 1 < n.names.length) || n.hasEnd
    if name == [46] then (kept, !kept.isEmpty)
    else if name == dots then match kept with
      | last :: rest => if last == dots then (dots :: kept, isBetween) else (rest, !rest.isEmpty)
      | [] => if n.isRooted then ([], false) else ([dots], isBetween)
    else (name :: kept, isBetween)) (([] : List Bytes), false)
  let hasEnd := hasEnd && kept.head? != some dots && !kept.isEmpty
  let body := (kept.reverse.intersperse [47]).flatten
  let all := (if n.isRooted then [47] else []) ++ body ++ if hasEnd then [47] else []
  if all.isEmpty then [46] else all

/-- [fs.path.gen], `lexically_relative`. -/
def relative (path base : Bytes) : Bytes :=
  let (n, m) := (names path, names base)
  if n.isRooted != m.isRooted then [] else
  -- One root is as the other, however many separators it's written with ([fs.path.compare]).
  let plain := fun (p : Bytes) (n : Names) => if n.isRooted then [47] :: (elements p).drop 1 else elements p
  let (a, b) := skip (plain path n) (plain base m)
  if a.isEmpty && b.isEmpty then [46] else
  let count : Int := b.foldl (fun k x => if x == [46, 46] then k - 1 else if x.isEmpty || x == [46] then k else k + 1) 0
  if count < 0 then [] else
  if count = 0 && (a.isEmpty || a.head? == some []) then [46] else
  a.foldl append ((List.replicate count.toNat [46, 46]).foldl append [])
where
  skip : List Bytes → List Bytes → List Bytes × List Bytes
    | x :: a, y :: b => if x == y then skip a b else (x :: a, y :: b)
    | a, b => (a, b)

/-- [fs.path.compare]: first by the root, then name by name. -/
def compare (p q : Bytes) : Int :=
  let (n, m) := (names p, names q)
  if !n.isRooted && m.isRooted then -1 else if n.isRooted && !m.isRooted then 1 else
  go (n.names ++ if n.hasEnd then [[]] else []) (m.names ++ if m.hasEnd then [[]] else [])
where
  go : List Bytes → List Bytes → Int
    | [], [] => 0
    | [], _ => -1
    | _, [] => 1
    | x :: a, y :: b => match View.order (x.map (·.toNat)) (y.map (·.toNat)) with
      | 0 => go a b
      | k => k

/-! ## The members -/

def read (this : Ptr) : M Bytes := do
  let v ← Text.view this
  Library.bytesFrom v.data v.size
/-- A path from its text, where nothing is yet. -/
def make (this : Ptr) (path : Bytes) : M Unit := do
  let p ← allocWith (path.map Byte.number).toArray
  Text.ofView 1 this ⟨p, path.length⟩
  free p
/-- A path gets another text. -/
def put (this : Ptr) (path : Bytes) : M Ptr := do
  let p ← allocWith (path.map Byte.number).toArray
  Text.assign 1 this ⟨p, path.length⟩
  free p
  return this

/-- `filesystem::path::path()`: [fs.path.construct] -/
def empty (this : Ptr) : M Unit := Text.begin 1 this
/-- `filesystem::path::path(const path &)` -/
def ofPath (this other : Ptr) : M Unit := do Text.ofView 1 this (← Text.view other)
/-- `filesystem::path::path(path &&)`: the other one is empty then. -/
def ofMoved (this other : Ptr) : M Unit := Text.ofMoved 1 this other
/-- `filesystem::path::path(string_type &&, format)` -/
def ofMovedText (this other : Ptr) (_format : UInt8) : M Unit := Text.ofMoved 1 this other
/-- `filesystem::path::path(const Source &, format)`: [fs.path.construct]: the text of a string, of a view, or up to a zero. -/
def ofSource (source : (p : Ptr) → M View) (this from_ : Ptr) (_format : UInt8) : M Unit := do Text.ofView 1 this (← source from_)
/-- `filesystem::path::~path()` -/
def finish (this : Ptr) : M Unit := Text.finish this
/-- `filesystem::path::operator=(const path &)`: [fs.path.assign] -/
def assign (this other : Ptr) : M Ptr := do
  Text.assignCopy 1 this other
  return this
/-- `filesystem::path::operator=(path &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  Text.assignMoved 1 this other
  return this

/-- `filesystem::path::native()`: [fs.path.native.obs] -/
def native (this : Ptr) : M Ptr := pure this
/-- `filesystem::path::c_str()` -/
def c_str (this : Ptr) : M Ptr := Text.data this
/-- `filesystem::path::string()`, `filesystem::path::u8string()`, `filesystem::path::operator string_type()` -/
def string (result this : Ptr) : M Unit := do Text.ofView 1 result (← Text.view this)
/-- `filesystem::path::generic_string()`: [fs.path.generic.obs]: with one separator for several, as GNU's library has it. -/
def genericString (result this : Ptr) : M Unit := do
  let n := names (← read this)
  make result ((if n.isRooted then [47] else []) ++ (n.names.intersperse [47]).flatten ++ if n.hasEnd then [47] else [])
/-- `filesystem::path::empty()`: [fs.path.query] -/
def isEmpty (this : Ptr) : M Bool := return (← Text.size this) == 0
/-- `filesystem::path::is_absolute()`, `filesystem::path::has_root_directory()`, `filesystem::path::has_root_path()` -/
def isAbsolute (this : Ptr) : M Bool := return (names (← read this)).isRooted
/-- `filesystem::path::has_relative_path()` -/
def hasNames (this : Ptr) : M Bool := return !(names (← read this)).names.isEmpty
/-- `filesystem::path::has_filename()` -/
def hasFilename (this : Ptr) : M Bool := return !(filename (← read this)).isEmpty
/-- `filesystem::path::has_parent_path()` -/
def hasParent (this : Ptr) : M Bool := return !(parent (← read this)).isEmpty
/-- `filesystem::path::filename()`: [fs.path.decompose] -/
def filename_ (result this : Ptr) : M Unit := do make result (filename (← read this))
/-- `filesystem::path::parent_path()` -/
def parentPath (result this : Ptr) : M Unit := do make result (parent (← read this))
/-- `filesystem::path::extension()` -/
def extension_ (result this : Ptr) : M Unit := do make result (extension (← read this))
/-- `filesystem::path::stem()` -/
def stem (result this : Ptr) : M Unit := do
  let p ← read this
  make result ((filename p).take ((filename p).length - (extension p).length))
/-- `filesystem::path::root_path()`, `filesystem::path::root_directory()` -/
def rootPath (result this : Ptr) : M Unit := do make result (if (names (← read this)).isRooted then [47] else [])
/-- `filesystem::path::root_name()` -/
def rootName (result _this : Ptr) : M Unit := make result []

/-- `filesystem::path::operator/=(const path &)`: [fs.path.append] -/
def appendPath (this other : Ptr) : M Ptr := do put this (append (← read this) (← read other))
/-- `filesystem::path::operator/=(const Source &)`, `filesystem::path::append(const Source &)` -/
def appendSource (source : (p : Ptr) → M View) (this from_ : Ptr) : M Ptr := do
  let v ← source from_
  put this (append (← read this) (← Library.bytesFrom v.data v.size))
/-- `filesystem::path::operator/(const path &, const path &)`, `filesystem::operator/(const path &, const path &)`: [fs.path.nonmember] -/
def joined (result a b : Ptr) : M Unit := do make result (append (← read a) (← read b))
/-- `filesystem::path::replace_extension(const path &)`: [fs.path.modifiers] -/
def replaceExtension (this other : Ptr) : M Ptr := do
  let (p, q) := (← read this, ← read other)
  let cut := p.take (p.length - (extension p).length)
  put this (cut ++ (if q.isEmpty || q.head? == some 46 then [] else [46]) ++ q)
/-- `filesystem::path::lexically_normal()`: [fs.path.gen] -/
def lexicallyNormal (result this : Ptr) : M Unit := do make result (normal (← read this))
/-- `filesystem::path::lexically_relative(const path &)` -/
def lexicallyRelative (result this base : Ptr) : M Unit := do make result (relative (← read this) (← read base))
/-- `filesystem::path::compare(const path &)`: [fs.path.compare] -/
def compare_ (this other : Ptr) : M Int32 := return Int32.ofInt (compare (← read this) (← read other))
/-- `filesystem::path::operator==(const path &, const path &)`, `filesystem::operator==(const path &, const path &)`: [fs.path.nonmember] -/
def equal (a b : Ptr) : M Bool := return compare (← read a) (← read b) == 0

/-! ## Its iterator ([fs.path.itr])

In 24 bytes: where the path is, the number of the element, and a path with that element, which the iterator has for itself; null behind the last one. -/

/-- An iterator to an element, where nothing is yet. -/
def leadTo (iterator path : Ptr) (i : Nat) : M Unit := do
  let all := elements (← read path)
  store iterator path
  store (iterator +ₚ 8) (toSize (min i all.length))
  match all[i]? with
  | some x => do
    let p ← alloc size_of
    make p x
    store (iterator +ₚ 16) p
  | none => store (iterator +ₚ 16) Ptr.null
def leave (iterator : Ptr) : M Unit := do
  let p ← load Ptr (iterator +ₚ 16)
  if p ≠ .null then
    Text.finish p
    free p

/-- `filesystem::path::begin()` -/
def begin (result this : Ptr) : M Unit := leadTo result this 0
/-- `filesystem::path::end()` -/
def end_ (result this : Ptr) : M Unit := do leadTo result this (elements (← read this)).length
/-- `filesystem::path::iterator::iterator(const iterator &)`, `filesystem::path::iterator::iterator(iterator &&)` -/
def ofIterator (this other : Ptr) : M Unit := do leadTo this (← load Ptr other) (← load UInt64 (other +ₚ 8)).toNat
/-- `filesystem::path::iterator::~iterator()` -/
def finishIterator (this : Ptr) : M Unit := leave this
/-- `filesystem::path::iterator::operator->()` -/
def value (this : Ptr) : M Ptr := do
  let p ← load Ptr (this +ₚ 16)
  if p = .null then undefined "the element behind all of a path"
  return p
/-- `filesystem::path::iterator::operator*()`: a path of its own, or the one that the iterator has. -/
def element (result this : Ptr) : M Unit := do ofPath result (← value this)
/-- `filesystem::path::iterator::operator*()` -/
def elementAt (this : Ptr) : M Ptr := value this
/-- `filesystem::path::iterator::operator++()` -/
def next (this : Ptr) : M Ptr := do
  let (path, i) := (← load Ptr this, (← load UInt64 (this +ₚ 8)).toNat)
  leave this
  leadTo this path (i + 1)
  return this
/-- `filesystem::operator==(const path::iterator &, const path::iterator &)`, `filesystem::path::iterator::operator==(const iterator &, const iterator &)` -/
def equalIterators (a b : Ptr) : M Bool := return (← load Ptr a) == (← load Ptr b) && (← load UInt64 (a +ₚ 8)) == (← load UInt64 (b +ₚ 8))
/-- `filesystem::operator!=(const path::iterator &, const path::iterator &)` -/
def differIterators (a b : Ptr) : M Bool := return !(← equalIterators a b)

/-- `sizeof(filesystem::path::iterator)` -/
def size_of_iterator : Nat := 24

/-! ## What a file is ([fs.class.file.status]): 8 bytes, its kind and its permissions -/

/-- `filesystem::file_status::file_status(file_type, perms)` -/
def ofStatus (this : Ptr) (type : Int8) (perms : UInt32) : M Unit := do
  store this type
  store (this +ₚ 4) perms
/-- `filesystem::file_status::type()` -/
def type (this : Ptr) : M Int8 := load Int8 this
/-- `filesystem::file_status::permissions()` -/
def permissions (this : Ptr) : M UInt32 := load UInt32 (this +ₚ 4)
/-- `filesystem::file_status::~file_status()` -/
def finishStatus (_this : Ptr) : M Unit := pure ()

/-! ## An entry of a directory ([fs.class.directory.entry]): its path

The draft lets a library keep what it knows of a file there, and this one doesn't: each question is asked of the system, by the function that is given (`__status` or `__symlink_status`). -/

/-- `sizeof(filesystem::directory_entry)` -/
def size_of_entry : Nat := 40

/-- `filesystem::directory_entry::path()`, `filesystem::directory_entry::operator const path &()`: [fs.dir.entry.obs] -/
def pathOfEntry (this : Ptr) : M Ptr := pure this
/-- `filesystem::directory_entry::~directory_entry()` -/
def finishEntry (this : Ptr) : M Unit := finish this
/-- `filesystem::directory_entry::status(error_code &)` -/
def statusOfEntry (status : (result path error : Ptr) → M Unit) (result this error : Ptr) : M Unit := status result this error

/-- What `status` says of an entry. -/
def kindOfEntry (status : (result path error : Ptr) → M Unit) (this error : Ptr) : M Int8 := do
  let s ← alloc 8
  status s this error
  let kind ← type s
  free s
  return kind
/-- `filesystem::directory_entry::is_regular_file(error_code &)` -/
def isRegularFile (status : (result path error : Ptr) → M Unit) (this error : Ptr) : M Bool := return (← kindOfEntry status this error) == 1
/-- `filesystem::directory_entry::is_directory(error_code &)` -/
def isDirectory (status : (result path error : Ptr) → M Unit) (this error : Ptr) : M Bool := return (← kindOfEntry status this error) == 2
/-- `filesystem::directory_entry::is_symlink(error_code &)` -/
def isSymlink (symlink_status : (result path error : Ptr) → M Unit) (this error : Ptr) : M Bool := return (← kindOfEntry symlink_status this error) == 3
/-- `filesystem::directory_entry::is_fifo(error_code &)` -/
def isFifo (status : (result path error : Ptr) → M Unit) (this error : Ptr) : M Bool := return (← kindOfEntry status this error) == 6
/-- `filesystem::directory_entry::is_socket(error_code &)` -/
def isSocket (status : (result path error : Ptr) → M Unit) (this error : Ptr) : M Bool := return (← kindOfEntry status this error) == 7

end Node.Cpp.Std.PathOf
