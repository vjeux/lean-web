import IsoC.Directives
import IsoC.Headers.Own

/-!
# GCC on x86-64 Linux

What GCC 14.4 does with `-std=c23 -pedantic-errors -O0`, on x86-64 Linux with glibc 2.39: each value from the chapter “C Implementation-Defined Behavior” of its manual where that says it, whose sections are named here, and from a run where it
leaves it to the system. The representation of the types is that of the System V ABI for x86-64.
-/

namespace IsoC

namespace Profile

/-- A number that fits into a signed type of some width, as its lowest bits say (GCC, Integers: it is reduced modulo 2^N, and no signal is raised) (C23 6.3.2.3p3). -/
def wrapped (width : Nat) (n : Int) : Int :=
  let rest := n % 2 ^ width
  if 2 ^ (width - 1) ≤ rest then rest - 2 ^ width else rest

/-- GCC, Characters. Everything is UTF-8, and wide characters are those of Unicode by their numbers. -/
def gccCharacters : CharacterProfile where
  ofSource bytes := (String.fromUTF8? ⟨bytes.toArray⟩).map (·.toList)
  literal c := (String.singleton c).toUTF8.toList
  wide c := [c.toNat]
  -- Each of them takes the place of 8 bits, and the last four are left.
  several all := wrapped 32 ((all.foldl (fun n c => 256 * n + c) 0 : Nat) : Int)
  -- The last one.
  severalWide all := all.getLastD 0
  longest := 16
  -- From a run: a directive can't have a vertical tab in it.
  keepsWhiteSpace := true

/-- GCC, its pages on integers and on bit-fields; the ABI for `_BitInt`. -/
def gccIntegers : IntegerProfile where
  mostBits := 65535
  overflowed width n := some (wrapped width n)
  -- As if there were infinitely many bits with the sign.
  shiftedRight n k := n >>> k
  -- The first of these types that has all values.
  ofEnumeration values :=
    let least := values.foldl min 0
    let greatest := values.foldl max 0
    if 0 ≤ least then (if greatest < 2 ^ 32 then .unsignedInt else .unsignedLong)
    else if -(2 ^ 31) ≤ least && greatest < 2 ^ 31 then .int else .long
  bitPreciseLayout width :=
    if width ≤ 8 then (1, 1) else if width ≤ 16 then (2, 2) else if width ≤ 32 then (4, 4) else if width ≤ 64 then (8, 8) else ((width + 63) / 64 * 8, 8)

/-- GCC, Floating Point. -/
def gccFloating : FloatingProfile where
  longDouble := .extended80
  hasDecimal := true
  interchange := [16, 32, 64, 128]
  extended := [32, 64]
  evaluation := 0
  decimalEvaluation := 2
  isNanNegative := true
  contracts := false
  isContractOn := false
  isAccessOn := false
  -- From a run on a processor that has it.
  fast := ["FMA", "FMAF"]

def gccStorage : StorageProfile where
  -- GCC, its page on bit-fields: every integer type.
  ofBitField _ := true
  -- One whose size is a power of two up to 16 is aligned to it (from a run).
  atomic own := if [1, 2, 4, 8, 16].contains own.1 then (own.1, max own.1 own.2) else own

/-- The macros by which a program knows the system. Those that say that it is GCC are left out, since a program that finds them counts on what GCC has beyond the standard. -/
def linuxMacros : List (String × String) :=
  ["__x86_64__", "__x86_64", "__amd64__", "__amd64", "__linux__", "__linux", "__gnu_linux__", "__unix__", "__unix", "__ELF__", "__LP64__", "_LP64"].map (·, "1")

def gccTranslation : TranslationProfile where
  -- GCC, Preprocessing Directives. Our own headers have names that no file has.
  findHeader name := ["<" ++ name ++ ">"]
  findFile from_ name :=
    if name.startsWith "/" then [name]
    else
      let folder := "/".intercalate ((from_.splitOn "/").dropLast)
      [if folder = "" then name else folder ++ "/" ++ name]
  depth := 200
  macros := linuxMacros
  -- From runs: the strings can have any qualifiers, and so can the pointers to them; a third parameter of the same kind has the environment; there can be the first one alone, and no result.
  startsWith tags result all :=
    let isStrings (type : Ty) : Bool := match type.unqualified with
      | .pointer inner => match inner.unqualified with
        | .pointer to => to.unqualified = .char
        | _ => false
      | _ => false
    (result.isVoid || tags.compatible result .int) && match all with
    | count :: more => tags.compatibleUnqualified count .int && more.length ≤ 2 && more.all isStrings
    | [] => true
  -- The GNU C Library, Feature Test Macros.
  definable := ["_ISOC99_SOURCE", "_ISOC11_SOURCE", "_ISOC23_SOURCE", "_POSIX_SOURCE", "_POSIX_C_SOURCE", "_XOPEN_SOURCE", "_XOPEN_SOURCE_EXTENDED", "_LARGEFILE_SOURCE", "_LARGEFILE64_SOURCE", "_FILE_OFFSET_BITS", "_TIME_BITS", "_DEFAULT_SOURCE",
    "_ATFILE_SOURCE", "_GNU_SOURCE", "_FORTIFY_SOURCE", "_REENTRANT", "_THREAD_SAFE", "_DYNAMIC_STACK_SIZE_SOURCE"]

/-- The errors of Linux with their numbers, and glibc's messages for them (from a run). -/
def linuxErrors : List (String × Nat × String) :=
  [
    ("EPERM", 1, "Operation not permitted"), ("ENOENT", 2, "No such file or directory"), ("ESRCH", 3, "No such process"), ("EINTR", 4, "Interrupted system call"), ("EIO", 5, "Input/output error"),
    ("ENXIO", 6, "No such device or address"), ("E2BIG", 7, "Argument list too long"), ("ENOEXEC", 8, "Exec format error"), ("EBADF", 9, "Bad file descriptor"), ("ECHILD", 10, "No child processes"),
    ("EAGAIN", 11, "Resource temporarily unavailable"), ("ENOMEM", 12, "Cannot allocate memory"), ("EACCES", 13, "Permission denied"), ("EFAULT", 14, "Bad address"),
    ("ENOTBLK", 15, "Block device required"), ("EBUSY", 16, "Device or resource busy"), ("EEXIST", 17, "File exists"), ("EXDEV", 18, "Invalid cross-device link"), ("ENODEV", 19, "No such device"),
    ("ENOTDIR", 20, "Not a directory"), ("EISDIR", 21, "Is a directory"), ("EINVAL", 22, "Invalid argument"), ("ENFILE", 23, "Too many open files in system"), ("EMFILE", 24, "Too many open files"),
    ("ENOTTY", 25, "Inappropriate ioctl for device"), ("ETXTBSY", 26, "Text file busy"), ("EFBIG", 27, "File too large"), ("ENOSPC", 28, "No space left on device"), ("ESPIPE", 29, "Illegal seek"),
    ("EROFS", 30, "Read-only file system"), ("EMLINK", 31, "Too many links"), ("EPIPE", 32, "Broken pipe"), ("EDOM", 33, "Numerical argument out of domain"),
    ("ERANGE", 34, "Numerical result out of range"), ("EDEADLK", 35, "Resource deadlock avoided"), ("ENAMETOOLONG", 36, "File name too long"), ("ENOLCK", 37, "No locks available"),
    ("ENOSYS", 38, "Function not implemented"), ("ENOTEMPTY", 39, "Directory not empty"), ("ELOOP", 40, "Too many levels of symbolic links"), ("ENOMSG", 42, "No message of desired type"),
    ("EIDRM", 43, "Identifier removed"), ("ECHRNG", 44, "Channel number out of range"), ("EL2NSYNC", 45, "Level 2 not synchronized"), ("EL3HLT", 46, "Level 3 halted"), ("EL3RST", 47, "Level 3 reset"),
    ("ELNRNG", 48, "Link number out of range"), ("EUNATCH", 49, "Protocol driver not attached"), ("ENOCSI", 50, "No CSI structure available"), ("EL2HLT", 51, "Level 2 halted"),
    ("EBADE", 52, "Invalid exchange"), ("EBADR", 53, "Invalid request descriptor"), ("EXFULL", 54, "Exchange full"), ("ENOANO", 55, "No anode"), ("EBADRQC", 56, "Invalid request code"),
    ("EBADSLT", 57, "Invalid slot"), ("EBFONT", 59, "Bad font file format"), ("ENOSTR", 60, "Device not a stream"), ("ENODATA", 61, "No data available"), ("ETIME", 62, "Timer expired"),
    ("ENOSR", 63, "Out of streams resources"), ("ENONET", 64, "Machine is not on the network"), ("ENOPKG", 65, "Package not installed"), ("EREMOTE", 66, "Object is remote"),
    ("ENOLINK", 67, "Link has been severed"), ("EADV", 68, "Advertise error"), ("ESRMNT", 69, "Srmount error"), ("ECOMM", 70, "Communication error on send"), ("EPROTO", 71, "Protocol error"),
    ("EMULTIHOP", 72, "Multihop attempted"), ("EDOTDOT", 73, "RFS specific error"), ("EBADMSG", 74, "Bad message"), ("EOVERFLOW", 75, "Value too large for defined data type"),
    ("ENOTUNIQ", 76, "Name not unique on network"), ("EBADFD", 77, "File descriptor in bad state"), ("EREMCHG", 78, "Remote address changed"),
    ("ELIBACC", 79, "Can not access a needed shared library"), ("ELIBBAD", 80, "Accessing a corrupted shared library"), ("ELIBSCN", 81, ".lib section in a.out corrupted"),
    ("ELIBMAX", 82, "Attempting to link in too many shared libraries"), ("ELIBEXEC", 83, "Cannot exec a shared library directly"), ("EILSEQ", 84, "Invalid or incomplete multibyte or wide character"),
    ("ERESTART", 85, "Interrupted system call should be restarted"), ("ESTRPIPE", 86, "Streams pipe error"), ("EUSERS", 87, "Too many users"), ("ENOTSOCK", 88, "Socket operation on non-socket"),
    ("EDESTADDRREQ", 89, "Destination address required"), ("EMSGSIZE", 90, "Message too long"), ("EPROTOTYPE", 91, "Protocol wrong type for socket"), ("ENOPROTOOPT", 92, "Protocol not available"),
    ("EPROTONOSUPPORT", 93, "Protocol not supported"), ("ESOCKTNOSUPPORT", 94, "Socket type not supported"), ("EOPNOTSUPP", 95, "Operation not supported"),
    ("EPFNOSUPPORT", 96, "Protocol family not supported"), ("EAFNOSUPPORT", 97, "Address family not supported by protocol"), ("EADDRINUSE", 98, "Address already in use"),
    ("EADDRNOTAVAIL", 99, "Cannot assign requested address"), ("ENETDOWN", 100, "Network is down"), ("ENETUNREACH", 101, "Network is unreachable"),
    ("ENETRESET", 102, "Network dropped connection on reset"), ("ECONNABORTED", 103, "Software caused connection abort"), ("ECONNRESET", 104, "Connection reset by peer"),
    ("ENOBUFS", 105, "No buffer space available"), ("EISCONN", 106, "Transport endpoint is already connected"), ("ENOTCONN", 107, "Transport endpoint is not connected"),
    ("ESHUTDOWN", 108, "Cannot send after transport endpoint shutdown"), ("ETOOMANYREFS", 109, "Too many references: cannot splice"), ("ETIMEDOUT", 110, "Connection timed out"),
    ("ECONNREFUSED", 111, "Connection refused"), ("EHOSTDOWN", 112, "Host is down"), ("EHOSTUNREACH", 113, "No route to host"), ("EALREADY", 114, "Operation already in progress"),
    ("EINPROGRESS", 115, "Operation now in progress"), ("ESTALE", 116, "Stale file handle"), ("EUCLEAN", 117, "Structure needs cleaning"), ("ENOTNAM", 118, "Not a XENIX named type file"),
    ("ENAVAIL", 119, "No XENIX semaphores available"), ("EISNAM", 120, "Is a named type file"), ("EREMOTEIO", 121, "Remote I/O error"), ("EDQUOT", 122, "Disk quota exceeded"),
    ("ENOMEDIUM", 123, "No medium found"), ("EMEDIUMTYPE", 124, "Wrong medium type"), ("ECANCELED", 125, "Operation canceled"), ("ENOKEY", 126, "Required key not available"),
    ("EKEYEXPIRED", 127, "Key has expired"), ("EKEYREVOKED", 128, "Key has been revoked"), ("EKEYREJECTED", 129, "Key was rejected by service"), ("EOWNERDEAD", 130, "Owner died"),
    ("ENOTRECOVERABLE", 131, "State not recoverable"), ("ERFKILL", 132, "Operation not possible due to RF-kill"), ("EHWPOISON", 133, "Memory page has hardware error")
  ]

/-- glibc's `C.UTF-8`, whose classes come from the Unicode Character Database. -/
def cUtf8 : Locale where
  name := "C.UTF-8"
  others := ["C.utf8"]
  longest := 6
  decode := Locale.decodeUtf8
  encode := Locale.encodeUtf8
  isOf kind c :=
    let db := Unicode.reference
    if c < 128 then Locale.basic kind c
    else if 0x110000 ≤ c then false
    else
      let category := db.generalCategory c
      let isControl := [.Cc, .Zl, .Zp].contains category
      let isPrint := !isControl && ![.Cn, .Cs].contains category
      let isSpace := db.isWhiteSpace c && ![0x85, 0xa0, 0x2007, 0x202f].contains c
      let isAlpha := db.isAlphabetic c || category = .Nd
      match kind with
      | "alpha" | "alnum" => isAlpha
      | "blank" => isSpace && category = .Zs
      | "cntrl" => isControl
      | "graph" => isPrint && !isSpace
      | "print" => isPrint
      | "punct" => isPrint && !isSpace && !isAlpha
      | "space" => isSpace
      | "lower" => db.simpleUppercaseMapping c ≠ [c] || (db.isLowercase c && db.simpleLowercaseMapping c = [c])
      | "upper" => db.simpleLowercaseMapping c ≠ [c]
      | _ => false
  toLower c := if c < 0x110000 then (Unicode.reference.simpleLowercaseMapping c).headD c else c
  toUpper c := if c < 0x110000 then (Unicode.reference.simpleUppercaseMapping c).headD c else c
  time := Locale.english

/-- glibc 2.39, each from a run. -/
def glibc : LibraryProfile where
  signals := [("SIGHUP", 1), ("SIGINT", 2), ("SIGQUIT", 3), ("SIGILL", 4), ("SIGTRAP", 5), ("SIGABRT", 6), ("SIGBUS", 7), ("SIGFPE", 8), ("SIGKILL", 9), ("SIGUSR1", 10), ("SIGSEGV", 11), ("SIGUSR2", 12), ("SIGPIPE", 13),
    ("SIGALRM", 14), ("SIGTERM", 15), ("SIGCHLD", 17), ("SIGCONT", 18), ("SIGSTOP", 19), ("SIGTSTP", 20), ("SIGTTIN", 21), ("SIGTTOU", 22), ("SIGURG", 23), ("SIGXCPU", 24), ("SIGXFSZ", 25), ("SIGVTALRM", 26), ("SIGPROF", 27),
    ("SIGWINCH", 28), ("SIGSYS", 31)]
  computational := [4, 8, 11]
  quiet := [17, 18, 23, 28]
  fixed := [9, 19]
  locales := [.c, cUtf8]
  native := "C.UTF-8"
  errors := linuxErrors

/-- GCC 15 on x86-64 Linux with glibc. -/
def gcc : Profile where
  name := "gcc 14.4, x86-64 Linux"
  characters := gccCharacters
  integers := gccIntegers
  floating := gccFloating
  storage := gccStorage
  translation := gccTranslation
  library := glibc

end Profile

/-- Files for a translation, with our headers beside them. -/
def Surroundings.with (profile : Profile) (files : String → Option (List UInt8)) : Surroundings where
  isForeign name := name.startsWith "<" && name.endsWith ">" && (files name).isSome && (Headers.text profile ((name.drop 1).dropEnd 1).toString).isSome
  contents name :=
    match files name with
    | some own => some own
    | none =>
      if name.startsWith "<" && name.endsWith ">" then (Headers.text profile ((name.drop 1).dropEnd 1).toString).map (·.toUTF8.toList) else none

end IsoC
