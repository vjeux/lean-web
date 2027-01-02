import Compression.Crc32
import Compression.Deflate.Laws
import Compression.Files
import Compression.Gen.Gzip.Format

/-!
# gzip (RFC 1952)

"The purpose of this specification is to define a lossless compressed data format that: Is independent of CPU type, operating
system, file system, and character set, and hence can be used for interchange; Can compress or decompress a data stream (as
opposed to a randomly accessible file) to produce another data stream, using only an a priori bounded amount of intermediate
storage, and hence can be used in data communications or similar structures such as Unix filters;" "Is compatible with the file
format produced by the current widely used gzip utility, in that conforming decompressors will be able to read data produced by
the existing gzip compressor" (§1.1). "The specification specifies a compression method and a file format (the latter assuming
only that a file can store a sequence of arbitrary bytes). It does not specify any particular interface to a file system or
anything about character sets or encodings (except for file names and comments, which are optional)" (§1.3). "A gzip file consists
of a series of "members" (compressed data sets)" (§2.2). A member is a DEFLATE stream between a header and the CRC-32 and the size
of what it decodes to. "Unless otherwise indicated below, a compliant decompressor must be able to accept and decompress any file
that conforms to all the specifications presented here" (§1.4).

What the text says to compressors is in `Compression.Deflate.Wrapped` (§1.4, §2.3.1.2). "The material in the appendices is not part of the
specification per se and is not relevant to compliance" (§1.4), and nor is §7, about the program gzip. -/

namespace Compression.Gzip

/-- What makes a member malformed. -/
inductive Error where
  /-- "These have the fixed values ID1 = 31 (0x1f, \037), ID2 = 139 (0x8b, \213), to identify the file as being in gzip format"
  (§2.3.1). -/
  | identification
  /-- "CM (Compression Method) This identifies the compression method used in the file." "CM = 8 denotes the "deflate" compression
  method, which is the one customarily used by gzip and which is documented elsewhere" (§2.3.1), and no other one is defined. -/
  | method
  /-- "A compliant decompressor must give an error indication if any reserved bit is non-zero, since such a bit could indicate the
  presence of a new field that would cause subsequent data to be interpreted incorrectly" (§2.3.1.2). -/
  | reservedFlags
  /-- CRC16 is another number: "The CRC16 consists of the two least significant bytes of the CRC32 for all bytes of the gzip
  header up to and not including the CRC16. [The FHCRC bit was never set by versions of gzip up to 1.2.4, even though it was
  documented with a different meaning in gzip 1.2.4.]" (§2.3.1) -/
  | headerCheck
  /-- An error of the compressed data, "the "deflate" compression method" (§2.3.1). -/
  | deflate (e : Deflate.Error)
  /-- CRC32 is another number: "CRC32 (CRC-32) This contains a Cyclic Redundancy Check value of the uncompressed data computed
  according to CRC-32 algorithm used in the ISO 3309 standard and in section 8.1.1.6.2 of ITU-T recommendation V.42" (§2.3.1). -/
  | dataCheck
  /-- ISIZE is another number: "ISIZE (Input SIZE) This contains the size of the original (uncompressed) input data modulo 2^32"
  (§2.3.1). -/
  | lengthCheck
deriving Repr, DecidableEq

/-- What the header of a member says (§2.3.1), as far as it is read. Decoding needs little of it: "a decompressor may ignore FTEXT
and OS and always produce binary output, and still be compliant" (§2.3.1.2). -/
structure Header where
  /-- FLG. -/
  flags : Nat
  /-- "MTIME (Modification TIME) This gives the most recent modification time of the original file being compressed. The time is
  in Unix format, i.e., seconds since 00:00:00 GMT, Jan. 1, 1970. (Note that this may cause problems for MS-DOS and other systems
  that use local rather than Universal time.) If the compressed data did not come from a file, MTIME is set to the time at which
  compression started. MTIME = 0 means no time stamp is available." -/
  time : Nat
  /-- "XFL (eXtra FLags) These flags are available for use by specific compression methods. The "deflate" method (CM = 8) sets
  these flags as follows:" `Header.isSmallest` and `Header.isFastest` say which. -/
  extraFlags : Nat
  /-- "OS (Operating System) This identifies the type of file system on which compression took place. This may be useful in
  determining end-of-line convention for text files" `Gen.Gzip.systems` has the names of the numbers. -/
  system : Nat
  /-- The bytes of the extra field, the original file name and the file comment, without the zero bytes that end the last two. -/
  extra : ByteArray := .empty
  name : ByteArray := .empty
  comment : ByteArray := .empty
  /-- The CRC-32 "for all bytes of the gzip header" so far. -/
  crc : UInt32 := 0
deriving DecidableEq

/-- Where in a member a decoder is. The states after the header keep it, for those who want to know what it says. -/
inductive State where
  | header
  /-- At XLEN. -/
  | extraLength (h : Header)
  /-- In the extra field, with one byte left and `more` after it. -/
  | extra (h : Header) (more : Nat)
  /-- In the original file name. -/
  | name (h : Header)
  /-- In the file comment. -/
  | comment (h : Header)
  /-- At CRC16. -/
  | headerCheck (h : Header)
  /-- In the compressed blocks. -/
  | body (h : Header) (s : Deflate.State)
  /-- At CRC32 and ISIZE. -/
  | trailer (h : Header)
deriving DecidableEq

/-- What of a member is examined that decoding does not need: a "compliant decompressor must check ID1, ID2, and CM, and provide an error
indication if any of these have incorrect values" (§2.3.1.2), and here is the rest. -/
structure Checks where
  /-- Whether a reserved bit of FLG is an error: "Reserved FLG bits must be zero" (§2.3.1). -/
  reserved : Bool := true
  /-- Whether CRC16 is compared with the header. -/
  header : Bool := true
  /-- Whether CRC32 and ISIZE are compared with the output. -/
  trailer : Bool := true
deriving Repr, DecidableEq

/-! ## The header (§2.3) -/

/-- The header with `count` more bytes, whose number is `value`. -/
def Header.with (h : Header) : (count value : Nat) → Header
  | 0, _ => h
  | count + 1, value => Header.with { h with crc := Crc32.update h.crc ⟨#[value.toUInt8]⟩ } count (value / 256)

/-- The state after the file comment, if there is one. "If FHCRC is set, a CRC16 for the gzip header is present, immediately
before the compressed data." -/
def afterComment (h : Header) : State := if Gen.Gzip.FHCRC.of h.flags = 1 then .headerCheck h else .body h .header
/-- The state after the original file name, if there is one. "If FCOMMENT is set, a zero-terminated file comment is present." -/
def afterName (h : Header) : State := if Gen.Gzip.FCOMMENT.of h.flags = 1 then .comment h else afterComment h
/-- The state after the extra field, if there is one. "If FNAME is set, an original file name is present, terminated by a zero
byte." -/
def afterExtra (h : Header) : State := if Gen.Gzip.FNAME.of h.flags = 1 then .name h else afterName h

/-- The part of the header that every member has: "ID1 = 31 (0x1f, \037), ID2 = 139 (0x8b, \213)", CM, FLG, MTIME, XFL and OS. "A
compliant decompressor must check ID1, ID2, and CM, and provide an error indication if any of these have incorrect values. It must
examine FEXTRA/XLEN, FNAME, FCOMMENT and FHCRC at least so it can skip over the optional fields if they are present. It need not
examine any other part of the header or trailer; in particular, a decompressor may ignore FTEXT and OS and always produce binary
output, and still be compliant" (§2.3.1.2). As in zlib, both of the first bytes are looked at together, and CM and FLG too. "If
FEXTRA is set, optional extra fields are present, as described in a following section" (§2.3.1). -/
def header (checks : Checks) : Reader Error (Next State) := do
  let first ← .number 16
  if (Gen.Gzip.ID1.of first, Gen.Gzip.ID2.of first) ≠ Gen.Gzip.identification then .fail .identification
  else
    let second ← .number 16
    let start := first + 2 ^ 16 * second
    if Gen.Gzip.CM.of start ≠ Gen.Gzip.deflate then .fail .method
    else if checks.reserved ∧ Gen.Gzip.reserved.of (Gen.Gzip.FLG.of start) ≠ 0 then .fail .reservedFlags
    else
      let rest ← .number (8 * (Gen.Gzip.headBytes - 4))
      let head := start + 2 ^ 32 * rest
      let h : Header := {
        flags := Gen.Gzip.FLG.of head
        time := Gen.Gzip.MTIME.of head
        extraFlags := Gen.Gzip.XFL.of head
        system := Gen.Gzip.OS.of head }
      let h := h.with Gen.Gzip.headBytes head
      pure (.more .nothing (if Gen.Gzip.FEXTRA.of h.flags = 1 then .extraLength h else afterExtra h))

/-- A byte of a text that ends with a zero byte. `keep` puts it to the header, and `same` and `after` are the states that
follow. -/
def text (h : Header) (keep : Header → UInt8 → Header) (same after : Header → State) : Reader Error (Next State) := do
  let b ← .number 8
  let h := h.with 1 b
  pure (.more .nothing (if b = 0 then after h else same (keep h b.toUInt8)))

/-- CRC32 and ISIZE. "It is recommended that systems using this data format provide some means of validating the integrity of the
compressed data, such as by setting and checking the CRC-32 check value" (§4), though a decompressor "need not examine any other
part of the header or trailer" than those that it needs (§2.3.1.2). zlib does, and "It is an error if CRC32 or ISIZE do not match
the decompressed data" for `DecompressionStream` (Compression Standard §3), so this one does too. -/
def trailer (checks : Checks) (out : ByteArray) : Reader Error (Next State) := do
  .align
  let crc ← .number (8 * Gen.Gzip.crc32Bytes)
  if checks.trailer ∧ crc.toUInt32 ≠ Crc32.of out then .fail .dataCheck
  else
    let size ← .number (8 * Gen.Gzip.isizeBytes)
    if checks.trailer ∧ size ≠ out.size % 2 ^ 32 then .fail .lengthCheck else pure (.last .nothing)

/-- spec 062 FR1: "This contains the size of the original (uncompressed) input data modulo 2^32" (§2.3.1, ISIZE). Where a member's CRC32 is that of its output, the member ends there if its ISIZE is this remainder, and fails otherwise,
however large the output is. -/
theorem isize_is_the_size_modulo (out data : ByteArray) (pos crc size crcStop stop : Nat)
    (hc : (Reader.number (8 * Gen.Gzip.crc32Bytes) : Reader Error Nat) data (8 * ((pos + 7) / 8)) = .ok crc crcStop) (hr : crc.toUInt32 = Crc32.of out)
    (hs : (Reader.number (8 * Gen.Gzip.isizeBytes) : Reader Error Nat) data crcStop = .ok size stop) :
    trailer {} out data pos = if size = out.size % 4294967296 then .ok (.last .nothing) stop else .error .lengthCheck := by
  simp only [trailer, Reader.align, bind, Reader.bind, hc, hr]
  simp only [ne_eq, not_true_eq_false, and_false, ite_false, Reader.bind, hs, true_and]
  by_cases h : size = out.size % 4294967296 <;> simp [h, pure, Reader.pure, Reader.fail]

/-- The next element of a member, whose output is what `out` has from `start` on. "XLEN (eXtra LENgth) If FLG.FEXTRA is set, this
gives the length of the optional extra field" (§2.3.1). -/
def next (rules : Deflate.Rules) (checks : Checks) (start : Nat) : State → (out : ByteArray) → Reader Error (Next State)
  | .header, _ => header checks
  | .extraLength h, _ => do
    let length ← .number (8 * Gen.Gzip.xlenBytes)
    pure (.more .nothing (match length with
      | 0 => afterExtra (h.with 2 length)
      | more + 1 => .extra (h.with 2 length) more))
  | .extra h more, _ => do
    let b ← .number 8
    let h := { h.with 1 b with extra := h.extra.push b.toUInt8 }
    pure (.more .nothing (match more with
      | 0 => afterExtra h
      | more + 1 => .extra h more))
  | .name h, _ => text h (fun h b => { h with name := h.name.push b }) .name afterName
  | .comment h, _ => text h (fun h b => { h with comment := h.comment.push b }) .comment afterComment
  | .headerCheck h, _ => do
    let crc ← .number (8 * Gen.Gzip.crc16Bytes)
    if checks.header ∧ crc ≠ h.crc.toNat % 65536 then .fail .headerCheck else pure (.more .nothing (.body h .header))
  | .body h s, out => do return (← (Deflate.next rules .empty start s out).within .deflate).inside (.body h) (.trailer h)
  | .trailer _, out => trailer checks (out.extract start out.size)

/-- The members of gzip files. -/
@[inline] def format (rules : Deflate.Rules) (checks : Checks := {}) : Format State Error where
  start := .header
  next := next rules checks 0
  budget left _ := left

/-- What a member of a gzip file decodes to. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard) (checks : Checks := {}) : Decoded Error :=
  (format rules checks).decode data limits

/-! ## What a header says -/

/-- The header of a state, once it is read. -/
def State.header? : State → Option Header
  | .body h _ | .trailer h => some h
  | _ => none

/-- What the header of a member says: some bytes that begin with one, or have only its beginning, as long as the header is
whole. -/
def headerOf (data : ByteArray) : Option Header := ((format .standard).runFrom {} data 0 .empty .header).state.header?

/-- "If FTEXT is set, the file is probably ASCII text. This is an optional indication, which the compressor may set by checking a
small amount of the input data to see whether any non-ASCII characters are present. In case of doubt, FTEXT is cleared, indicating
binary data. For systems which have different file formats for ascii text and binary data, the decompressor can use FTEXT to
choose the appropriate format. We deliberately do not specify the algorithm used to set this bit, since a compressor always has
the option of leaving it cleared and a decompressor always has the option of ignoring it and letting some other program handle
issues of data conversion" (§2.3.1) -/
def Header.isText (h : Header) : Bool := Gen.Gzip.FTEXT.of h.flags = 1

/-- Whether XFL says that the "compressor used maximum compression, slowest algorithm" (§2.3.1). -/
def Header.isSmallest (h : Header) : Bool := h.extraFlags = Gen.Gzip.maximumXFL

/-- Whether XFL says that the "compressor used fastest algorithm" (§2.3.1). -/
def Header.isFastest (h : Header) : Bool := h.extraFlags = Gen.Gzip.fastestXFL

/-- Bytes as "ISO 8859-1 (LATIN-1) characters", which have the numbers of Unicode's first 256. -/
def latin1 (bytes : ByteArray) : String := String.ofList (bytes.data.toList.map fun b => Char.ofNat b.toNat)

/-- The original file name. "The name must consist of ISO 8859-1 (LATIN-1) characters; on operating systems using EBCDIC or any
other character set for file names, the name must be translated to the ISO LATIN-1 character set. This is the original name of the
file being compressed, with any directory components removed, and, if the file being compressed is on a file system with case
insensitive names, forced to lower case. There is no original file name if the data was compressed from a source other than a
named file; for example, if the source was stdin on a Unix system, there is no file name" (§2.3.1) -/
def Header.name? (h : Header) : Option String := if Gen.Gzip.FNAME.of h.flags = 1 then some (latin1 h.name) else none

/-- Bytes as lines. "Line breaks should be denoted by a single line feed character (10 decimal)" (§2.3.1) -/
def linesOf : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bytes => match linesOf bytes with
    | line :: lines => if b = 10 then [] :: line :: lines else (b :: line) :: lines
    | [] => []

/-- The lines of the file comment. "This comment is not interpreted; it is only intended for human consumption. The comment must
consist of ISO 8859-1 (LATIN-1) characters" (§2.3.1) -/
def Header.comment? (h : Header) : Option (List String) :=
  if Gen.Gzip.FCOMMENT.of h.flags = 1 then some ((linesOf h.comment.data.toList).map (latin1 ⟨·.toArray⟩)) else none

/-- A subfield of the extra field. "If the FLG.FEXTRA bit is set, an "extra field" is present in the header, with total length
XLEN bytes. It consists of a series of subfields, each of the form" (§2.3.1.1) -/
structure Subfield where
  /-- "SI1 and SI2 provide a subfield ID, typically two ASCII letters with some mnemonic value." -/
  id : Nat × Nat
  data : ByteArray
deriving DecidableEq

/-- The subfields in some bytes from `i` on, at most `fuel` of them: "a series of subfields, each of the form" SI1, SI2, LEN and
data. "LEN gives the length of the subfield data, excluding the 4 initial bytes" (§2.3.1.1). None if the bytes are no such
series. -/
def subfieldsFrom (extra : ByteArray) : (fuel i : Nat) → Option (List Subfield)
  | 0, _ => none
  | fuel + 1, i =>
    let start := i + Gen.Gzip.subfieldBytes
    if i = extra.size then some []
    else if extra.size < start then none
    else
      let head := bytesFrom extra i Gen.Gzip.subfieldBytes
      let stop := start + Gen.Gzip.LEN.of head
      if extra.size < stop then none
      else do
        let rest ← subfieldsFrom extra fuel stop
        return ⟨(Gen.Gzip.SI1.of head, Gen.Gzip.SI2.of head), extra.extract start stop⟩ :: rest

/-- What a subfield is, when its ID is one of those that "are currently defined". "Subfield IDs with SI2 = 0 are reserved for
future use" (§2.3.1.1). The second letter of Apollo's is a small one: 0x70, by its code and by erratum 7517. -/
def Subfield.about? (s : Subfield) : Option String :=
  (Gen.Gzip.subfields.find? fun (first, second, _) => (first, second) = s.id).map (·.2.2)

/-- The subfields of the extra field, when there is one and it has them. -/
def Header.subfields? (h : Header) : Option (List Subfield) :=
  if Gen.Gzip.FEXTRA.of h.flags = 1 then subfieldsFrom h.extra (h.extra.size + 1) 0 else none

/-! ## Files -/

/-- Where in a file a decoder is. -/
structure FileState where
  /-- Where in a member. -/
  member : State
  /-- How much output the members before have. -/
  start : Nat
deriving DecidableEq

/-- The next element of a file: "The members simply appear one after another in the file, with no additional information before,
between, or after them" (§2.2). -/
def nextInFile (rules : Deflate.Rules) (s : FileState) (out : ByteArray) : Reader Error (Next FileState) := do
  match ← next rules {} s.start s.member out with
  | .more p member => pure (.more p { s with member })
  | .last p => pure (.more p ⟨.header, out.size + p.size⟩)

/-- The members of a file. -/
@[inline] def files (rules : Deflate.Rules) : Format FileState Error where
  start := ⟨.header, 0⟩
  next := nextInFile rules
  budget left _ := left

/-- What a gzip file decodes to. -/
def decodeFile (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard) : Decoded Error :=
  (files rules).decodeAll (fun s => s.member matches .header) data limits

/-! ## The decoder uses exactly the bytes of a member -/

open Reader

theorem steady_text (h : Header) (keep : Header → UInt8 → Header) (same after : Header → State) :
    (text h keep same after).Steady := by
  unfold text
  steady

theorem steady_next (rules : Deflate.Rules) (checks : Checks) (start : Nat) (s : State) (out : ByteArray) :
    (next rules checks start s out).Steady := by
  cases s <;> unfold next
  case header => unfold header; steady
  case name h => exact steady_text _ _ _ _
  case comment h => exact steady_text _ _ _ _
  case body h s =>
    have := steady_within (f := Error.deflate) (Deflate.steady_next rules .empty start s out)
    steady
  case trailer => unfold trailer; steady
  all_goals steady

theorem eager_next (rules : Deflate.Rules) (checks : Checks) (start : Nat) (s : State) (out : ByteArray) :
    (next rules checks start s out).Eager := by
  cases s <;> unfold next
  case header =>
    unfold header
    exact eager_bind (eager_number (by decide)) fun _ => by steady
  case name h => exact eager_bind (eager_number (by decide)) fun _ => by steady
  case comment h => exact eager_bind (eager_number (by decide)) fun _ => by steady
  case body h s =>
    refine eager_bind (eager_within (Deflate.eager_next rules .empty start s out)) fun _ => ?_
    steady
  case trailer =>
    intro data pos a pos' h
    obtain ⟨_, mid, h1, h2⟩ := bind_ok h
    have := steady_align.forward h1
    have h2 := eager_bind (eager_number (by decide)) (fun _ => by steady) h2
    omega
  all_goals exact eager_bind (eager_number (by decide)) fun _ => by steady

theorem lawful (rules : Deflate.Rules) (checks : Checks) : (format rules checks).Lawful where
  steady s out := (steady_next rules checks 0 s out).settled
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules checks 0 s out h
    have := (steady_next rules checks 0 s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- spec 062 FR4: a member is exactly the bytes that are used, whatever follows them; fewer ask for more; and an error stays. -/
theorem gzip_is_faithful (limits : Limits) (rules : Deflate.Rules) (checks : Checks := {}) : Faithful limits (decode · limits rules checks) :=
  Format.faithful (lawful rules checks) limits

/-- spec 062 FR2: limits stop a member when it says more, and change nothing else. It does not say a window. -/
theorem gzip_obeys (limits : Limits) (rules : Deflate.Rules) (checks : Checks := {}) :
    Format.Obeys limits (fun _ _ => False) (decode · limits rules checks) (decode · {} rules checks) :=
  Format.obeys (lawful rules checks) (fun _ => rfl) limits

/-! ## Files -/

theorem lawful_files (rules : Deflate.Rules) : (files rules).Lawful where
  steady s out := by
    refine Steady.settled (?_ : (nextInFile rules s out).Steady)
    unfold nextInFile
    have := steady_next rules {} s.start s.member out
    steady
  budget {s out data pos p s' pos'} hp h := by
    have h : nextInFile rules s out data pos = .ok (.more p s') pos' := h
    unfold nextInFile at h
    obtain ⟨element, mid, h1, h2⟩ := Reader.bind_ok h
    have := eager_next rules {} s.start s.member out h1
    have := (steady_next rules {} s.start s.member out).inside hp h1
    show 8 * data.size - pos' < 8 * data.size - pos
    cases element <;> cases h2 <;> omega

/-- Where a member of a file is, after so much output. -/
def inFile (start : Nat) (member : State) : FileState := ⟨member, start⟩

/-- An element of a member is the same wherever its output begins, and takes nothing from before that. -/
theorem next_moved (rules : Deflate.Rules) (before : ByteArray) (s : State) (out : ByteArray) :
    next rules {} before.size s (before ++ out) = next rules {} 0 s out := by
  cases s with
  | body h s =>
    show Reader.bind (Reader.within Error.deflate (Deflate.next rules .empty before.size s (before ++ out))) _ = _
    rw [Deflate.next_moved]
    rfl
  | trailer h =>
    show trailer {} ((before ++ out).extract before.size (before ++ out).size) = trailer {} (out.extract 0 out.size)
    rw [extract_rest, ByteArray.extract_zero_size]
  | _ => rfl

theorem afterComment_ne (h : Header) : afterComment h ≠ .header := by unfold afterComment; split <;> nofun

theorem afterName_ne (h : Header) : afterName h ≠ .header := by
  unfold afterName
  split
  · nofun
  · exact afterComment_ne h

theorem afterExtra_ne (h : Header) : afterExtra h ≠ .header := by
  unfold afterExtra
  split
  · nofun
  · exact afterName_ne h

/-- What an element of a member is: the last one ends where a byte does, and no other one goes back to where the member begins.
None takes anything from before the output of the member. -/
inductive IsElement (out : ByteArray) (pos : Nat) : Next State → Prop where
  | last : pos % 8 = 0 → IsElement out pos (.last .nothing)
  | more {p s} : p.Within out → s ≠ .header → IsElement out pos (.more p s)

theorem next_element {rules : Deflate.Rules} {s : State} {out data : ByteArray} {pos pos' : Nat} {element : Next State}
    (h : next rules {} 0 s out data pos = .ok element pos') : IsElement out pos' element := by
  cases s with
  | header =>
    unfold next header at h
    obtain ⟨first, _, _, h⟩ := bind_ok h
    split at h
    · cases h
    obtain ⟨second, _, _, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    refine .more trivial ?_
    split
    · nofun
    · exact afterExtra_ne _
  | extraLength =>
    obtain ⟨length, _, _, h⟩ := bind_ok h
    cases length <;> cases h
    · exact .more trivial (afterExtra_ne _)
    · exact .more trivial nofun
  | extra _ more =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases more <;> cases h
    · exact .more trivial (afterExtra_ne _)
    · exact .more trivial nofun
  | name =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    refine .more trivial ?_
    split
    · exact afterName_ne _
    · nofun
  | comment =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    refine .more trivial ?_
    split
    · exact afterComment_ne _
    · nofun
  | headerCheck =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    split at h <;> cases h
    exact .more trivial nofun
  | body h s =>
    unfold next at h
    obtain ⟨inner, _, h1, h⟩ := bind_ok h
    have := Deflate.next_within (within_ok.1 h1)
    cases inner <;> cases h <;> exact .more this nofun
  | trailer h =>
    unfold next trailer at h
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    obtain ⟨crc, _, h2, h⟩ := bind_ok h
    by_cases hc : ({} : Checks).trailer ∧ crc.toUInt32 ≠ Crc32.of (out.extract 0 out.size)
    · rw [ite_eq_left hc] at h; cases h
    rw [ite_eq_right hc] at h
    obtain ⟨size, _, h3, h⟩ := bind_ok h
    by_cases hs : ({} : Checks).trailer ∧ size ≠ (out.extract 0 out.size).size % 2 ^ 32
    · rw [ite_eq_left hs] at h; cases h
    rw [ite_eq_right hs] at h
    cases h
    cases h1
    have := number_ok h2
    have := number_ok h3
    exact .last (by omega)

theorem repeats (rules : Deflate.Rules) :
    (format rules).Repeats (files rules) (fun s => s.member matches .header) inFile where
  start := rfl
  next before out s data pos := by
    show Reader.bind (next rules {} before.size s (before ++ out)) _ data pos =
      Format.inFile inFile before.size (before.size + out.size) .header (next rules {} 0 s out data pos)
    unfold Reader.bind
    rw [next_moved, ← ByteArray.size_append]
    cases next rules {} 0 s out data pos with
    | needsInput | error => rfl
    | ok element _ => cases element <;> rfl
  within h := by cases next_element h <;> first | trivial | assumption
  settle _ _ := rfl
  settle_start := rfl
  between {n s} := by
    show (match s with | .header => true | _ => false) = true ↔ s = .header
    cases s <;> simp only [reduceCtorEq]
  waits data := by
    show Reader.bind (number 16) _ data (8 * data.size) = _
    unfold Reader.bind number
    rw [ite_eq_right (by omega)]
  whole data := Format.runFrom_done_whole (lawful rules {}) (fun h => by cases next_element h; assumption) data (Nat.zero_le _) _ _
  once h := by cases next_element h; assumption

/-- spec 062 FR4: a file comes to what its members do, each decoded by itself: it is taken when it is one whole member or more,
and its output is theirs. -/
theorem gzip_files_are_faithful (limits : Limits) (rules : Deflate.Rules) :
    FaithfulToFiles limits (decode · {} rules) (decodeFile · limits rules) :=
  Format.faithful_to_files (lawful rules {}) (lawful_files rules) (repeats rules) limits

/-- spec 062 FR1, FR4: "The members simply appear one after another in the file, with no additional information before, between,
or after them" (§2.2). -/
theorem members_follow_each_other (rules : Deflate.Rules) {first rest : ByteArray} (hd : (decode first {} rules).ended = .done)
    (hu : (decode first {} rules).used = first.size) (h0 : 0 < rest.size) :
    let file := decodeFile rest {} rules
    decodeFile (first ++ rest) {} rules = ⟨(decode first {} rules).output ++ file.output, first.size + file.used, file.ended⟩ :=
  Format.decodeAll_append (lawful rules {}) (lawful_files rules) (repeats rules) hd hu h0

/-- spec 062 FR2: limits are those of the whole file: they stop it when it says more, and change nothing else. -/
theorem gzip_files_obey (limits : Limits) (rules : Deflate.Rules) :
    Format.Obeys limits (fun _ _ => False) (decodeFile · limits rules) (decodeFile · {} rules) :=
  Format.obeys_in_files (lawful_files rules) _ limits _ fun _ => (Format.obeys (lawful_files rules) (fun _ => rfl) limits).window

end Compression.Gzip
