import Net.Http.Qpack
import Net.Gen.Examples.Shown9204

/-!
# Tests of QPACK

The exchange that RFC 9204, B prints, at both ends; the numbers of 4.5.1.1 and 4.5.1.2; what a peer may not send; and sections that an encoder writes, read by a decoder whatever comes first.
-/

namespace Net.Test.Qpack

open Net.Http Net.Qpack Net.Examples.Shown9204

def bytes (own : List Nat) : Bytes := ⟨(own.map Nat.toUInt8).toArray⟩

def text (own : Bytes) : String := (String.fromUTF8? own).getD "?"

def pairs (own : Fields) : List (String × String) := own.map fun one => (text one.name, text one.value)

/-- The bytes of a piece of the text's example. -/
def unhex (own : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (16 * digit a + digit b).toUInt8 :: go rest
    | _ => []
  go own.toList
where
  digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Both ends as the text draws them: what the encoder's table has behind each piece, with the absolute index of each entry, the oldest first, and how many sections wait for it; how many entries of these the decoder has acknowledged; and the size. -/
def drawing (own : Encoder) : List (Nat × Nat × String × String) × Nat × Nat :=
  let first := own.table.inserted - own.table.entries.length
  let rows := own.table.entries.reverse.zipIdx.map fun (one, i) => (first + i, (own.sent.filter (·.names.contains (first + i))).length, text one.name, text one.value)
  (rows, own.known - first, (own.table.entries.map Hpack.sizeOf).sum)

/-- What the encoder of the example does on its own stream: each of its instructions, by what it has to say. Its choices are its own, so ours is told the same. -/
def steps_of_rfc9204 (own : Encoder) (bytes : List UInt8) : Option Encoder := do
  let rec go : (fuel : Nat) → Encoder → List UInt8 → Option Encoder
    | 0, own, _ => own
    | fuel + 1, own, bytes => match Instruction.read 1000 bytes with
      | .done one rest => do
        guard (one.write = bytes.take (bytes.length - rest.length))
        go fuel (← own.instruct one) rest
      | _ => if bytes.isEmpty then own else none
  go bytes.length own bytes

/-- spec 069 FR9: the example of RFC 9204, B, over all of its pieces: our encoder gives each of its instructions, our decoder says each of its answers, also where the section comes before the entries that it needs or is cancelled before they come, both read what the other end has written, and behind each piece
the table is as the text draws it. [RFC 9204: B/1 to 6; B.1/1 to 4; B.2/1 to 8; B.3/1 to 7; B.4/1 to 9; B.5/1 to 4] -/
def exchange_of_rfc9204 : Bool :=
  let pieces : List Piece := [b1_1, b2_1, b2_2, b2_3, b3_1, b3_2, b4_1, b4_2, b4_3, b5_1]
  let sections : List (Nat × List Line × List (String × String)) := [
    (0, [.named (.static 1) false "/index.html".toUTF8 false], [(":path", "/index.html")]),
    (4, [.indexed (.postBase 0), .indexed (.postBase 1)], [(":authority", "www.example.com"), (":path", "/sample/path")]),
    (8, [.indexed (.relative 0), .indexed (.static 1), .indexed (.relative 1)], [(":authority", "www.example.com"), (":path", "/"), ("custom-key", "custom-value")])]
  let start : Encoder := { peer := { capacity := 220, blocked := 8 } }
  let sizes := [0, 106, 106, 106, 160, 160, 217, 217, 217, 215]
  let encoded : Option Encoder := pieces.foldlM (fun (own : Encoder) piece => do
    let bytes := unhex piece.bytes
    let own ← match piece.stream.toNat? with
      | none => if piece.stream == "Encoder" then steps_of_rfc9204 own bytes else (own.receive ⟨bytes.toArray⟩).toOption
      | some stream => do
        let (_, lines, _) ← sections.find? (·.1 = stream)
        let .done head rest := Prefix.read 220 own.table.inserted bytes | none
        guard (rest = lines.flatMap Line.write)
        -- The entries that it names, each once.
        let names := lines.filterMap fun
          | .indexed (.postBase i) => some (head.base + i)
          | .indexed (.relative i) => some (head.base - 1 - i)
          | _ => none
        some (if names.isEmpty then own else { own with sent := own.sent ++ [{ stream, required := head.required, names }] })
    guard (drawing own == (piece.table, piece.known, piece.size))
    return own) start
  -- The decoder gets the encoder's stream later where the text says so: in B.2 behind the section, and in B.4 behind the end of its stream.
  let decoded : Option (List (List (String × String)) × List UInt8) := do
    let own : Decoder := { settings := { capacity := 220, blocked := 8 } }
    let ask (own : Decoder) (stream : Nat) (piece : Piece) := (own.section_ stream (unhex piece.bytes)).toOption
    let take (own : Decoder) (piece : Piece) := (own.receive ⟨(unhex piece.bytes).toArray⟩).toOption
    let (own, one, none_) ← ask own 0 b1_1
    let (own, two, _) ← ask own 4 b2_2
    let (own, late, first) ← take own b2_1
    let (own, _, second) ← take own b3_1
    let (own, three, _) ← ask own 8 b4_2
    let (own, third) := own.cancel 8
    let (own, later, _) ← take own b4_1
    let (_, again, _) ← ask own 8 b4_2
    let (own, _, _) ← take own b5_1
    guard (two.isNone && three.isNone && later.isEmpty && none_.isEmpty && own.table.at? 0 = none && (own.table.at? 1).isSome)
    return ((one.toList ++ late ++ again.toList).map (pairs ·.fields), (first ++ second ++ third).flatMap Answer.write)
  encoded.isSome && pieces.map (·.size) == sizes && decoded == some (sections.map (·.2.2), [b2_3, b3_2, b4_3].flatMap (unhex ·.bytes))

#guard exchange_of_rfc9204

/-- spec 069 FR9: each way to write a line is read again as it was, in HPACK's code and without it, with the bit that forbids tables and at places of one byte and of more. -/
def lines_again : Bool :=
  let places : List Reference := [0, 2, 7, 15, 16, 62, 63, 64, 300].flatMap fun n => [.static n, .relative n, .postBase n]
  let flags := [false, true]
  let lines : List Line := places.map .indexed ++ places.flatMap (fun place => flags.flatMap fun never => flags.map fun huffman => .named place never "a value".toUTF8 huffman) ++
    flags.flatMap fun never => flags.flatMap fun one => flags.map fun other => .literal never "a-long-name-of-a-field".toUTF8 one .empty other
  lines.all fun line => Line.read 100 (line.write ++ [7]) == .done line [7] && (List.range line.write.length).all fun n => Line.read 100 (line.write.take n) == .more

#guard lines_again

/-- spec 069 FR9: the Required Insert Count around the place where it wraps, and its example: with room for 3 entries and 10 inserted, 4 means 9 (RFC 9204, 4.5.1.1); and values that no encoder writes. -/
def counts_of_rfc9204 : Bool :=
  readCount 100 10 4 == some 9 && writeCount 100 9 == 4 && readCount 100 10 0 == some 0 && readCount 100 10 7 == none && readCount 100 0 1 == none && readCount 0 0 1 == none && readCount 100 0 5 == none &&
  (List.range 40).all (fun inserted => (List.range 4).all fun more => (List.range 3).all fun less =>
    let required := inserted + more - less
    required = 0 || readCount 100 inserted (writeCount 100 required) == some required) &&
  -- A Base below 0 is none: with a sign the count has to be larger than what follows (4.5.1.2).
  Prefix.read 100 4 [0x03, 0x82] == .wrong && Prefix.read 100 4 [0x03, 0x81] == .done { required := 2, base := 0 } [] && Prefix.read 100 4 [0x00, 0x80] == .wrong && Prefix.read 100 4 [0x03] == .more

#guard counts_of_rfc9204

/-- spec 069 FR9: what an encoder may not send, and what the decoder says to it (RFC 9204, 2.2.3, 3.1, 3.2.2, 4.3.1): a place that is not there, in either table; an entry that is too large; a capacity above the limit; an entry at the section's own count or behind it; a count
that is too large or too small; more streams that wait than it takes; and a section that ends within a line. -/
def mistakes_of_encoders : Bool :=
  let own : Decoder := { settings := { capacity := 100, blocked := 1 } }
  let stream (all : List UInt8) : Option Net.Qpack.Error := match own.receive ⟨all.toArray⟩ with
    | .error why => some why
    | .ok _ => none
  let two := ((own.receive (bytes [0x3f, 0x45, 0xc0, 0x00, 0xc1, 0x00])).toOption.map (·.1)).getD own
  let section_ (own : Decoder) (stream : Nat) (all : List UInt8) : Option Net.Qpack.Error := match own.section_ stream all with
    | .error why => some why
    | .ok _ => none
  [[0x3f, 0x46], [0xff, 0x24, 0x00], [0x80, 0x00], [0x3f, 0x45, 0x00], [0x3f, 0x01, 0xc0, 0x00], [0x5f, 0xff, 0xff, 0xff, 0x7f]].all (stream · == some .encoderStream) &&
  stream [0x3f, 0x45, 0xc0] == none && stream [0x3f, 0x45, 0x41, 0x61, 0x7f, 0x00] == none && two.table.inserted == 2 &&
  section_ two 0 [0x03, 0x00, 0x80, 0x81] == none && [[0x03, 0x00, 0x82], [0x03, 0x00, 0x10], [0x02, 0x00, 0x10], [0x03, 0x00, 0x81], [0x03, 0x00], [0x00, 0x00, 0x80], [0x00, 0x00, 0xff, 0x24], [0x07, 0x00], [0x00, 0x00, 0x51], [0x00], []].all
    (section_ two 0 · == some .decompression) &&
  (match own.section_ 0 [0x02, 0x00, 0x80] with
    | .ok (own, _, _) => section_ own 4 [0x02, 0x00, 0x80] == some .decompression && section_ own 0 [0x02, 0x00, 0x80] == none
    | .error _ => false)

#guard mistakes_of_encoders

/-- spec 069 FR9: what a decoder may not answer (RFC 9204, 4.4.1, 4.4.3): an acknowledgment for a stream that waits for none, none, and more entries than there are. -/
def mistakes_of_decoders : Bool :=
  let own : Encoder := { peer := { capacity := 4096, blocked := 1 } }
  let (own, _, _) := own.section_ 0 [field "a" "b"]
  let fails (own : Encoder) (all : List UInt8) : Bool := match own.receive ⟨all.toArray⟩ with
    | .error why => why == .decoderStream
    | .ok _ => false
  own.table.inserted == 1 && own.blocking == [0] && !fails own [0x80] && fails own [0x80, 0x80] && fails own [0x81] && fails own [0x00] && fails own [0x02] && !fails own [0x01] && fails own [0x01, 0x01] && !fails own [0x40] && !fails own [0x7f] &&
  ((own.receive (bytes [0x80])).toOption.map fun own => (own.known, own.sent.length)) == some (1, 0) && ((own.receive (bytes [0x40])).toOption.map fun own => (own.known, own.sent.length)) == some (0, 0)

#guard mistakes_of_decoders

/-- A few messages that one end sends, each on a stream of its own. -/
def messages : List Fields :=
  let one (i : Nat) : Fields := [field ":method" "GET", field ":path" s!"/{i % 3}", field "user-agent" "a browser with a long name", field "x-id" (toString i), field "cookie" "a=b", field "accept" "*/*"]
  (List.range 12).map one

/-- Both ends, for some settings and choices. `isLate` has all sections come before the instructions of the encoder; answers go back after each. What the decoder read of each stream, and how many entries there were. -/
def talk (settings : Settings) (choices : Choices) (isLate : Bool) (answers := true) : Option (List (Nat × Fields) × Nat) :=
  let rec go : List (Nat × Fields) → Encoder → Decoder → List (Nat × Fields) → Option (List (Nat × Fields) × Nat)
    | [], _, own, read => some (read, own.table.inserted)
    | (i, fields) :: more, encoder, decoder, read => do
      let (encoder, instructions, block) := encoder.section_ (4 * i) fields
      let (decoder, sections, back) ← if isLate then do
          let (decoder, one, back) ← (decoder.section_ (4 * i) block.toList).toOption
          let (decoder, sections, others) ← (decoder.receive instructions).toOption
          some (decoder, one.toList ++ sections, back ++ others)
        else do
          let (decoder, sections, back) ← (decoder.receive instructions).toOption
          let (decoder, one, others) ← (decoder.section_ (4 * i) block.toList).toOption
          some (decoder, sections ++ one.toList, back ++ others)
      let encoder ← if answers then (encoder.receive ⟨(back.flatMap Answer.write).toArray⟩).toOption else some encoder
      go more encoder decoder (read ++ sections.map fun own => (own.stream, own.fields))
  go ((messages.zipIdx).map fun (fields, i) => (i, fields)) { choices, peer := settings } { settings } []

/-- spec 069 FR9: what an encoder writes its peer's decoder reads as the same fields, in their order (RFC 9204, 2.1, 2.2): with a table and without one, with one that is too small for everything, when sections come before their entries, where no stream may wait, and when nothing is
ever acknowledged, for which no entry may go. -/
def both_ends : Bool :=
  let right := (messages.zipIdx).map fun (fields, i) => (4 * i, fields)
  let reads (settings : Settings) (choices : Choices) (isLate : Bool) (answers := true) : Option Nat := (talk settings choices isLate answers).bind fun (read, inserted) => if read == right then some inserted else none
  let wide : Settings := { capacity := 4096, blocked := 100 }
  reads {} {} false == some 0 && reads { blocked := 100 } {} true == some 0 && (reads wide {} false).any (12 < ·) && (reads wide {} true).any (12 < ·) && reads wide { indexes := false } true == some 0 &&
  (reads { capacity := 200, blocked := 100 } { draining := 60 } true).any (12 < ·) && (reads { capacity := 200, blocked := 100 } { isHuffman := false } false).isSome && (reads { capacity := 4096 } {} false).isSome &&
  (reads { capacity := 200, blocked := 100 } {} true false).any (· ≤ 5) && (reads { wide with blocked := 1 } {} false false).any (0 < ·)

#guard both_ends

/-- spec 069 FR9: what the peer's settings forbid (RFC 9204, 3.2.3): no instruction without a capacity, and another capacity than the one that 0-RTT was used with is an error; and an encoder whose stream has no room gives none (2.1.3). -/
def limits_of_encoders : Bool :=
  let own : Encoder := { peer := { capacity := 4096, blocked := 9 } }
  let fields := [field "a" "b"]
  (({} : Encoder).section_ 0 fields).2.1.size == 0 && (own.section_ 0 fields).2.1.size != 0 && (own.section_ 0 fields 3).2.1.size == 0 && (own.section_ 0 fields 3).1.table.inserted == 0 && (own.settings { capacity := 100 }).toOption.isNone &&
  (own.settings { capacity := 4096 }).toOption.isSome && (({} : Encoder).settings { capacity := 100 }).toOption.isSome && own.mayBlock 0 && !({ own with peer := {} } : Encoder).mayBlock 0

#guard limits_of_encoders

end Net.Test.Qpack
