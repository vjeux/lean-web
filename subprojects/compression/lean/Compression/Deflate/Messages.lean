import Compression.Deflate.Laws
import Compression.Gen.Deflate.Messages
import Compression.Writer

/-!
# Compressed messages of WebSocket (RFC 7692 §7, "permessage-deflate")

"It compresses the payload of a message using the DEFLATE algorithm [RFC1951] and uses the byte boundary alignment method
introduced in [RFC1979]. This section uses the term "byte" with the same meaning as used in [RFC1951], i.e., 8 bits stored or
transmitted as a unit (same as an octet)" (§7). The messages that one side sends are compressed one by one, each perhaps with
what the ones before it had in the window: "The term "LZ77 sliding window" [LZ77] used in this section means the buffer used by
the DEFLATE algorithm to store recently processed input. The DEFLATE compression algorithm searches the buffer for a match with
the following input. The term "use context takeover" used in this section means that the same LZ77 sliding window used by the
endpoint to build frames of the previous sent message is reused to build frames of the next message to be sent" (§7).

Here is how a payload is read (§7.2.2), and what may be sent as one (§7.2.1), with the theorem that the second is read as what
was meant. `Compression.Deflate.Negotiation` has how both sides agree. The frames are spec 069's.
-/

namespace Compression.Deflate

/-- What both sides have agreed on for the messages of one side (§7.1). "These parameters enable two methods (no_context_takeover
and max_window_bits) of constraining memory usage that may be applied independently to either direction of WebSocket traffic"
(§7). -/
structure Agreement where
  /-- "server_max_window_bits" or "client_max_window_bits": "the base-2 logarithm of the LZ77 sliding window size", from 8 to 15
  (§7.1.2.1, §7.1.2.2). -/
  windowBits : Nat := Gen.Deflate.Messages.mostWindowBits
  /-- "server_no_context_takeover" or "client_no_context_takeover": each message begins with an empty window (§7.1.1.1,
  §7.1.1.2). -/
  noTakeover : Bool := false
deriving Repr, DecidableEq

/-- The size of the window in bytes. "If the "agreed parameters" contain the "server_max_window_bits" extension parameter with a value of
w, the client MAY reduce the size of its LZ77 sliding window to decompress received messages down to the w-th power of 2 bytes.
Otherwise, the client MUST use a 32,768-byte LZ77 sliding window to decompress received messages. If the "agreed parameters" contain the
"client_max_window_bits" extension parameter with a value of w, the server MAY reduce the size of its LZ77 sliding window to decompress
received messages down to the w-th power of 2 bytes. Otherwise, the server MUST use a 32,768-byte LZ77 sliding window to decompress
received messages. Note that even if the client has included in its offer the "client_max_window_bits" extension parameter with a value
smaller than one in the "agreed parameters", the client MUST use an LZ77 sliding window of a size that conforms the "agreed parameters"
to compress messages to send. The client-to-server "client_max_window_bits" extension parameter is just a hint for the server to build an
extension negotiation response" (§7.2.2): what counts is what both have agreed on. -/
def Agreement.window (a : Agreement) : Nat := 2 ^ a.windowBits

/-- Whether a copy from so far back stays in the window. -/
def Agreement.reaches (a : Agreement) (_length distance : Nat) : Bool := distance ≤ a.window

/-- An element of a stream as one of a message: after the last block of a stream another one may follow. -/
@[inline] def inMessage : Next State → Reader Error (Next State)
  | .last p => do
    .align
    pure (.more p .header)
  | element => pure element

/-- The blocks of a message, one after the other, of any type and with BFINAL or without it. "When any DEFLATE block with the "BFINAL"
bit set to 1 doesn't end at a byte boundary, an endpoint MUST add minimal padding bits of 0 to make it end at a byte boundary. The next
DEFLATE block follows the padded data if any" (§7.2.1). What the padding bits are makes no difference here, as nowhere in DEFLATE. -/
@[inline] def blocks (reaches : (length distance : Nat) → Bool) (rules : Rules) (past : ByteArray) : Format State Error where
  start := .header
  next s out := do inMessage (← nextWithin reaches rules past 0 s out)
  budget left _ := left

/-- "Append 4 octets of 0x00 0x00 0xff 0xff to the tail end of the payload of the message" (§7.2.2). -/
def tail : ByteArray := Gen.Deflate.Messages.tail

/-- What the payload of a message decodes to after a window. "An endpoint uses the following algorithm to decompress a message.
1. Append 4 octets of 0x00 0x00 0xff 0xff to the tail end of the payload of the message. 2. Decompress the resulting data using
DEFLATE" (§7.2.2). The payload is a message when its blocks, with the four octets, end where it does; `used` counts these too.

"An endpoint fragments a compressed message by splitting the result of running this algorithm. Even when only part of the payload
is available, a fragment can be built by compressing the available data and choosing the block type appropriately so that the end
of the resulting compressed data is aligned at a byte boundary. Note that for non-final fragments, the removal of 0x00 0x00 0xff
0xff MUST NOT be done" (§7.2.1): the payload is that of all fragments, and a run over the first of them goes on with the next
(`Format.decode_more`). -/
def message (payload : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (agreement : Agreement := {})
    (window : ByteArray := .empty) : Decoded Error :=
  (blocks agreement.reaches rules window).decodeAll (· matches .header) (payload ++ tail) limits

/-- The run over some more pieces of a payload, each when it is there. -/
def goOnWith (F : Format State Error) (limits : Limits) : (data : ByteArray) → (stop : Stop State Error) → (pieces : List ByteArray) →
    ByteArray × Stop State Error
  | data, stop, [] => (data, stop)
  | data, stop, piece :: pieces => goOnWith F limits (data ++ piece) (stop.goOn F limits (data ++ piece)) pieces

/-- What a message decodes to that comes in fragments, each of which is decompressed when it is there. The four octets follow the last one.
`fragments_are_one` says that this is `message` of the whole payload. -/
def message.ofFragments (fragments : List ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (agreement : Agreement := {})
    (window : ByteArray := .empty) : Decoded Error :=
  let F := blocks agreement.reaches rules window
  let (data, stop) := goOnWith F limits .empty (F.runFrom limits .empty 0 .empty F.start) (fragments ++ [tail])
  let isWhole := match stop.why with
    | .needsInput => stop.state matches .header && 0 < stop.pos && stop.pos = 8 * data.size
    | _ => false
  ⟨stop.out, (stop.pos + 7) / 8, if isWhole then .done else stop.why⟩

/-- The window for the message after one that has `output`: the last bytes of everything before it, or nothing. "If the "agreed
parameters" contain the "server_no_context_takeover" extension parameter, the client MAY decompress each new message with an empty
LZ77 sliding window. Otherwise, the client MUST decompress each new message using the LZ77 sliding window used to process the last
compressed message. If the "agreed parameters" contain the "client_no_context_takeover" extension parameter, the server MAY
decompress each new message with an empty LZ77 sliding window. Otherwise, the server MUST decompress each new message using the LZ77
sliding window used to process the last compressed message. Note that even if the client has included the "client_no_context_takeover"
extension parameter in its offer, the server MUST decompress each new message using the LZ77 sliding window used to process the last
compressed message if the "agreed parameters" don't contain the "client_no_context_takeover" extension parameter. The client-to-server
"client_no_context_takeover" extension parameter is just a hint for the server to build an extension negotiation response" (§7.2.2). -/
def Agreement.next (a : Agreement) (window output : ByteArray) : ByteArray :=
  if a.noTakeover then .empty
  else
    let past := window ++ output
    past.extract (past.size - a.window) past.size

/-- What some messages of one side decode to, one after the other, when `read` decodes one of them after a window: the compressed ones. "Note that even if some uncompressed
messages (with the RSV1 bit unset) are inserted between the two "Hello" messages, they don't affect the LZ77 sliding window"
(§7.2.3.2). -/
def messagesBy {α : Type} (read : α → (window : ByteArray) → Decoded Error) (agreement : Agreement) : (window : ByteArray) → (payloads : List α) → List (Decoded Error)
  | _, [] => []
  | window, payload :: payloads =>
    let d := read payload window
    d :: messagesBy read agreement (agreement.next window d.output) payloads

/-- The same for payloads that are there as a whole. For payloads in fragments `message.ofFragments` reads one, and gives the same (`fragments_are_one`). -/
def messages (limits : Limits) (rules : Rules) (agreement : Agreement) : (window : ByteArray) → (payloads : List ByteArray) → List (Decoded Error) :=
  messagesBy (fun payload window => message payload limits rules agreement window) agreement

/-! ## The laws -/

open Reader

theorem moves_blocks (reaches : Nat → Nat → Bool) (rules : Rules) (past : ByteArray) (s : State) (out : ByteArray) :
    ((blocks reaches rules past).next s out).Steady ∧ ((blocks reaches rules past).next s out).Eager := by
  show Reader.Steady (nextWithin reaches rules past 0 s out >>= _) ∧ Reader.Eager (nextWithin reaches rules past 0 s out >>= _)
  have steady (element : Next State) : (inMessage element).Steady := by unfold inMessage; steady
  exact ⟨steady_bind (steady_nextWithin reaches rules past 0 s out) steady,
    eager_bind (eager_nextWithin reaches rules past 0 s out) steady⟩

theorem lawful_blocks (reaches : Nat → Nat → Bool) (rules : Rules) (past : ByteArray) : (blocks reaches rules past).Lawful where
  steady s out := (moves_blocks reaches rules past s out).1.settled
  budget {s out data pos p s' pos'} hp h := by
    have := (moves_blocks reaches rules past s out).2 h
    have := (moves_blocks reaches rules past s out).1.inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

theorem blocks_go_on (reaches : Nat → Nat → Bool) (rules : Rules) (past : ByteArray) : (blocks reaches rules past).GoesOn := by
  intro s out data pos p pos' h
  obtain ⟨element, _, _, h⟩ := bind_ok (f := inMessage) h
  cases element with
  | more => cases h
  | last =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h

theorem goOnWith_run {F : Format State Error} (hF : F.Lawful) (limits : Limits) : ∀ (pieces : List ByteArray) (data : ByteArray),
    goOnWith F limits data (F.runFrom limits data 0 .empty F.start) pieces =
      (pieces.foldl (· ++ ·) data, F.runFrom limits (pieces.foldl (· ++ ·) data) 0 .empty F.start)
  | [], _ => rfl
  | piece :: pieces, data => by
    unfold goOnWith
    rw [← Format.decode_more hF data piece limits]
    exact goOnWith_run hF limits pieces (data ++ piece)

/-- spec 062 FR12: a message decodes to the same in fragments as in one piece, wherever they are cut. -/
theorem fragments_are_one (fragments : List ByteArray) (limits : Limits) (rules : Rules) (agreement : Agreement) (window : ByteArray) :
    message.ofFragments fragments limits rules agreement window =
      message (fragments.foldl (· ++ ·) .empty) limits rules agreement window := by
  have run := goOnWith_run (lawful_blocks agreement.reaches rules window) limits (fragments ++ [tail]) .empty
  rw [List.foldl_append] at run
  simp only [message.ofFragments, message, Format.decodeAll, run, List.foldl_cons, List.foldl_nil]
  generalize (blocks agreement.reaches rules window).runFrom limits _ 0 .empty _ = stop
  obtain ⟨why, pos, out, state⟩ := stop
  cases why <;> cases state <;> rfl

/-- spec 062 FR2, FR12: limits stop a message when it says more, and change nothing else. -/
theorem message_obeys (limits : Limits) (rules : Rules) (agreement : Agreement) (window : ByteArray) :
    Format.Obeys limits (fun _ _ => False) (message · limits rules agreement window) (message · {} rules agreement window) := by
  have h := Format.obeys_in_files (lawful_blocks agreement.reaches rules window) (· matches .header) limits _
    fun _ => (Format.obeys (lawful_blocks agreement.reaches rules window) (fun _ => rfl) limits).window
  exact ⟨fun hd => h.output hd, fun hd => h.ratio hd, h.window, fun data => h.cut (data ++ tail), fun hd => h.same hd⟩

/-! ### The window -/

/-- The last `n` bytes. -/
def last (n : Nat) (bytes : ByteArray) : ByteArray := bytes.extract (bytes.size - n) bytes.size

theorem last_size (n : Nat) (bytes : ByteArray) : (last n bytes).size = min n bytes.size := by
  unfold last
  rw [ByteArray.size_extract]
  omega

/-- A byte of the end is the one at its place in the whole. -/
theorem last_get {n : Nat} {bytes : ByteArray} (hn : n ≤ bytes.size) {i : Nat} (hi : i < n) :
    (last n bytes)[i]! = bytes[bytes.size - n + i]! := by
  have hl : i < (last n bytes).size := by rw [last_size]; omega
  rw [getElem!_pos (last n bytes) i hl, getElem!_pos bytes (bytes.size - n + i) (by omega)]
  exact ByteArray.getElem_extract ..

theorem copyFrom_last (past out : ByteArray) {n distance : Nat} (hd : distance ≤ n) (hn : n ≤ past.size) :
    ∀ (length : Nat) (bytes : ByteArray), copyFrom (last n past) out 0 distance length bytes =
      copyFrom past out 0 distance length bytes
  | 0, _ => rfl
  | length + 1, bytes => by
    unfold copyFrom
    have hs : (last n past).size = n := by rw [last_size]; omega
    rw [hs]
    have same : (if n + (out.size - 0) + bytes.size - distance < n then
          (last n past)[n + (out.size - 0) + bytes.size - distance]!
        else if n + (out.size - 0) + bytes.size - distance - n + 0 < out.size then
          out[n + (out.size - 0) + bytes.size - distance - n + 0]!
        else bytes[n + (out.size - 0) + bytes.size - distance - n + 0 - out.size]!) =
        if past.size + (out.size - 0) + bytes.size - distance < past.size then
          past[past.size + (out.size - 0) + bytes.size - distance]!
        else if past.size + (out.size - 0) + bytes.size - distance - past.size + 0 < out.size then
          out[past.size + (out.size - 0) + bytes.size - distance - past.size + 0]!
        else bytes[past.size + (out.size - 0) + bytes.size - distance - past.size + 0 - out.size]! := by
      by_cases hi : out.size + bytes.size < distance
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), last_get hn (by omega)]
        congr 1
        omega
      · have h1 : ¬ n + (out.size - 0) + bytes.size - distance < n := by omega
        have h2 : ¬ past.size + (out.size - 0) + bytes.size - distance < past.size := by omega
        have h3 : n + (out.size - 0) + bytes.size - distance - n + 0 =
          past.size + (out.size - 0) + bytes.size - distance - past.size + 0 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, h3]
    dsimp only
    rw [same, copyFrom_last past out hd hn length]

/-- An element is the same with only so much of what came before as a distance can reach. -/
theorem element_last {reaches : Nat → Nat → Bool} {n : Nat} (hr : ∀ l d, reaches l d = true → d ≤ n) (codes : Codes)
    (isLast : Bool) (past out : ByteArray) :
    element reaches codes isLast (last n past) 0 out = element reaches codes isLast past 0 out := by
  by_cases hn : past.size ≤ n
  · rw [show last n past = past by
      unfold last
      rw [show past.size - n = 0 by omega]
      exact ByteArray.extract_zero_size]
  have hn := Nat.le_of_lt (Nat.lt_of_not_le hn)
  unfold element
  refine bind_congr fun value => ?_
  cases value with
  | none => rfl
  | some value =>
    dsimp only
    split
    · rfl
    split
    · rfl
    generalize lengthOf value = found
    cases found with
    | none => rfl
    | some found =>
      refine bind_congr fun length => bind_congr fun code => ?_
      cases code with
      | none => rfl
      | some code =>
        dsimp only
        generalize distanceOf code = found
        cases found with
        | none => rfl
        | some found =>
          refine bind_congr fun distance => ?_
          split
          · rfl
          next hf =>
          split
          · rfl
          next hd =>
          have hf := hr _ _ (by simpa using hf)
          rw [copyFrom_last past out hf hn]
          have := last_size n past
          by_cases h : found.1 + distance ≤ past.size + (out.size - 0)
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- spec 062 FR12: the window that is kept is all that a message can reach: with everything that was decoded before it, the
message decodes to the same. -/
theorem window_is_all (payload past : ByteArray) (limits : Limits) (rules : Rules) (agreement : Agreement) :
    message payload limits rules agreement (last agreement.window past) = message payload limits rules agreement past := by
  have same : nextWithin agreement.reaches rules (last agreement.window past) 0 =
      nextWithin agreement.reaches rules past 0 := by
    funext s out
    cases s with
    | header => rfl
    | stored more isLast => rfl
    | coded codes isLast =>
      exact element_last (n := agreement.window) (fun _ d (h : decide (d ≤ agreement.window) = true) => of_decide_eq_true h)
        codes isLast past out
  unfold message blocks
  rw [same]

/-- The end of an output is that of its end and what follows. -/
theorem last_append (n : Nat) (a b : ByteArray) : last n (last n a ++ b) = last n (a ++ b) := by
  have hs := last_size n a
  -- An end that is farther than the last byte is the last byte.
  have capped (i : Nat) : a.extract i (a.size + b.size) = a.extract i a.size := by
    apply ByteArray.ext
    simp only [ByteArray.data_extract]
    rw [Array.extract_eq_extract_right, ByteArray.size_data]
    omega
  unfold last at hs ⊢
  rw [ByteArray.extract_append, ByteArray.extract_append, ByteArray.extract_extract, ByteArray.size_append, ByteArray.size_append,
    hs, capped, show min (a.size - n + (min n a.size + b.size)) a.size = a.size by omega,
    show a.size - n + (min n a.size + b.size - n) = a.size + b.size - n by omega]
  congr 2 <;> omega

theorem last_empty (n : Nat) : last n .empty = .empty := ByteArray.extract_eq_empty_iff.2 (Nat.zero_le _)

/-- What RFC 7692 §7.1.1 and §7.2.2 say of messages, whatever is kept between them: each is decoded with all output of the ones
before it, or with none when there is no takeover. -/
def messagesWithAll (limits : Limits) (rules : Rules) (agreement : Agreement) :
    (past : ByteArray) → (payloads : List ByteArray) → List (Decoded Error)
  | _, [] => []
  | past, payload :: payloads =>
    let d := message payload limits rules agreement past
    d :: messagesWithAll limits rules agreement (if agreement.noTakeover then .empty else past ++ d.output) payloads

/-- What spec 062 FR12 asks of a decoder of messages: that what it keeps between them is enough, and not more than was agreed. -/
def TakesOver (decode : Limits → Rules → Agreement → (window : ByteArray) → List ByteArray → List (Decoded Error)) : Prop :=
  ∀ limits rules agreement payloads past, decode limits rules agreement (last agreement.window past) payloads =
    messagesWithAll limits rules agreement past payloads

theorem messages_cons (limits : Limits) (rules : Rules) (agreement : Agreement) (window payload : ByteArray) (payloads : List ByteArray) :
    messages limits rules agreement window (payload :: payloads) = message payload limits rules agreement window ::
      messages limits rules agreement (agreement.next window (message payload limits rules agreement window).output) payloads := rfl

theorem messages_with_last (limits : Limits) (rules : Rules) (agreement : Agreement) :
    ∀ (payloads : List ByteArray) (past : ByteArray), messages limits rules agreement (last agreement.window past) payloads =
      messagesWithAll limits rules agreement past payloads
  | [], _ => rfl
  | payload :: payloads, past => by
    rw [messages_cons, messagesWithAll, window_is_all]
    refine congrArg _ ?_
    unfold Agreement.next
    split
    · exact (congrArg (messages limits rules agreement · payloads) (last_empty _).symm).trans
        (messages_with_last limits rules agreement payloads .empty)
    · exact (congrArg (messages limits rules agreement · payloads) (last_append _ _ _)).trans
        (messages_with_last limits rules agreement payloads _)

/-- spec 062 FR12: messages decode to what they decode to with all output before them. -/
theorem messages_take_over : TakesOver messages := messages_with_last

