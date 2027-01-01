import Net.Http.Http2Connection

/-!
# HTTP/2 flow control (RFC 9113, 6.9)

Proofs that the client of `Net.Http.Http2Connection` does not send DATA past the
connection or stream send window, that WINDOW_UPDATE of increment 0 or of an
overflowing increment is refused, and that received DATA is charged to the
receive windows or rejected with `FLOW_CONTROL_ERROR`.
-/

namespace Net
namespace Http2
namespace FlowProof

open Net.Http2

/-! ## Frames that `sendData` builds -/

/-- The DATA frame that `Connection.sendData` writes. -/
def sentFrame (sid : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat) : DataFrame :=
  { stream_identifier := sid, data, end_stream_flag := isEnd,
    padding := ⟨Array.replicate (padding.getD 0) 0⟩, pad_length := padding }

/-- Payload length counts data, padding, and the pad-length byte (RFC 9113, 6.1). -/
theorem payload_eq (frame : DataFrame) :
    frame.payload = frame.data.size + frame.padding.size + frame.pad_length.isSome.toNat :=
  rfl

theorem sentFrame_payload (sid : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat) :
    (sentFrame sid data isEnd padding).payload =
      data.size + padding.getD 0 + padding.isSome.toNat := by
  cases data
  simp [sentFrame, DataFrame.payload, ByteArray.size, Array.size_replicate]

theorem canSend_data (isClient : Bool) (state : State) (f g : DataFrame) :
    state.canSend isClient (.data f) = state.canSend isClient (.data g) := by
  cases state <;> rfl

/-! ## Windows as integers -/

theorem stream_id_of_find {own : Connection} {sid : Nat} {stream : Stream}
    (hs : own.stream? sid = some stream) : stream.id = sid := by
  have := List.find?_some hs
  simpa [Connection.stream?, decide_eq_true_eq] using this

theorem stream?_update (own : Connection) (stream stream' : Stream)
    (hs : own.stream? stream.id = some stream) (hid : stream'.id = stream.id) :
    (own.update stream').stream? stream.id = some stream' := by
  unfold Connection.stream? Connection.update at *
  rw [List.find?_map]
  have hp : ((fun x : Stream => decide (x.id = stream.id)) ∘
      fun other => if other.id = stream.id then stream' else other) =
      (fun x : Stream => decide (x.id = stream.id)) := by
    funext other
    by_cases h : other.id = stream.id
    · simp [h, hid]
    · simp [h]
  simp [hp, hs, hid]

/-- A positive length that fits in `(min a b).toNat` fits in both integer windows. -/
theorem le_windows_of_toNat {n : Nat} {a b : Int}
    (hpos : n ≠ 0) (hle : n ≤ (min a b).toNat) :
    (n : Int) ≤ a ∧ (n : Int) ≤ b := by
  have hnz : (min a b).toNat ≠ 0 := by
    intro hz
    exact hpos (Nat.eq_zero_of_le_zero (by simpa [hz] using hle))
  have hmin : 0 < min a b :=
    Int.not_le.mp (fun hle0 => hnz ((Int.toNat_eq_zero).mpr hle0))
  have hn : (n : Int) ≤ min a b := (Int.le_toNat (Int.le_of_lt hmin)).mp hle
  exact ⟨Int.le_trans hn (Int.min_le_left a b), Int.le_trans hn (Int.min_le_right a b)⟩

theorem not_lt_le {a b : Int} (h : ¬ a < b) : b ≤ a :=
  Int.not_lt.mp h

/-! ## `room` -/

theorem room_none {own : Connection} {sid : Nat} (h : own.stream? sid = none) :
    own.room sid = 0 := by
  simp [Connection.room, h]

theorem room_of_stream {own : Connection} {sid : Nat} {stream : Stream}
    (hs : own.stream? sid = some stream)
    (hcan : stream.state.canSend true (.data { stream_identifier := sid, data := .empty }) = true) :
    own.room sid = min (min own.sendWindow stream.sendWindow).toNat own.peer.maxFrameSize := by
  have hcan' :
      stream.state.canSend true
        (.data { stream_identifier := sid, data := .empty, pad_length := none }) = true := by
    simpa [canSend_data] using hcan
  simp [Connection.room, hs, hcan']

theorem room_le_maxFrameSize (own : Connection) (sid : Nat) :
    own.room sid ≤ own.peer.maxFrameSize := by
  unfold Connection.room
  cases hs : own.stream? sid with
  | none => exact Nat.zero_le _
  | some stream =>
    cases hcan : stream.state.canSend true
        (.data { stream_identifier := sid, data := .empty, pad_length := none }) with
    | false => simp [hcan]
    | true =>
      simp [hcan]
      exact Nat.min_le_right _ _

/-! ## Sending DATA -/

/-- A successful `sendData` names the stream, respects the room check (or the empty
`END_STREAM` exception), and subtracts the payload from the connection send window. -/
theorem sendData_ok
    (own : Connection) (sid : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat)
    (own' : Connection) (frames : List Frame)
    (h : own.sendData sid data isEnd padding = some (own', frames)) :
    ∃ stream,
      own.stream? sid = some stream ∧
      own.isClosed = false ∧
      stream.state.canSend true (Frame.data (sentFrame sid data isEnd padding)) = true ∧
      padding.all (fun n => n < 256) = true ∧
      ((sentFrame sid data isEnd padding).payload ≤ own.room sid ∨
        ((sentFrame sid data isEnd padding).payload = 0 ∧ isEnd = true)) ∧
      frames = [Frame.data (sentFrame sid data isEnd padding)] ∧
      own'.sendWindow = own.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) ∧
      (own'.stream? sid).map (·.sendWindow) =
        some (stream.sendWindow - ((sentFrame sid data isEnd padding).payload : Int)) := by
  change (own.stream? sid).bind _ = some (own', frames) at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨stream, hs, h⟩ := h
  dsimp at h
  change
    ((guard
          ((!own.isClosed &&
                State.canSend true stream.state (Frame.data (sentFrame sid data isEnd padding)) &&
              Option.all (fun x => decide (x < 256)) padding) =
            true) : Option Unit).bind
      fun _ =>
      (guard
            ((decide ((sentFrame sid data isEnd padding).payload ≤ own.room sid) ||
                decide ((sentFrame sid data isEnd padding).payload = 0) && isEnd) =
              true) : Option Unit).bind
        fun _ =>
        some
          ({ own with
              sendWindow :=
                own.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) }.update
              { stream with
                state := if isEnd = true then (stream.state.after .sendEnd).getD stream.state else stream.state
                sendWindow :=
                  stream.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) },
            [Frame.data (sentFrame sid data isEnd padding)])) =
    some (own', frames) at h
  cases hg1 : (!own.isClosed &&
      stream.state.canSend true (Frame.data (sentFrame sid data isEnd padding)) &&
      padding.all (fun n => decide (n < 256))) with
  | false =>
    simp [guard, hg1, failure, Option.bind_none] at h
  | true =>
    simp [guard, hg1, Option.bind_some] at h
    cases hg2 : (decide ((sentFrame sid data isEnd padding).payload ≤ own.room sid) ||
        decide ((sentFrame sid data isEnd padding).payload = 0) && isEnd) with
    | false =>
      have : ¬ ((sentFrame sid data isEnd padding).payload ≤ own.room sid ∨
          (sentFrame sid data isEnd padding).payload = 0 ∧ isEnd = true) := by
        simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hg2
      simp [this, failure, Option.bind_none] at h
    | true =>
      have hg2p : (sentFrame sid data isEnd padding).payload ≤ own.room sid ∨
          (sentFrame sid data isEnd padding).payload = 0 ∧ isEnd = true := by
        simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hg2
      simp [hg2p, Option.bind_some] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Bool.and_eq_true] at hg1
      have hid : stream.id = sid := stream_id_of_find hs
      have hs' : ({ own with
            sendWindow := own.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) }).stream?
            stream.id = some stream := by
        simpa [Connection.stream?, hid] using hs
      have hupd :=
        stream?_update
          { own with sendWindow := own.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) }
          stream
          { stream with
            state := if isEnd = true then (stream.state.after .sendEnd).getD stream.state else stream.state
            sendWindow := stream.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) }
          hs'
          (by simp)
      refine ⟨stream, hs, ?_, hg1.1.2, hg1.2, hg2p, rfl, ?_, ?_⟩
      · cases hc : own.isClosed
        · rfl
        · simp [hc] at hg1
      · rfl
      · -- `stream?` looks up `sid`, and `stream.id = sid`
        have : ({ own with
              sendWindow := own.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) }.update
            { stream with
              state := if isEnd = true then (stream.state.after .sendEnd).getD stream.state else stream.state
              sendWindow :=
                stream.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) }).stream? sid =
            some { stream with
              state := if isEnd = true then (stream.state.after .sendEnd).getD stream.state else stream.state
              sendWindow :=
                stream.sendWindow - ((sentFrame sid data isEnd padding).payload : Int) } := by
          simpa [hid] using hupd
        simp [this]

/-- Positive DATA that `sendData` emits fits in both send windows and in `MAX_FRAME_SIZE`. -/
theorem sendData_respects_windows
    (own : Connection) (sid : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat)
    (own' : Connection) (frames : List Frame)
    (h : own.sendData sid data isEnd padding = some (own', frames)) :
    ∃ stream frame,
      own.stream? sid = some stream ∧
      frame = sentFrame sid data isEnd padding ∧
      frames = [Frame.data frame] ∧
      own'.sendWindow = own.sendWindow - (frame.payload : Int) ∧
      (own'.stream? sid).map (·.sendWindow) = some (stream.sendWindow - (frame.payload : Int)) ∧
      (frame.payload = 0 ∨
        frame.payload ≤ own.peer.maxFrameSize ∧
          (frame.payload : Int) ≤ own.sendWindow ∧
          (frame.payload : Int) ≤ stream.sendWindow) := by
  obtain ⟨stream, hs, _, hcan, _, hroom, hframes, hwin, hstream⟩ :=
    sendData_ok own sid data isEnd padding own' frames h
  refine ⟨stream, sentFrame sid data isEnd padding, hs, rfl, hframes, hwin, hstream, ?_⟩
  by_cases hz : (sentFrame sid data isEnd padding).payload = 0
  · exact Or.inl hz
  · have hle : (sentFrame sid data isEnd padding).payload ≤ own.room sid := by
      cases hroom with
      | inl hle => exact hle
      | inr hex => exact (hz hex.1).elim
    have hcanEmpty :
        stream.state.canSend true (.data { stream_identifier := sid, data := .empty }) = true := by
      rw [canSend_data true stream.state { stream_identifier := sid, data := .empty }
        (sentFrame sid data isEnd padding)]
      exact hcan
    have hroomEq := room_of_stream hs hcanEmpty
    have hleRoom : (sentFrame sid data isEnd padding).payload ≤
        min (min own.sendWindow stream.sendWindow).toNat own.peer.maxFrameSize := by
      simpa [hroomEq] using hle
    have hleWin : (sentFrame sid data isEnd padding).payload ≤
        (min own.sendWindow stream.sendWindow).toNat :=
      Nat.le_trans hleRoom (Nat.min_le_left _ _)
    have hleMax : (sentFrame sid data isEnd padding).payload ≤ own.peer.maxFrameSize :=
      Nat.le_trans hleRoom (Nat.min_le_right _ _)
    have hw := le_windows_of_toNat hz hleWin
    exact Or.inr ⟨hleMax, hw.1, hw.2⟩

/-- DATA longer than `room` is refused, unless it is the empty `END_STREAM` frame. -/
theorem sendData_none_of_exceeds_room
    (own : Connection) (sid : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat)
    (hgt : own.room sid < (sentFrame sid data isEnd padding).payload)
    (hne : ¬ ((sentFrame sid data isEnd padding).payload = 0 ∧ isEnd = true)) :
    own.sendData sid data isEnd padding = none := by
  cases h : own.sendData sid data isEnd padding with
  | none => rfl
  | some pair =>
    obtain ⟨own', frames⟩ := pair
    obtain ⟨_, _, _, _, _, hroom, _⟩ := sendData_ok own sid data isEnd padding own' frames h
    cases hroom with
    | inl hle => exact (Nat.not_lt_of_ge hle hgt).elim
    | inr hex => exact (hne hex).elim

/-- A concrete open stream with window 10 can send 2 octets and cannot send 11. -/
def demoStream : Stream :=
  { id := 1, state := .open, sendWindow := 10, receiveWindow := 65535,
    inbound := { method := "POST".toUTF8 } }

def demo : Connection :=
  { streams := [demoStream], sendWindow := 10, theirs := some {}, lastOwn := 1 }

theorem sendData_demo_ok : (demo.sendData 1 "hi".toUTF8 false).isSome = true := by
  decide

theorem sendData_demo_refuses : demo.sendData 1 "0123456789a".toUTF8 false = none := by
  decide

/-! ## WINDOW_UPDATE received -/

theorem takeWindow_connection_zero (own : Connection) :
    own.takeWindow 0 0 = own.fail ErrorCode.PROTOCOL_ERROR := by
  simp [Connection.takeWindow]

theorem takeWindow_connection_overflow (own : Connection) (increment : Nat)
    (h0 : increment ≠ 0) (hov : largestWindow < own.sendWindow + (increment : Int)) :
    own.takeWindow 0 increment = own.fail ErrorCode.FLOW_CONTROL_ERROR := by
  simp [Connection.takeWindow, h0, hov]

theorem takeWindow_connection_ok (own : Connection) (increment : Nat)
    (h0 : increment ≠ 0) (hov : ¬ largestWindow < own.sendWindow + (increment : Int)) :
    (own.takeWindow 0 increment).1.sendWindow = own.sendWindow + increment ∧
      (own.takeWindow 0 increment).1.sendWindow ≤ largestWindow := by
  simp [Connection.takeWindow, h0, hov]
  exact not_lt_le hov

theorem takeWindow_stream_zero (own : Connection) (stream : Stream) (sid : Nat)
    (hne : sid ≠ 0) (hs : own.stream? sid = some stream) :
    own.takeWindow sid 0 = own.failed (.stream sid ErrorCode.PROTOCOL_ERROR) := by
  simp [Connection.takeWindow, hne, hs]

theorem takeWindow_stream_overflow (own : Connection) (stream : Stream) (sid increment : Nat)
    (hne : sid ≠ 0) (hs : own.stream? sid = some stream) (h0 : increment ≠ 0)
    (hov : largestWindow < stream.sendWindow + (increment : Int)) :
    own.takeWindow sid increment = own.failed (.stream sid ErrorCode.FLOW_CONTROL_ERROR) := by
  simp [Connection.takeWindow, hne, hs, h0, hov]

theorem takeWindow_stream_ok (own : Connection) (stream : Stream) (sid increment : Nat)
    (hne : sid ≠ 0) (hs : own.stream? sid = some stream) (h0 : increment ≠ 0)
    (hov : ¬ largestWindow < stream.sendWindow + (increment : Int)) :
    ((own.takeWindow sid increment).1.stream? sid).map (·.sendWindow) =
      some (stream.sendWindow + increment) ∧
      stream.sendWindow + (increment : Int) ≤ largestWindow := by
  have hid : stream.id = sid := stream_id_of_find hs
  simp [Connection.takeWindow, hne, hs, h0, hov]
  have hs' : own.stream? stream.id = some stream := by simpa [hid] using hs
  have hupd := stream?_update own stream
    { stream with sendWindow := stream.sendWindow + increment } hs' (by simp)
  constructor
  · simpa [hid] using congrArg (Option.map (·.sendWindow)) hupd
  · exact not_lt_le hov

/-! ## WINDOW_UPDATE sent -/

theorem giveRoom_zero (own : Connection) (id : Option Nat) :
    own.giveRoom id 0 = none := by
  simp [Connection.giveRoom]

theorem giveRoom_closed (own : Connection) (id : Option Nat) (increment : Nat)
    (h : own.isClosed = true) : own.giveRoom id increment = none := by
  simp [Connection.giveRoom, h]

theorem giveRoom_connection_overflow (own : Connection) (increment : Nat)
    (hopen : own.isClosed = false) (h0 : increment ≠ 0)
    (hov : largestWindow < own.receiveWindow + (own.owed : Int) + increment ∨
      largestWindow < (own.owed : Int) + increment) :
    own.giveRoom none increment = none := by
  unfold Connection.giveRoom
  have hfirst : (own.isClosed || decide (increment = 0)) = false := by
    simp [hopen, h0]
  rw [hfirst]
  simp
  cases hov with
  | inl h =>
    intro hle
    exact (Int.not_le.mpr h (by simpa [Int.add_assoc] using hle)).elim
  | inr h =>
    intro _ hle
    exact (Int.not_le.mpr h (by simpa [Int.add_assoc] using hle)).elim

theorem giveRoom_connection_ok (own own' : Connection) (frames : List Frame) (increment : Nat)
    (h : own.giveRoom none increment = some (own', frames)) :
    increment ≠ 0 ∧ own.isClosed = false ∧
      own.receiveWindow + (own.owed : Int) + increment ≤ largestWindow ∧
      (own.owed : Int) + increment ≤ largestWindow ∧
      own'.receiveWindow ≤ largestWindow := by
  unfold Connection.giveRoom at h
  split at h
  · cases h
  · rename_i hc
    have hopen : own.isClosed = false := by
      cases hcl : own.isClosed <;> simp [hcl] at hc ⊢
    have h0 : increment ≠ 0 := by
      cases hd : decide (increment = 0) <;> simp [hd] at hc
      · exact of_decide_eq_false hd
    simp at h
    obtain ⟨⟨hle1, hle2⟩, h⟩ := h
    have hle1' : own.receiveWindow + ↑own.owed + ↑increment ≤ largestWindow := by
      simpa [Int.add_assoc] using hle1
    have hle2' : ↑own.owed + ↑increment ≤ largestWindow := by
      simpa using hle2
    split at h
    · cases h
      dsimp
      have hnn : (0 : Int) ≤ ↑own.owed + ↑increment :=
        Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      exact ⟨h0, hopen, hle1', hle2',
        Int.le_trans (Int.le_add_of_nonneg_right hnn) (by simpa [Int.add_assoc] using hle1')⟩
    · cases h
      dsimp
      exact ⟨h0, hopen, hle1', hle2', by simpa [Int.add_assoc] using hle1'⟩

/-! ## DATA received -/

theorem countData_overflow (own : Connection) (size : Nat)
    (h : own.receiveWindow < (size : Int)) :
    own.countData size = own.fail ErrorCode.FLOW_CONTROL_ERROR := by
  simp [Connection.countData, h]

theorem countData_ok (own : Connection) (size : Nat)
    (h : ¬ own.receiveWindow < (size : Int)) :
    (own.countData size).1.receiveWindow = own.receiveWindow - size ∧
      (size : Int) ≤ own.receiveWindow := by
  simp [Connection.countData, h]
  exact not_lt_le h

theorem takeData_dropped (own : Connection) (frame : DataFrame) :
    own.takeData frame true = own.countData frame.payload := by
  simp [Connection.takeData]

theorem takeData_missing_stream (own : Connection) (frame : DataFrame)
    (hs : own.stream? frame.stream_identifier = none) :
    own.takeData frame false = own.countData frame.payload := by
  simp [Connection.takeData, hs]

/-- If both receive windows have room and the payload is accepted as content, both
windows shrink by the full DATA payload, including padding. -/
theorem takeData_accepts
    (own : Connection) (frame : DataFrame) (stream : Stream) (inbound : Inbound) (part : Part)
    (hs : own.stream? frame.stream_identifier = some stream)
    (hstream : ¬ stream.receiveWindow < (frame.payload : Int))
    (hdata : stream.inbound.data frame.data = .ok (inbound, part))
    (hconn : ¬ own.receiveWindow < (frame.payload : Int))
    (hend : frame.end_stream_flag = false) :
    (own.takeData frame false).1.receiveWindow = own.receiveWindow - frame.payload ∧
      ((own.takeData frame false).1.stream? frame.stream_identifier).map (·.receiveWindow) =
        some (stream.receiveWindow - frame.payload) ∧
      (frame.payload : Int) ≤ own.receiveWindow ∧
      (frame.payload : Int) ≤ stream.receiveWindow := by
  have hid : stream.id = frame.stream_identifier := stream_id_of_find hs
  have hwin : (own.takeData frame false).1.receiveWindow = own.receiveWindow - frame.payload := by
    unfold Connection.takeData
    simp [hs, hstream, hdata, hconn, hend]
    unfold andThen
    simp
  have hs' :
      (own.takeData frame false).1.stream? stream.id =
        some { stream with inbound, receiveWindow := stream.receiveWindow - frame.payload } := by
    unfold Connection.takeData
    simp [hs, hstream, hdata, hconn, hend]
    unfold andThen
    simp
    have h1 := stream?_update own stream
      { stream with inbound, receiveWindow := stream.receiveWindow - frame.payload }
      (by simpa [Connection.stream?, hid] using hs) (by simp)
    simpa [Connection.stream?] using h1
  refine ⟨hwin, ?_, not_lt_le hconn, not_lt_le hstream⟩
  simpa [hid] using congrArg (Option.map (·.receiveWindow)) hs'

theorem takeData_stream_overflow
    (own : Connection) (frame : DataFrame) (stream : Stream)
    (hs : own.stream? frame.stream_identifier = some stream)
    (hov : stream.receiveWindow < (frame.payload : Int)) :
    own.takeData frame false =
      andThen (own.countData frame.payload) (·.failed (.stream frame.stream_identifier ErrorCode.FLOW_CONTROL_ERROR)) := by
  simp [Connection.takeData, hs, hov]

theorem takeData_connection_overflow
    (own : Connection) (frame : DataFrame) (stream : Stream) (inbound : Inbound) (part : Part)
    (hs : own.stream? frame.stream_identifier = some stream)
    (hstream : ¬ stream.receiveWindow < (frame.payload : Int))
    (hdata : stream.inbound.data frame.data = .ok (inbound, part))
    (hconn : own.receiveWindow < (frame.payload : Int)) :
    own.takeData frame false = own.fail ErrorCode.FLOW_CONTROL_ERROR := by
  simp [Connection.takeData, hs, hstream, hdata, hconn]

/-! ## SETTINGS and the initial window -/

theorem initialWindowSize_too_large (isFromServer : Bool) (own : Settings) (v : Nat)
    (h : 2 ^ 31 - 1 < v) :
    Settings.apply isFromServer own { identifier := SettingId.INITIAL_WINDOW_SIZE, value := v } =
      .error ErrorCode.FLOW_CONTROL_ERROR := by
  simp [Settings.apply, SettingId.INITIAL_WINDOW_SIZE, SettingId.HEADER_TABLE_SIZE,
    SettingId.ENABLE_PUSH, SettingId.MAX_CONCURRENT_STREAMS, h]

theorem initialWindowSize_max_ok (isFromServer : Bool) (own : Settings) :
    Settings.apply isFromServer own
        { identifier := SettingId.INITIAL_WINDOW_SIZE, value := 2 ^ 31 - 1 } =
      .ok { own with initialWindowSize := 2 ^ 31 - 1 } := by
  simp [Settings.apply, SettingId.INITIAL_WINDOW_SIZE, SettingId.HEADER_TABLE_SIZE,
    SettingId.ENABLE_PUSH, SettingId.MAX_CONCURRENT_STREAMS]

theorem largestWindow_eq : largestWindow = (2 ^ 31 - 1 : Int) :=
  rfl

/-- Peer `SETTINGS_INITIAL_WINDOW_SIZE` that would push a stream send window past
`2^31-1` is a connection error. The connection window itself is unchanged. -/
theorem takeSettings_window_overflow
    (own : Connection) (all : List Setting) (now : Settings)
    (hap : own.peer.applyAll true all = .ok now)
    (hkeep : ¬ (own.theirs.isSome &&
      (own.peer.enableConnectProtocol && !now.enableConnectProtocol ||
        own.peer.noPriorities != now.noPriorities)))
    (hov : (own.streams.map fun stream =>
        if stream.state = .closed then stream
        else { stream with sendWindow := stream.sendWindow +
          ((now.initialWindowSize : Int) - own.peer.initialWindowSize) }).any
        (fun stream => largestWindow < stream.sendWindow) = true) :
    own.takeSettings all = own.fail ErrorCode.FLOW_CONTROL_ERROR := by
  simp [Connection.takeSettings, hap, hkeep, hov]

theorem takeSettings_preserves_connection_window
    (own : Connection) (all : List Setting) (now : Settings)
    (hap : own.peer.applyAll true all = .ok now)
    (hkeep : ¬ (own.theirs.isSome &&
      (own.peer.enableConnectProtocol && !now.enableConnectProtocol ||
        own.peer.noPriorities != now.noPriorities)))
    (hok : (own.streams.map fun stream =>
        if stream.state = .closed then stream
        else { stream with sendWindow := stream.sendWindow +
          ((now.initialWindowSize : Int) - own.peer.initialWindowSize) }).any
        (fun stream => largestWindow < stream.sendWindow) = false) :
    (own.takeSettings all).1.sendWindow = own.sendWindow := by
  simp [Connection.takeSettings, hap, hkeep, hok]

/-! ## SETTINGS acknowledgment and the initial window -/

theorem takeAcknowledgment_receive_overflow
    (own : Connection) (now : Settings) (more : List Settings)
    (hsent : own.sent = now :: more)
    (hov : (own.streams.map fun stream =>
        if stream.state = .closed then stream
        else { stream with
          receiveWindow := stream.receiveWindow +
            ((now.initialWindowSize : Int) - own.ours.initialWindowSize),
          receiveSize := stream.receiveSize +
            ((now.initialWindowSize : Int) - own.ours.initialWindowSize) }).any
        (fun stream => largestWindow < stream.receiveWindow) = true) :
    own.takeAcknowledgment = own.fail ErrorCode.FLOW_CONTROL_ERROR := by
  simp [Connection.takeAcknowledgment, hsent, hov]

/-- After a stream receive window is already `2^31-1`, acknowledging a larger
`SETTINGS_INITIAL_WINDOW_SIZE` fails the connection with `FLOW_CONTROL_ERROR`. -/
def ackOverflowStream : Stream :=
  { id := 1, state := .open, sendWindow := 65535, receiveWindow := largestWindow,
    receiveSize := largestWindow, inbound := { method := "POST".toUTF8 } }

def ackOverflow : Connection :=
  { sent := [{ initialWindowSize := 65536 }], streams := [ackOverflowStream], lastOwn := 1 }

theorem takeAcknowledgment_overflow_fails :
    ackOverflow.takeAcknowledgment = ackOverflow.fail ErrorCode.FLOW_CONTROL_ERROR := by
  decide

/-! ## The windows that we give -/

/-- No stream has a receive window above `2^31-1`, and none gets one when the peer acknowledges what we have sent. -/
structure Fits (own : Connection) : Prop where
  now : ∀ stream ∈ own.streams, stream.receiveWindow ≤ largestWindow
  later : ∀ stream ∈ own.streams, stream.state ≠ .closed → ∀ settings ∈ own.sent,
    stream.receiveWindow + ((settings.initialWindowSize : Int) - own.ours.initialWindowSize) ≤ largestWindow

/-- A connection begins so. -/
theorem fits_start {choices : Choices} {settings : List Setting} {own : Connection} {bytes : Bytes}
    (h : Connection.start choices settings = some (own, bytes)) : Fits own := by
  unfold Connection.start at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    have same : own = { choices, sent := [_], settingsSent := 1 } := (congrArg Prod.fst (Option.some.inj h)).symm
    subst same
    exact ⟨fun _ mem => absurd mem List.not_mem_nil, fun _ mem => absurd mem List.not_mem_nil⟩
  · cases h

/-- What `stillToCome` says is not less than any of the changes that are on their way, and not less than none. -/
theorem le_stillToCome (own : Connection) :
    0 ≤ own.stillToCome ∧ ∀ settings ∈ own.sent,
      (settings.initialWindowSize : Int) - own.ours.initialWindowSize ≤ own.stillToCome := by
  have loop (all : List Settings) (most : Int) :
      most ≤ all.foldl (fun most now => max most ((now.initialWindowSize : Int) - own.ours.initialWindowSize)) most ∧
        ∀ settings ∈ all, (settings.initialWindowSize : Int) - own.ours.initialWindowSize ≤
          all.foldl (fun most now => max most ((now.initialWindowSize : Int) - own.ours.initialWindowSize)) most := by
    induction all generalizing most with
    | nil => exact ⟨Int.le_refl _, nofun⟩
    | cons first more ih =>
      obtain ⟨least, each⟩ := ih (max most ((first.initialWindowSize : Int) - own.ours.initialWindowSize))
      refine ⟨Int.le_trans (Int.le_max_left ..) least, fun settings mem => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact Int.le_trans (Int.le_max_right ..) least
      · exact each settings mem
  exact loop own.sent 0

/-- New settings of ours leave it so (RFC 9113, 6.9.2). -/
theorem changeSettings_fits {own own' : Connection} {settings : List Setting} {frames : List Frame} (fits : Fits own)
    (h : own.changeSettings settings = some (own', frames)) : Fits own' := by
  unfold Connection.changeSettings at h
  dsimp only at h
  split at h
  · cases h
  · rename_i now _
    split at h
    · cases h
    · rename_i allowed
      cases h
      refine ⟨fits.now, fun stream mem isOpen settings mem' => ?_⟩
      rcases List.mem_append.1 mem' with mem' | mem'
      · exact fits.later stream mem isOpen settings mem'
      · cases List.mem_singleton.1 mem'
        simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and, Bool.and_eq_true,
          decide_eq_true_eq] at allowed
        have := allowed.2 stream mem (by simpa using isOpen)
        dsimp only
        omega

/-- More room for a stream leaves it so (RFC 9113, 6.9.1). -/
theorem giveRoom_fits {own own' : Connection} {id : Option Nat} {increment : Nat} {frames : List Frame} (fits : Fits own)
    (h : own.giveRoom id increment = some (own', frames)) : Fits own' := by
  -- One stream in the place of another, with a window that has room for what is on its way.
  have put (stream : Stream) (least : stream.receiveWindow + own.stillToCome ≤ largestWindow) : Fits (own.update stream) := by
    obtain ⟨some, each⟩ := le_stillToCome own
    refine ⟨fun other mem => ?_, fun other mem isOpen settings mem' => ?_⟩ <;>
      obtain ⟨before, was, rfl⟩ := List.mem_map.1 mem <;> split
    · omega
    · exact fits.now before was
    · have := each settings mem'
      change stream.receiveWindow + ((settings.initialWindowSize : Int) - own.ours.initialWindowSize) ≤ largestWindow
      omega
    · rename_i other
      exact fits.later before was (by simpa [other] using isOpen) settings mem'
  unfold Connection.giveRoom at h
  split at h
  · cases h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h <;> cases h <;> exact ⟨fits.now, fits.later⟩
    · obtain ⟨stream, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      obtain ⟨_, allowed, h⟩ := Option.bind_eq_some_iff.1 h
      by_cases room : stream.receiveWindow + ((stream.owed + increment : Nat) : Int) + own.stillToCome ≤ largestWindow
      · split at h <;> cases h
        · exact put _ (by dsimp only; omega)
        · exact put _ (by dsimp only; omega)
      · simp only [guard, decide_eq_false room, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] at allowed
        cases allowed

/-- And so an acknowledgment is never that error: the connection goes on (RFC 9113, 6.5.3 and 6.9.2). -/
theorem takeAcknowledgment_fits {own : Connection} {now : Settings} {more : List Settings} (fits : Fits own)
    (sent : own.sent = now :: more) :
    Fits own.takeAcknowledgment.1 ∧ own.takeAcknowledgment.1.isClosed = own.isClosed ∧ own.takeAcknowledgment.2 = ([], []) := by
  let after (stream : Stream) : Stream := if stream.state = .closed then stream else
    { stream with receiveWindow := stream.receiveWindow + ((now.initialWindowSize : Int) - own.ours.initialWindowSize)
                  receiveSize := stream.receiveSize + ((now.initialWindowSize : Int) - own.ours.initialWindowSize) }
  have least : ∀ stream ∈ own.streams.map after, stream.receiveWindow ≤ largestWindow := by
    intro stream mem
    obtain ⟨before, was, rfl⟩ := List.mem_map.1 mem
    simp only [after]
    split
    · exact fits.now before was
    · rename_i isOpen
      exact fits.later before was isOpen now (sent ▸ List.mem_cons_self)
  have none : ((own.streams.map after).any fun stream => decide (largestWindow < stream.receiveWindow)) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq, Int.not_lt]
    exact least
  simp only [Connection.takeAcknowledgment, sent]
  rw [show (own.streams.map fun stream => if stream.state = .closed then stream else
    { stream with receiveWindow := stream.receiveWindow + ((now.initialWindowSize : Int) - own.ours.initialWindowSize)
                  receiveSize := stream.receiveSize + ((now.initialWindowSize : Int) - own.ours.initialWindowSize) }) =
      own.streams.map after from rfl, none]
  simp only [Bool.false_eq_true, ite_false, and_true]
  refine ⟨least, fun stream mem isOpen settings mem' => ?_⟩
  obtain ⟨before, was, rfl⟩ := List.mem_map.1 mem
  simp only [after] at isOpen ⊢
  split at isOpen
  · rename_i isClosed
    exact absurd isClosed isOpen
  · rename_i isOpen'
    have := fits.later before was isOpen' settings (sent ▸ List.mem_cons_of_mem _ mem')
    simp only [isOpen', ite_false]
    omega

end FlowProof
end Http2

/-- spec 069 FR23: no endpoint sends past the window the peer gave, on a stream or a connection.

The HTTP/2 client of `Net.Http.Http2Connection` refuses DATA whose payload exceeds
the connection send window, the stream send window, or `SETTINGS_MAX_FRAME_SIZE`
(RFC 9113, 6.9.1), counting padding in the payload (RFC 9113, 6.1). A successful
send subtracts that payload from both send windows. WINDOW_UPDATE with increment 0
is `PROTOCOL_ERROR`, and an increment that would push a send window past `2^31-1`
is `FLOW_CONTROL_ERROR` (RFC 9113, 6.9). Received DATA that exceeds a receive
window is likewise `FLOW_CONTROL_ERROR`, and DATA that is dropped or refused still
counts against the connection receive window. `SETTINGS_INITIAL_WINDOW_SIZE` above
`2^31-1` is rejected, and a peer change that would overflow a stream send window
fails the connection (RFC 9113, 6.5.2, 6.9.2). On a connection that has just begun,
no window of a stream is above `2^31-1` nor will be once our settings are
acknowledged (`Fits`). New settings of ours, more room and the acknowledgment
itself keep it so, and the acknowledgment is no error then. That a new stream and
what else the peer sends keep it so is not said here. -/
theorem flow_control_respected :
    -- Sending: a DATA frame that goes out fits the windows, or is empty.
    (∀ (own : Http2.Connection) (sid : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat)
        (own' : Http2.Connection) (frames : List Http2.Frame),
      own.sendData sid data isEnd padding = some (own', frames) →
      ∃ stream frame,
        own.stream? sid = some stream ∧
        frame = Http2.FlowProof.sentFrame sid data isEnd padding ∧
        frames = [Http2.Frame.data frame] ∧
        own'.sendWindow = own.sendWindow - (frame.payload : Int) ∧
        (own'.stream? sid).map (·.sendWindow) = some (stream.sendWindow - (frame.payload : Int)) ∧
        (frame.payload = 0 ∨
          frame.payload ≤ own.peer.maxFrameSize ∧
            (frame.payload : Int) ≤ own.sendWindow ∧
            (frame.payload : Int) ≤ stream.sendWindow)) ∧
    -- Sending: too much DATA is not written, except the empty END_STREAM allowance is
    -- already covered by the success clause (`payload = 0`).
    (∀ (own : Http2.Connection) (sid : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat),
      own.room sid < (Http2.FlowProof.sentFrame sid data isEnd padding).payload →
      ¬ ((Http2.FlowProof.sentFrame sid data isEnd padding).payload = 0 ∧ isEnd = true) →
      own.sendData sid data isEnd padding = none) ∧
    -- WINDOW_UPDATE increment 0.
    (∀ own : Http2.Connection, own.takeWindow 0 0 = own.fail Http2.ErrorCode.PROTOCOL_ERROR) ∧
    (∀ (own : Http2.Connection) (stream : Http2.Stream) (sid : Nat),
      sid ≠ 0 → own.stream? sid = some stream →
      own.takeWindow sid 0 = own.failed (.stream sid Http2.ErrorCode.PROTOCOL_ERROR)) ∧
    -- WINDOW_UPDATE overflow of a send window.
    (∀ (own : Http2.Connection) (increment : Nat),
      increment ≠ 0 → Http2.largestWindow < own.sendWindow + (increment : Int) →
      own.takeWindow 0 increment = own.fail Http2.ErrorCode.FLOW_CONTROL_ERROR) ∧
    (∀ (own : Http2.Connection) (stream : Http2.Stream) (sid increment : Nat),
      sid ≠ 0 → own.stream? sid = some stream → increment ≠ 0 →
      Http2.largestWindow < stream.sendWindow + (increment : Int) →
      own.takeWindow sid increment = own.failed (.stream sid Http2.ErrorCode.FLOW_CONTROL_ERROR)) ∧
    -- WINDOW_UPDATE success stays within the maximum window.
    (∀ (own : Http2.Connection) (increment : Nat),
      increment ≠ 0 → ¬ Http2.largestWindow < own.sendWindow + (increment : Int) →
      (own.takeWindow 0 increment).1.sendWindow = own.sendWindow + increment ∧
        (own.takeWindow 0 increment).1.sendWindow ≤ Http2.largestWindow) ∧
    -- giveRoom refuses increment 0 and never advertises a connection window above the maximum.
    (∀ (own : Http2.Connection) (id : Option Nat), own.giveRoom id 0 = none) ∧
    (∀ (own own' : Http2.Connection) (frames : List Http2.Frame) (increment : Nat),
      own.giveRoom none increment = some (own', frames) →
      own'.receiveWindow ≤ Http2.largestWindow) ∧
    -- Receiving DATA: connection window accounting and overflow.
    (∀ (own : Http2.Connection) (size : Nat),
      own.receiveWindow < (size : Int) →
      own.countData size = own.fail Http2.ErrorCode.FLOW_CONTROL_ERROR) ∧
    (∀ (own : Http2.Connection) (size : Nat),
      ¬ own.receiveWindow < (size : Int) →
      (own.countData size).1.receiveWindow = own.receiveWindow - size) ∧
    (∀ (own : Http2.Connection) (frame : Http2.DataFrame),
      own.takeData frame true = own.countData frame.payload) ∧
    (∀ (own : Http2.Connection) (frame : Http2.DataFrame) (stream : Http2.Stream)
        (inbound : Http2.Inbound) (part : Http2.Part),
      own.stream? frame.stream_identifier = some stream →
      ¬ stream.receiveWindow < (frame.payload : Int) →
      stream.inbound.data frame.data = .ok (inbound, part) →
      own.receiveWindow < (frame.payload : Int) →
      own.takeData frame false = own.fail Http2.ErrorCode.FLOW_CONTROL_ERROR) ∧
    (∀ (own : Http2.Connection) (frame : Http2.DataFrame) (stream : Http2.Stream)
        (inbound : Http2.Inbound) (part : Http2.Part),
      own.stream? frame.stream_identifier = some stream →
      ¬ stream.receiveWindow < (frame.payload : Int) →
      stream.inbound.data frame.data = .ok (inbound, part) →
      ¬ own.receiveWindow < (frame.payload : Int) →
      frame.end_stream_flag = false →
      (own.takeData frame false).1.receiveWindow = own.receiveWindow - frame.payload ∧
        ((own.takeData frame false).1.stream? frame.stream_identifier).map (·.receiveWindow) =
          some (stream.receiveWindow - frame.payload) ∧
        (frame.payload : Int) ≤ own.receiveWindow ∧
        (frame.payload : Int) ≤ stream.receiveWindow) ∧
    -- SETTINGS_INITIAL_WINDOW_SIZE bounds.
    (∀ (isFromServer : Bool) (own : Http2.Settings) (v : Nat),
      2 ^ 31 - 1 < v →
      Http2.Settings.apply isFromServer own
        { identifier := Http2.SettingId.INITIAL_WINDOW_SIZE, value := v } =
        .error Http2.ErrorCode.FLOW_CONTROL_ERROR) ∧
    Http2.largestWindow = (2 ^ 31 - 1 : Int) ∧
    -- Non-vacuity: a stream with window 10 can send, and 11 octets are refused.
    (Http2.FlowProof.demo.sendData 1 "hi".toUTF8 false).isSome = true ∧
    Http2.FlowProof.demo.sendData 1 "0123456789a".toUTF8 false = none ∧
    -- Our own settings and what we give back keep every receive window of a stream in its limit, now and once the peer has
    -- acknowledged them.
    (∀ (choices : Http2.Choices) (settings : List Http2.Setting) (own : Http2.Connection) (bytes : Bytes),
      Http2.Connection.start choices settings = some (own, bytes) → Http2.FlowProof.Fits own) ∧
    (∀ (own own' : Http2.Connection) (settings : List Http2.Setting) (frames : List Http2.Frame),
      Http2.FlowProof.Fits own → own.changeSettings settings = some (own', frames) → Http2.FlowProof.Fits own') ∧
    (∀ (own own' : Http2.Connection) (id : Option Nat) (increment : Nat) (frames : List Http2.Frame),
      Http2.FlowProof.Fits own → own.giveRoom id increment = some (own', frames) → Http2.FlowProof.Fits own') ∧
    (∀ (own : Http2.Connection) (now : Http2.Settings) (more : List Http2.Settings),
      Http2.FlowProof.Fits own → own.sent = now :: more →
      Http2.FlowProof.Fits own.takeAcknowledgment.1 ∧ own.takeAcknowledgment.1.isClosed = own.isClosed ∧
        own.takeAcknowledgment.2 = ([], [])) :=
  ⟨Http2.FlowProof.sendData_respects_windows,
    Http2.FlowProof.sendData_none_of_exceeds_room,
    Http2.FlowProof.takeWindow_connection_zero,
    Http2.FlowProof.takeWindow_stream_zero,
    Http2.FlowProof.takeWindow_connection_overflow,
    Http2.FlowProof.takeWindow_stream_overflow,
    Http2.FlowProof.takeWindow_connection_ok,
    Http2.FlowProof.giveRoom_zero,
    fun own own' frames increment h =>
      (Http2.FlowProof.giveRoom_connection_ok own own' frames increment h).2.2.2.2,
    Http2.FlowProof.countData_overflow,
    fun own size h => (Http2.FlowProof.countData_ok own size h).1,
    Http2.FlowProof.takeData_dropped,
    Http2.FlowProof.takeData_connection_overflow,
    Http2.FlowProof.takeData_accepts,
    Http2.FlowProof.initialWindowSize_too_large,
    Http2.FlowProof.largestWindow_eq,
    Http2.FlowProof.sendData_demo_ok,
    Http2.FlowProof.sendData_demo_refuses,
    fun _ _ _ _ => Http2.FlowProof.fits_start,
    fun _ _ _ _ => Http2.FlowProof.changeSettings_fits,
    fun _ _ _ _ _ => Http2.FlowProof.giveRoom_fits,
    fun _ _ _ => Http2.FlowProof.takeAcknowledgment_fits⟩

end Net
