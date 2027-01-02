import Net.Http.HpackProof
import Net.Http.Http2Connection

/-!
# HTTP/2 stream state-machine proofs

Proofs of `Net.h2_states_respected` (spec 069 FR23) over the existing HTTP/2 definitions in
`Net.Http.Http2` and `Net.Http.Http2Connection` (RFC 9113 §5.1, §6.1–6.6, §6.8, §6.9, §8.1).
-/

namespace Net.Http2

open Net.Http

/-! ## Stream state partial order and `State.after` invariants -/

/-- Reachability order on RFC 9113 §5.1 stream states. -/
def State.le : State → State → Prop
  | .idle, _ => True
  | .reservedLocal, .reservedLocal | .reservedLocal, .halfClosedRemote | .reservedLocal, .closed => True
  | .reservedRemote, .reservedRemote | .reservedRemote, .halfClosedLocal | .reservedRemote, .closed => True
  | .open, .open | .open, .halfClosedLocal | .open, .halfClosedRemote | .open, .closed => True
  | .halfClosedLocal, .halfClosedLocal | .halfClosedLocal, .closed => True
  | .halfClosedRemote, .halfClosedRemote | .halfClosedRemote, .closed => True
  | .closed, .closed => True
  | _, _ => False

theorem State.le_refl (s : State) : State.le s s := by
  cases s <;> trivial

theorem State.le_antisymm {a b : State} (hab : State.le a b) (hba : State.le b a) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd hab id | exact absurd hba id

theorem State.le_trans {a b c : State} (hab : State.le a b) (hbc : State.le b c) : State.le a c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact absurd hab id | exact absurd hbc id

/-- A closed stream admits no further state transitions. -/
theorem State.after_closed (m : Move) : State.closed.after m = none := by
  cases m <;> rfl

/-- Along any sequence of moves, a closed stream stays closed and never reopens. -/
theorem State.foldlM_after_closed :
    ∀ (ms : List Move) (s : State), ms.foldlM State.after .closed = some s → s = .closed
  | [], _, h => by cases h; rfl
  | m :: ms, _, h => by
    simp only [List.foldlM_cons, State.after_closed] at h
    cases h

/-- No move ever transitions to `idle`. -/
theorem State.after_ne_idle (s : State) (m : Move) : s.after m ≠ some .idle := by
  cases s <;> cases m <;> decide

/-- Every valid transition in `State.after` moves forward in `State.le`. -/
theorem State.after_le {s s' : State} {m : Move} (h : s.after m = some s') : State.le s s' := by
  cases s <;> cases m <;> simp [State.after] at h
  all_goals (subst h; simp [State.le])

/-- Along any sequence of moves, the state advances monotonically in `State.le`. -/
theorem State.foldlM_after_le :
    ∀ (ms : List Move) (s s' : State), ms.foldlM State.after s = some s' → State.le s s'
  | [], s, s', h => by
    cases h
    exact State.le_refl s
  | m :: ms, s, s', h => by
    simp only [List.foldlM_cons] at h
    cases hm : s.after m with
    | none => simp [hm] at h
    | some t =>
      simp only [hm] at h
      exact State.le_trans (State.after_le hm) (State.foldlM_after_le ms t s' h)

/-- `RST_STREAM` is rejected in `idle` and `closed`, and closes every other state. -/
theorem State.after_reset_iff (s : State) :
    (s.after .sendReset = some .closed ↔ s ≠ .idle ∧ s ≠ .closed) ∧
    (s.after .receiveReset = some .closed ↔ s ≠ .idle ∧ s ≠ .closed) ∧
    (s.after .sendReset = none ↔ s = .idle ∨ s = .closed) ∧
    (s.after .receiveReset = none ↔ s = .idle ∨ s = .closed) := by
  cases s <;> decide

/-! ## Sending legality (`State.canSend`) -/

/-- `State.canSend` forbids stream-bound frames in illegal states (RFC 9113 §5.1, §6.1–6.6). -/
theorem State.canSend_respects_state (isClient : Bool) (s : State) (f : Frame) :
    (match f with
     | .data _ => s.canSend isClient f = true ↔ s = .open ∨ s = .halfClosedRemote
     | .headers _ => s.canSend isClient f = true ↔ s = .idle ∨ s = .reservedLocal ∨ s = .open ∨ s = .halfClosedRemote
     | .push_promise _ => s.canSend isClient f = true ↔ isClient = false ∧ (s = .open ∨ s = .halfClosedRemote)
     | .rst_stream _ => s.canSend isClient f = true ↔ (s.after .sendReset).isSome
     | .window_update _ =>
       s.canSend isClient f = true ↔ s = .reservedRemote ∨ s = .open ∨ s = .halfClosedLocal ∨ s = .halfClosedRemote
     | _ => True) := by
  cases isClient <;> cases s <;> cases f <;> simp [State.canSend, State.after]

/-- On a closed stream, `DATA`, `HEADERS`, `PUSH_PROMISE`, `RST_STREAM`, and `WINDOW_UPDATE` cannot be sent. -/
theorem State.canSend_closed_forbidden (isClient : Bool) (f : Frame) :
    (match f with
     | .data _ | .headers _ | .push_promise _ | .rst_stream _ | .window_update _ =>
       State.closed.canSend isClient f = false
     | _ => True) := by
  cases isClient <;> cases f <;> simp [State.canSend]

/-- On an idle stream, `DATA`, `PUSH_PROMISE`, `RST_STREAM`, `WINDOW_UPDATE`, and `CONTINUATION` cannot be sent. -/
theorem State.canSend_idle_forbidden (isClient : Bool) (f : Frame) :
    (match f with
     | .data _ | .push_promise _ | .rst_stream _ | .window_update _ | .continuation _ =>
       State.idle.canSend isClient f = false
     | _ => True) := by
  cases isClient <;> cases f <;> simp [State.canSend]

/-! ## Receiving legality (`State.receive`) and frame placement -/

/-- `State.receive` enforces RFC 9113 §5.1 on `idle`, `reserved (local)`, `reserved (remote)`,
`half-closed (remote)`, and `closed` streams. -/
theorem State.receive_respects_state (isClient : Bool) (s : State) (c : Closed) (id : Nat) (f : Frame) :
    match s, f with
    | .idle, .priority _ | .idle, .unknown _ => s.receive isClient c id f = .yes
    | .idle, .headers _ =>
      s.receive isClient c id f =
        if isClient then .failed (.connection ErrorCode.PROTOCOL_ERROR) else .yes
    | .idle, _ => s.receive isClient c id f = .failed (.connection ErrorCode.PROTOCOL_ERROR)
    | .reservedLocal, .priority _ | .reservedLocal, .unknown _
    | .reservedLocal, .rst_stream _ | .reservedLocal, .window_update _ =>
      s.receive isClient c id f = .yes
    | .reservedLocal, _ => s.receive isClient c id f = .failed (.connection ErrorCode.PROTOCOL_ERROR)
    | .reservedRemote, .priority _ | .reservedRemote, .unknown _
    | .reservedRemote, .headers _ | .reservedRemote, .rst_stream _ =>
      s.receive isClient c id f = .yes
    | .reservedRemote, _ => s.receive isClient c id f = .failed (.connection ErrorCode.PROTOCOL_ERROR)
    | .halfClosedRemote, .priority _ | .halfClosedRemote, .unknown _
    | .halfClosedRemote, .rst_stream _ | .halfClosedRemote, .window_update _ =>
      s.receive isClient c id f = .yes
    | .halfClosedRemote, .push_promise _ =>
      s.receive isClient c id f = .failed (.connection ErrorCode.PROTOCOL_ERROR)
    | .halfClosedRemote, _ =>
      s.receive isClient c id f = .failed (.stream id ErrorCode.STREAM_CLOSED)
    | .closed, .priority _ | .closed, .unknown _ => s.receive isClient c id f = .yes
    | .closed, .rst_stream _ | .closed, .window_update _ => s.receive isClient c id f = .dropped
    | .closed, .push_promise _ =>
      s.receive isClient c id f =
        if ((id % 2 = 1) == isClient) && c = .byUs then .yes
        else .failed (.connection ErrorCode.PROTOCOL_ERROR)
    | .closed, .data _ =>
      s.receive isClient c id f =
        match c with
        | .byUs => .dropped
        | .inOrder => .failed (.stream id ErrorCode.STREAM_CLOSED)
        | .byPeer => .failed (.connection ErrorCode.STREAM_CLOSED)
    | .closed, _ =>
      s.receive isClient c id f =
        if c = .byUs then .dropped else .failed (.connection ErrorCode.STREAM_CLOSED)
    | .open, .push_promise _ | .halfClosedLocal, .push_promise _ =>
      s.receive isClient c id f =
        if (id % 2 = 1) == isClient then .yes
        else .failed (.connection ErrorCode.PROTOCOL_ERROR)
    | .open, _ | .halfClosedLocal, _ => s.receive isClient c id f = .yes := by
  cases s <;> cases f <;> cases c <;> cases isClient <;>
    simp [State.receive]

/-- Any frame whose type does not match its stream identifier (connection vs stream) is rejected
with a connection `PROTOCOL_ERROR` by `headerFailure?`. -/
theorem headerFailure?_not_inPlace (most length type flags id : Nat)
    (h : isInPlace type id = false) :
    headerFailure? most length type flags id = some (.connection ErrorCode.PROTOCOL_ERROR) := by
  simp [headerFailure?, h]

/-! ## Helper lemmas on `Connection` -/

private theorem stream?_map_preserve_id (f : Stream → Stream)
    (hid : ∀ s, (f s).id = s.id) (l : List Stream) (id : Nat) :
    (l.map f).find? (·.id = id) = (l.find? (·.id = id)).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.find?_cons, hid]
    by_cases h : a.id = id
    · simp [h]
    · simp [h, ih]

private theorem Connection.stream?_update (c : Connection) (s : Stream) (id : Nat) :
    (c.update s).stream? id =
      (c.stream? id).map fun other => if other.id = s.id then s else other := by
  unfold Connection.update Connection.stream?
  apply stream?_map_preserve_id
  intro other
  split <;> simp_all

private theorem Connection.stream?_update_ne (c : Connection) (s : Stream) (id : Nat) (h : id ≠ s.id) :
    (c.update s).stream? id = c.stream? id := by
  rw [Connection.stream?_update]
  cases hf : c.stream? id with
  | none => rfl
  | some t =>
    have htid : t.id = id := by simpa using List.find?_some hf
    simp [htid, h]

private theorem Connection.stream?_update_self (c : Connection) (s t : Stream)
    (h : c.stream? s.id = some t) :
    (c.update s).stream? s.id = some s := by
  rw [Connection.stream?_update, h]
  have htid : t.id = s.id := by simpa using List.find?_some h
  simp [htid]

private theorem find?_append_left {α : Type} (p : α → Bool) {l₁ l₂ : List α} {a : α}
    (h : l₁.find? p = some a) : (l₁ ++ l₂).find? p = some a := by
  rw [List.find?_append, h]
  rfl

private theorem find?_append_none {α : Type} (p : α → Bool) {l₁ l₂ : List α}
    (h : l₁.find? p = none) : (l₁ ++ l₂).find? p = l₂.find? p := by
  rw [List.find?_append, h]
  rfl

private theorem stateOf_of_stream? (c : Connection) (id : Nat) (s : Stream)
    (h : c.stream? id = some s) :
    c.stateOf id = (s.state, s.closed) := by
  simp [Connection.stateOf, h]

private theorem stateOf_of_none (c : Connection) (id : Nat) (h : c.stream? id = none) :
    c.stateOf id =
      (if (if id % 2 = 1 then c.lastOwn else c.lastPromised) < id then .idle else .closed, .inOrder) := by
  simp [Connection.stateOf, h]

private theorem mem_of_stream? {c : Connection} {id : Nat} {s : Stream} (h : c.stream? id = some s) :
    s ∈ c.streams ∧ s.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem stream?_none_of_forall_ne {c : Connection} {id : Nat}
    (h : ∀ s ∈ c.streams, s.id ≠ id) : c.stream? id = none := by
  cases hf : c.stream? id with
  | none => rfl
  | some s =>
    obtain ⟨hmem, hid⟩ := mem_of_stream? hf
    exact absurd hid (h s hmem)

private theorem blockFrames_go_only_continuation (id : Nat) (ps : List Bytes) :
    ∀ f ∈ blockFrames.go id ps, ∃ cf : ContinuationFrame, f = .continuation cf := by
  induction ps with
  | nil => intro f hf; cases hf
  | cons p ps ih =>
    cases ps with
    | nil =>
      intro f hf
      simp only [blockFrames.go, List.mem_singleton] at hf
      exact ⟨_, hf⟩
    | cons p2 ps2 =>
      intro f hf
      simp only [blockFrames.go, List.mem_cons] at hf
      rcases hf with rfl | hmem
      · exact ⟨_, rfl⟩
      · exact ih f hmem

private theorem blockFrames_head (id most : Nat) (block : Bytes) (isEnd : Bool)
    (priority : Option (Bool × Nat × Nat)) :
    ∃ (hf : HeadersFrame) (rest : List Frame),
      blockFrames id most block isEnd priority = .headers hf :: rest ∧
      ∀ f ∈ rest, ∃ cf : ContinuationFrame, f = .continuation cf := by
  exact ⟨_, _, rfl, blockFrames_go_only_continuation id _⟩

/-! ## Connection-level well-formedness and closed-stream monotonicity -/

/-- Structural state-machine invariant for a client `Connection`:
* `lastOwn` is `0` or odd;
* every tracked stream has `id ≤ lastOwn` (odd) or `id ≤ lastPromised` (even);
* any in-flight `Block` is either a valid new even promise (`promised > lastPromised`),
  marked dropped, or targets an existing non-closed stream. -/
structure Connection.WF (c : Connection) : Prop where
  lastOwn_odd : c.lastOwn = 0 ∨ c.lastOwn % 2 = 1
  id_le_last : ∀ s ∈ c.streams, (if s.id % 2 = 1 then s.id ≤ c.lastOwn else s.id ≤ c.lastPromised)
  block_wf : ∀ b : Block, c.block = some b →
    match b.promised with
    | some p => p % 2 = 0 ∧ c.lastPromised < p
    | none => b.isDropped = true ∨ ∃ s, c.stream? b.id = some s ∧ s.state ≠ .closed

/-- `Connection.start` establishes `Connection.WF`. -/
theorem Connection.start_wf {choices : Choices} {settings : List Setting}
    {c : Connection} {bytes : Bytes}
    (h : Connection.start choices settings = some (c, bytes)) :
    c.WF := by
  unfold Connection.start at h
  cases ha : ({} : Settings).applyAll false settings with
  | error _ => simp [ha] at h
  | ok now =>
    cases hw : writeFrames [.settings { setting := settings }] with
    | none => simp [ha, hw] at h
    | some frame =>
      simp only [ha, hw, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨Or.inl rfl, (fun _ hs => by cases hs), (fun _ hb => by cases hb)⟩

/-- Monotonicity of closed streams (and `lastOwn`/`lastPromised`) across a connection step. -/
def Connection.ClosedMono (c c' : Connection) : Prop :=
  c.lastOwn ≤ c'.lastOwn ∧
  c.lastPromised ≤ c'.lastPromised ∧
  (∀ id, (c.stateOf id).1 = .closed → (c'.stateOf id).1 = .closed)

private theorem Connection.ClosedMono.refl (c : Connection) : c.ClosedMono c :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h⟩

private theorem Connection.ClosedMono.trans {a b c : Connection}
    (hab : a.ClosedMono b) (hbc : b.ClosedMono c) : a.ClosedMono c :=
  ⟨Nat.le_trans hab.1 hbc.1, Nat.le_trans hab.2.1 hbc.2.1,
    fun id h => hbc.2.2 id (hab.2.2 id h)⟩

private theorem closedMono_of_meta (c c' : Connection)
    (hs : c'.streams = c.streams) (hlo : c'.lastOwn = c.lastOwn) (hlp : c'.lastPromised = c.lastPromised) :
    c.ClosedMono c' :=
  ⟨Nat.le_of_eq hlo.symm, Nat.le_of_eq hlp.symm, fun id hcl => by
    simpa [Connection.stateOf, Connection.stream?, hs, hlo, hlp] using hcl⟩

private theorem closedMono_of_map_state (c c' : Connection) (f : Stream → Stream)
    (hlo : c'.lastOwn = c.lastOwn) (hlp : c'.lastPromised = c.lastPromised)
    (hstreams : c'.streams = c.streams.map f)
    (hid : ∀ s, (f s).id = s.id)
    (hclosed : ∀ s, s.state = .closed → (f s).state = .closed) :
    c.ClosedMono c' := by
  refine ⟨Nat.le_of_eq hlo.symm, Nat.le_of_eq hlp.symm, fun id hcl => ?_⟩
  cases hs : c.stream? id with
  | none =>
    have hs' : c'.stream? id = none := by
      show c'.streams.find? (·.id = id) = none
      rw [hstreams, stream?_map_preserve_id f hid]
      have : c.streams.find? (·.id = id) = none := hs
      rw [this]; rfl
    rw [stateOf_of_none _ _ hs] at hcl
    rw [stateOf_of_none _ _ hs', hlo, hlp]
    exact hcl
  | some s =>
    rw [stateOf_of_stream? _ _ _ hs] at hcl
    have hs' : c'.stream? id = some (f s) := by
      show c'.streams.find? (·.id = id) = some (f s)
      rw [hstreams, stream?_map_preserve_id f hid]
      have : c.streams.find? (·.id = id) = some s := hs
      rw [this]; rfl
    rw [stateOf_of_stream? _ _ _ hs']
    exact hclosed s hcl

private theorem closedMono_of_update_self (c c' : Connection) (s : Stream)
    (hstreams : c'.streams = c.streams) (hlo : c'.lastOwn = c.lastOwn) (hlp : c'.lastPromised = c.lastPromised)
    (ht : ∀ t, c.stream? s.id = some t → t.state = .closed → s.state = .closed) :
    c.ClosedMono (c'.update s) := by
  refine ⟨by simp [Connection.update, hlo], by simp [Connection.update, hlp], fun id hcl => ?_⟩
  by_cases h : id = s.id
  · subst h
    have hsc : c'.stream? s.id = c.stream? s.id := by
      simp [Connection.stream?, hstreams]
    cases hs : c.stream? s.id with
    | none =>
      have hs' : (c'.update s).stream? s.id = none := by
        rw [Connection.stream?_update, hsc, hs]; rfl
      rw [stateOf_of_none _ _ hs] at hcl
      rw [stateOf_of_none _ _ hs']
      simpa [Connection.update, hlo, hlp] using hcl
    | some t =>
      have hts : t.state = .closed := by
        rw [stateOf_of_stream? _ _ _ hs] at hcl
        exact hcl
      have hs' : (c'.update s).stream? s.id = some s :=
        Connection.stream?_update_self c' s t (hsc.trans hs)
      rw [stateOf_of_stream? _ _ _ hs']
      exact ht t hs hts
  · have hne := Connection.stream?_update_ne c' s id h
    have hsc : c'.stream? id = c.stream? id := by
      simp [Connection.stream?, hstreams]
    rw [Connection.stateOf, hne, hsc]
    simpa [Connection.stateOf, Connection.update, hlo, hlp] using hcl

private theorem andThen_closedMono (c : Connection) (first : Outcome) (next : Connection → Outcome)
    (h1 : c.ClosedMono first.1)
    (h2 : first.1.isClosed = false → first.1.ClosedMono (next first.1).1) :
    c.ClosedMono (andThen first next).1 := by
  unfold andThen
  cases hc : first.1.isClosed with
  | true => simpa [hc] using h1
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact h1.trans (h2 hc)

/-! ## Sending operations respect stream states -/

private theorem guard_bind_some {α : Type} {b : Bool} {f : Unit → Option α} {a : α}
    (h : (guard b >>= f) = some a) : b = true ∧ f () = some a := by
  cases b with
  | false =>
    change none = some a at h
    cases h
  | true =>
    change f () = some a at h
    exact ⟨rfl, h⟩

private theorem Connection.encode_meta {c c' : Connection} {fields : Fields}
    {picked : List Hpack.Representation} {bytes : Bytes}
    (h : c.encode fields picked = some (c', bytes)) :
    c'.streams = c.streams ∧ c'.lastOwn = c.lastOwn ∧
    c'.lastPromised = c.lastPromised ∧ c'.block = c.block ∧
    c'.theirs = c.theirs ∧ c'.ours = c.ours := by
  unfold Connection.encode at h
  cases hr : Hpack.run c.peer.headerTableSize false c.encoder (Hpack.updates c.encoderSizes ++ picked) with
  | error _ => simp [hr] at h
  | ok p =>
    obtain ⟨enc, given⟩ := p
    simp only [hr] at h
    obtain ⟨_, h⟩ := guard_bind_some h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Connection.request` opens a fresh odd stream (`id = own.next`), leaves previously closed
streams closed, transitions from `idle` to `open` or `halfClosedLocal`, and emits a `HEADERS`
frame followed only by `CONTINUATION` frames. -/
theorem Connection.request_respects_state
    {own own' : Connection} {head : Head} {hasContent : Bool}
    {picked : List Hpack.Representation} {order : List String}
    {priority : Option (Bool × Nat × Nat)} {known : Http1.Knowledge}
    {id : Nat} {frames : List Frame}
    (hwf : own.WF)
    (h : own.request head hasContent picked order priority known = some (own', id, frames)) :
    id = own.next ∧
    id % 2 = 1 ∧
    own.lastOwn < id ∧
    (own.stateOf id).1 = .idle ∧
    own'.stream? id = some
      { id, state := if hasContent then .open else .halfClosedLocal,
        sendWindow := own.peer.initialWindowSize,
        receiveWindow := own.ours.initialWindowSize,
        inbound := { method := head.method },
        said := head.headers.map (·.name) } ∧
    (∃ (hf : HeadersFrame) (rest : List Frame),
      frames = .headers hf :: rest ∧
      State.idle.canSend true (.headers hf) = true ∧
      ∀ f ∈ rest, ∃ cf : ContinuationFrame, f = .continuation cf) ∧
    own'.WF ∧
    own.ClosedMono own' := by
  unfold Connection.request at h
  cases hcan : own.canOpen head && head.isValid known order with
  | false =>
    simp only [hcan, guard, Bind.bind, Option.bind] at h
    cases h
  | true =>
    simp only [hcan, guard, ite_true, Bind.bind, Option.bind] at h
    cases henc : own.encode (splitCookies (head.fields order)) picked with
    | none => simp [henc] at h
    | some p =>
      obtain ⟨enc, block⟩ := p
      simp only [henc, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hstreams, hlastOwn, hlastPromised, hblock, htheirs, hours⟩ := Connection.encode_meta henc
      have hnext_props : own.next % 2 = 1 ∧ own.lastOwn < own.next := by
        unfold Connection.next
        rcases hwf.lastOwn_odd with h0 | hodd
        · simp [h0]
        · split <;> omega
      obtain ⟨hodd, hlt⟩ := hnext_props
      have hnone : own.stream? own.next = none := by
        apply stream?_none_of_forall_ne
        intro s hs
        have hle := hwf.id_le_last s hs
        split at hle <;> omega
      have hidle : (own.stateOf own.next).1 = .idle := by
        rw [stateOf_of_none _ _ hnone]
        simp [hodd, hlt]
      let newStream : Stream :=
        { id := own.next,
          state := if hasContent then .open else .halfClosedLocal,
          sendWindow := own.peer.initialWindowSize,
          receiveWindow := own.ours.initialWindowSize,
          inbound := { method := head.method },
          said := head.headers.map (·.name) }
      have hfind_new : (enc.streams ++ [newStream]).find? (·.id = own.next) = some newStream := by
        rw [hstreams, find?_append_none _ hnone]
        simp [newStream]
      have hwf' : ({ enc with streams := enc.streams ++ [newStream], lastOwn := own.next } : Connection).WF := by
        refine ⟨Or.inr hodd, ?_, ?_⟩
        · intro s hs
          rw [hstreams, List.mem_append] at hs
          rcases hs with hs | hs
          · have hle := hwf.id_le_last s hs
            by_cases hsodd : s.id % 2 = 1
            · simp only [hsodd, ↓reduceIte] at hle ⊢; omega
            · simp only [hsodd, ↓reduceIte] at hle ⊢
              simpa [hlastPromised] using hle
          · simp only [List.mem_singleton] at hs
            subst hs
            simp [newStream, hodd]
        · intro b hb
          have hbwf := hwf.block_wf b (hblock ▸ hb)
          cases hp : b.promised with
          | some p =>
            simp only [hp] at hbwf ⊢
            simpa [hlastPromised] using hbwf
          | none =>
            simp only [hp] at hbwf ⊢
            rcases hbwf with hd | ⟨s, hs, hne⟩
            · exact Or.inl hd
            · refine Or.inr ⟨s, ?_, hne⟩
              show (enc.streams ++ [newStream]).find? (·.id = b.id) = some s
              rw [hstreams]
              exact find?_append_left _ hs
      have hmono : own.ClosedMono { enc with streams := enc.streams ++ [newStream], lastOwn := own.next } := by
        refine ⟨Nat.le_of_lt hlt, by simp [hlastPromised], fun j hcl => ?_⟩
        by_cases hj : j = own.next
        · subst hj; rw [hidle] at hcl; cases hcl
        · cases hs : own.stream? j with
          | some s =>
            have hs' : (enc.streams ++ [newStream]).find? (·.id = j) = some s := by
              rw [hstreams]; exact find?_append_left _ hs
            rw [stateOf_of_stream? _ _ _ hs] at hcl
            simpa [Connection.stateOf, Connection.stream?, hs'] using hcl
          | none =>
            have hs' : (enc.streams ++ [newStream]).find? (·.id = j) = none := by
              rw [hstreams, find?_append_none _ hs]
              have hne : own.next ≠ j := fun he => hj he.symm
              simp [newStream, hne]
            rw [stateOf_of_none _ _ hs] at hcl
            simp only [Connection.stateOf, Connection.stream?, hs', hlastPromised]
            by_cases hjodd : j % 2 = 1
            · simp only [hjodd, ↓reduceIte] at hcl ⊢
              split at hcl
              · cases hcl
              · next hge =>
                have : ¬(own.next < j) := by omega
                simp [this]
            · simp only [hjodd, ↓reduceIte] at hcl ⊢
              exact hcl
      obtain ⟨hf, rest, hbf, hrest⟩ := blockFrames_head own.next enc.peer.maxFrameSize block (!hasContent)
        (priority.filter fun _ => own.signals.hasOld)
      refine ⟨rfl, hodd, hlt, hidle, ?_, ⟨hf, rest, hbf, rfl, hrest⟩, ?_, ?_⟩
      · simpa [Connection.stream?, newStream, htheirs, hours, Connection.peer] using hfind_new
      · simpa [newStream, htheirs, hours, Connection.peer] using hwf'
      · simpa [newStream, htheirs, hours, Connection.peer] using hmono

/-- `Connection.sendData` only emits `DATA` frames permitted by `State.canSend`, and updates
the stream state according to `State.after .sendEnd` when `END_STREAM` is set. -/
theorem Connection.sendData_respects_state
    {own own' : Connection} {id : Nat} {data : Bytes} {isEnd : Bool} {padding : Option Nat}
    {frames : List Frame}
    (h : own.sendData id data isEnd padding = some (own', frames)) :
    ∃ (stream stream' : Stream) (df : DataFrame),
      own.stream? id = some stream ∧
      frames = [.data df] ∧
      stream.state.canSend true (.data df) = true ∧
      (stream.state = .open ∨ stream.state = .halfClosedRemote) ∧
      stream'.state = (if isEnd then (stream.state.after .sendEnd).getD stream.state else stream.state) ∧
      own'.stream? id = some stream' ∧
      own.ClosedMono own' := by
  unfold Connection.sendData at h
  cases hs : own.stream? id with
  | none => simp [hs] at h
  | some stream =>
    simp only [hs, Bind.bind, Option.bind] at h
    let df : DataFrame :=
      { stream_identifier := id, data := data, end_stream_flag := isEnd,
        padding := ⟨Array.replicate (padding.getD 0) 0⟩, pad_length := padding }
    obtain ⟨h1, h⟩ := guard_bind_some h
    obtain ⟨_, h⟩ := guard_bind_some h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcan : stream.state.canSend true (.data df) = true := by
      simp only [Bool.and_eq_true] at h1; exact h1.1.2
    have hopen_or : stream.state = .open ∨ stream.state = .halfClosedRemote := by
      cases hst : stream.state <;> simp [State.canSend, hst] at hcan
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsid : stream.id = id := by simpa using List.find?_some hs
    let nextState := if isEnd then (stream.state.after .sendEnd).getD stream.state else stream.state
    let stream' : Stream := { stream with state := nextState, sendWindow := stream.sendWindow - df.payload }
    have hmono : own.ClosedMono ({ own with sendWindow := own.sendWindow - df.payload }.update stream') := by
      apply closedMono_of_update_self own { own with sendWindow := own.sendWindow - df.payload } stream' rfl rfl rfl
      intro t ht htcl
      have hs' : own.stream? stream'.id = some stream := by
        show own.stream? stream.id = some stream
        rw [hsid]; exact hs
      rw [hs'] at ht
      cases ht
      rcases hopen_or with hst | hst <;> rw [hst] at htcl <;> cases htcl
    have hfind' : ({ own with sendWindow := own.sendWindow - df.payload }.update stream').stream? id = some stream' := by
      have hs' : ({ own with sendWindow := own.sendWindow - df.payload } : Connection).stream? stream'.id = some stream := by
        show own.stream? stream.id = some stream
        rw [hsid]; exact hs
      have hself := Connection.stream?_update_self
        { own with sendWindow := own.sendWindow - df.payload } stream' stream hs'
      have heq : stream'.id = id := hsid
      rwa [heq] at hself
    exact ⟨stream, stream', df, rfl, rfl, hcan, hopen_or, rfl, hfind', hmono⟩

/-- `Connection.sendTrailers` only runs on `open` or `halfClosedRemote` streams, emits a
`HEADERS` frame followed only by `CONTINUATION` frames, and transitions the stream according
to `State.after .sendEnd`. -/
theorem Connection.sendTrailers_respects_state
    {own own' : Connection} {id : Nat} {known : Http1.Knowledge} {fields : Fields}
    {picked : List Hpack.Representation} {frames : List Frame}
    (h : own.sendTrailers id known fields picked = some (own', frames)) :
    ∃ (stream stream' : Stream) (hf : HeadersFrame) (rest : List Frame),
      own.stream? id = some stream ∧
      (stream.state = .open ∨ stream.state = .halfClosedRemote) ∧
      stream.state.after .sendEnd = some stream'.state ∧
      frames = .headers hf :: rest ∧
      stream.state.canSend true (.headers hf) = true ∧
      (∀ f ∈ rest, ∃ cf : ContinuationFrame, f = .continuation cf) ∧
      own'.stream? id = some stream' ∧
      own.ClosedMono own' := by
  unfold Connection.sendTrailers at h
  cases hs : own.stream? id with
  | none => simp [hs] at h
  | some stream =>
    simp only [hs] at h
    cases hst_eq : stream.state with
    | idle | reservedLocal | reservedRemote | halfClosedLocal | closed =>
      simp [hst_eq] at h
    | «open» | halfClosedRemote =>
      have hopen_or : stream.state = .open ∨ stream.state = .halfClosedRemote := by
        first | exact Or.inl hst_eq | exact Or.inr hst_eq
      have hstep : ∃ nextState, stream.state.after .sendEnd = some nextState ∧
          (guard (!own.isClosed && !stream.inbound.isTunnel) >>= fun _ =>
            trailers? known stream.said fields >>= fun tr =>
            own.encode tr picked >>= fun (enc, block) =>
            pure (enc.update { stream with state := nextState }, blockFrames id enc.peer.maxFrameSize block true none)) =
          some (own', frames) := by
        rcases hopen_or with h1 | h2
        · refine ⟨.halfClosedLocal, by simp [h1, State.after], ?_⟩
          simpa [h1, State.after, Bind.bind, Option.bind, Option.pure_def] using h
        · refine ⟨.closed, by simp [h2, State.after], ?_⟩
          simpa [h2, State.after, Bind.bind, Option.bind, Option.pure_def] using h
      obtain ⟨nextState, hst, h⟩ := hstep
      obtain ⟨_, h⟩ := guard_bind_some h
      cases htr : trailers? known stream.said fields with
      | none => simp [htr] at h
      | some tr =>
        simp only [htr, Bind.bind, Option.bind] at h
        cases henc : own.encode tr picked with
        | none => simp [henc] at h
        | some p =>
          obtain ⟨enc, block⟩ := p
          simp only [henc, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hstreams, hlastOwn, hlastPromised, _, _, _⟩ := Connection.encode_meta henc
          have hsid : stream.id = id := by simpa using List.find?_some hs
          have hcan : ∀ hf : HeadersFrame, stream.state.canSend true (.headers hf) = true := by
            intro hf
            rcases hopen_or with h1 | h2
            · simp [h1, State.canSend]
            · simp [h2, State.canSend]
          have hfind' : (enc.update { stream with state := nextState }).stream? id =
              some { stream with state := nextState } := by
            have hse : enc.stream? stream.id = some stream := by
              show enc.streams.find? (·.id = stream.id) = some stream
              rw [hstreams, hsid]; exact hs
            simpa [hsid] using Connection.stream?_update_self enc { stream with state := nextState } stream hse
          have hmono : own.ClosedMono (enc.update { stream with state := nextState }) := by
            apply closedMono_of_update_self own enc { stream with state := nextState } hstreams hlastOwn hlastPromised
            intro t ht htcl
            have hs' : own.stream? stream.id = some stream := by simpa [hsid] using hs
            rw [hs'] at ht
            cases ht
            rcases hopen_or with h1 | h2
            · rw [h1] at htcl; cases htcl
            · rw [h2] at htcl; cases htcl
          obtain ⟨hf, rest, hbf, hrest⟩ := blockFrames_head id enc.peer.maxFrameSize block true none
          exact ⟨stream, { stream with state := nextState }, hf, rest, rfl, hopen_or,
            hst, hbf, hcan hf, hrest, hfind', hmono⟩

/-- `Connection.abort` (and hence `cancel`, `breakTunnel`) never sends frames on `idle` or `closed`
streams, and whenever it sends a frame it sends a single legal `RST_STREAM` transitioning the stream
to `closed`. -/
theorem Connection.abort_respects_state (own : Connection) (id code : Nat) :
    let (own', frames) := own.abort id code
    ((own.stateOf id).1 = .idle ∨ (own.stateOf id).1 = .closed → frames = [] ∧ own' = own) ∧
    (∀ f ∈ frames, ∃ rf : RstStreamFrame, f = .rst_stream rf ∧
      (own.stateOf id).1.canSend true (.rst_stream rf) = true ∧
      (own.stateOf id).1.after .sendReset = some .closed ∧
      (own'.stateOf id).1 = .closed) ∧
    own.ClosedMono own' := by
  unfold Connection.abort
  cases hcond : own.isClosed || ((own.stateOf id).1 matches .idle | .closed) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨(fun _ => ⟨trivial, trivial⟩), (fun _ hf => by cases hf), Connection.ClosedMono.refl own⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot_ic : (own.stateOf id).1 ≠ .idle ∧ (own.stateOf id).1 ≠ .closed := by
      cases hs : (own.stateOf id).1 <;> simp [hs] at hcond ⊢
    cases hs : own.stream? id with
    | none =>
      rw [stateOf_of_none _ _ hs] at hnot_ic
      exfalso
      by_cases hlt : (if id % 2 = 1 then own.lastOwn else own.lastPromised) < id
      · exact hnot_ic.1 (ite_eq_left hlt)
      · exact hnot_ic.2 (ite_eq_right hlt)
    | some stream =>
      have hst : (own.stateOf id).1 = stream.state := by rw [stateOf_of_stream? _ _ _ hs]
      rw [hst] at hnot_ic
      have hsid : stream.id = id := by simpa using List.find?_some hs
      let closedStream : Stream := { stream with state := .closed, closed := .byUs, closedAt := own.settingsSent }
      have hreset : own.reset id code =
          (own.update closedStream, [Frame.rst_stream { stream_identifier := id, error_code := code }], [.reset id code false]) := by
        simp [Connection.reset, hs, hnot_ic.2, closedStream]
      rw [hreset]
      have hfind' : (own.update closedStream).stream? id = some closedStream := by
        have hs' : own.stream? closedStream.id = some stream := by simpa [closedStream, hsid] using hs
        simpa [closedStream, hsid] using Connection.stream?_update_self own closedStream stream hs'
      refine ⟨fun h => by rw [hst] at h; rcases h with h | h <;> exact absurd h (by simp [hnot_ic]), ?_, ?_⟩
      · intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        refine ⟨_, rfl, ?_, ?_, ?_⟩
        · rw [hst]; cases hss : stream.state <;> simp [State.canSend] at hnot_ic ⊢ <;> simp_all
        · rw [hst]; exact (State.after_reset_iff stream.state).1.mpr hnot_ic
        · rw [stateOf_of_stream? _ _ _ hfind']
      · exact closedMono_of_update_self own own closedStream rfl rfl rfl (fun _ _ _ => rfl)

/-- `Connection.prioritize` never emits `PRIORITY_UPDATE` for a closed, `reservedLocal`, or
`halfClosedRemote` stream, nor for an idle push stream, nor for stream 0. -/
theorem Connection.prioritize_respects_state
    {own : Connection} {id : Nat} {priority : Priority} {frames : List Frame}
    (h : own.prioritize id priority = some frames) :
    id ≠ 0 ∧
    (own.stateOf id).1 ≠ .closed ∧
    (own.stateOf id).1 ≠ .reservedLocal ∧
    (own.stateOf id).1 ≠ .halfClosedRemote ∧
    (id % 2 = 0 → (own.stateOf id).1 ≠ .idle) := by
  unfold Connection.prioritize at h
  cases hp : priorityUpdate? id (own.stateOf id).1 priority with
  | none => simp [hp] at h
  | some frame =>
    unfold priorityUpdate? at hp
    by_cases hz : id = 0
    · simp [hz] at hp
    · by_cases hodd : id % 2 = 1
      · cases hs : (own.stateOf id).1 <;> simp [hz, hodd, hs] at hp
        all_goals exact ⟨hz, by simp, by simp, by simp, fun he => by omega⟩
      · cases hs : (own.stateOf id).1 <;> simp [hz, hodd, hs] at hp
        all_goals exact ⟨hz, by simp, by simp, by simp, fun _ => by simp⟩

/-! ## `Connection.receive` invariants and closed-stream monotonicity -/

private theorem Connection.fail_closedMono (c : Connection) (code : Nat) :
    c.ClosedMono (c.fail code).1 :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => h⟩

private theorem Connection.reset_closedMono (c : Connection) (id code : Nat) :
    c.ClosedMono (c.reset id code).1 := by
  unfold Connection.reset
  cases hs : c.stream? id with
  | none =>
    dsimp only
    by_cases hc : c.refused.contains id
    · simp only [hc, ↓reduceIte]; exact Connection.ClosedMono.refl c
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact closedMono_of_meta c _ rfl rfl rfl
  | some stream =>
    dsimp only
    by_cases hc : stream.state = .closed && stream.closed != .inOrder
    · simp only [hc, ↓reduceIte]; exact Connection.ClosedMono.refl c
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact closedMono_of_update_self c c _ rfl rfl rfl (fun _ _ _ => rfl)

private theorem Connection.countData_closedMono (c : Connection) (size : Nat) :
    c.ClosedMono (c.countData size).1 := by
  unfold Connection.countData
  split
  · exact Connection.fail_closedMono c ErrorCode.FLOW_CONTROL_ERROR
  · exact Connection.ClosedMono.refl c

private theorem Connection.failed_closedMono (c : Connection) (why : Failure) :
    c.ClosedMono (c.failed why).1 := by
  unfold Connection.failed
  cases why with
  | connection code => exact Connection.fail_closedMono c code
  | stream id code =>
    dsimp only
    cases he : c.choices.endsForStreams with
    | true => simp only [Bool.true_or, ↓reduceIte]; exact Connection.fail_closedMono c code
    | false =>
      simp only [Bool.false_or]
      cases hst : c.stateOf id with
      | mk s cl =>
        cases s <;> cases cl <;> simp only [↓reduceIte, Bool.false_eq_true]
        all_goals first | exact Connection.fail_closedMono c code | exact Connection.reset_closedMono c id code

private theorem Connection.endInbound_closedMono (c : Connection) (id : Nat) :
    c.ClosedMono (c.endInbound id).1 := by
  unfold Connection.endInbound
  cases hs : c.stream? id with
  | none => exact Connection.ClosedMono.refl c
  | some stream =>
    dsimp only
    have hsid : stream.id = id := by simpa using List.find?_some hs
    by_cases hcan : !stream.inbound.canEnd
    · simp only [hcan, ↓reduceIte]
      exact Connection.failed_closedMono c (.stream id ErrorCode.PROTOCOL_ERROR)
    · simp only [hcan]
      apply closedMono_of_update_self c c _ rfl rfl rfl
      intro t ht htcl
      have hs' : c.stream? stream.id = some stream := by simpa [hsid] using hs
      rw [hs'] at ht
      cases ht
      simp [htcl, State.after_closed]

/-- `Connection.takeReset` never reopens a closed stream (and preserves `Closed.byUs`). -/
theorem Connection.takeReset_respects_state (c : Connection) (id code : Nat) :
    c.ClosedMono (c.takeReset id code).1 ∧
    (∀ s, c.stream? id = some s → s.state = .closed → s.closed = .byUs →
      ∃ s', (c.takeReset id code).1.stream? id = some s' ∧ s'.state = .closed ∧ s'.closed = .byUs) := by
  unfold Connection.takeReset
  cases hs : c.stream? id with
  | none => exact ⟨Connection.ClosedMono.refl c, fun _ h => by cases h⟩
  | some stream =>
    dsimp only
    have hsid : stream.id = id := by simpa using List.find?_some hs
    constructor
    · exact closedMono_of_update_self c c _ rfl rfl rfl (fun _ _ _ => rfl)
    · intro s hs' hcl hby
      cases hs'
      let s' : Stream := { stream with state := .closed, closed := .byUs }
      refine ⟨s', ?_, rfl, rfl⟩
      have hself : (c.update s').stream? s'.id = some s' :=
        Connection.stream?_update_self c s' stream (by simpa [s', hsid] using hs)
      simpa [s', hsid, hcl, hby] using hself

/-- `Connection.takeGoaway` never reopens any closed stream and leaves `lastOwn`/`lastPromised` unchanged. -/
theorem Connection.takeGoaway_closedMono (c : Connection) (last code : Nat) (debug : Bytes) :
    c.ClosedMono (c.takeGoaway last code debug).1 := by
  unfold Connection.takeGoaway
  exact closedMono_of_map_state c _ _ rfl rfl rfl
    (fun s => by dsimp only; split <;> rfl)
    (fun s hcl => by simp [hcl])

/-- `Connection.takeSettings` leaves all stream states and closed-stream monotonicity unchanged. -/
theorem Connection.takeSettings_closedMono (c : Connection) (all : List Setting) :
    c.ClosedMono (c.takeSettings all).1 := by
  unfold Connection.takeSettings
  cases ha : c.peer.applyAll true all with
  | error code => simp only [ha]; exact Connection.fail_closedMono c code
  | ok now =>
    simp only [ha]
    by_cases h1 : c.theirs.isSome && (c.peer.enableConnectProtocol && !now.enableConnectProtocol ||
        c.peer.noPriorities != now.noPriorities)
    · simp only [h1, ↓reduceIte]
      exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (c.streams.map fun stream => if stream.state = .closed then stream
          else { stream with sendWindow := stream.sendWindow + ((now.initialWindowSize : Int) - c.peer.initialWindowSize) }).any
          (fun stream => largestWindow < stream.sendWindow)
      · simp only [h2, ↓reduceIte]
        exact Connection.fail_closedMono c ErrorCode.FLOW_CONTROL_ERROR
      · simp only [h2, ↓reduceIte]
        exact closedMono_of_map_state c _ _ rfl rfl rfl
          (fun s => by by_cases h : s.state = .closed <;> simp [h])
          (fun s hcl => by simp [hcl])

/-- `Connection.takeAcknowledgment` leaves all stream states and closed-stream monotonicity unchanged. -/
theorem Connection.takeAcknowledgment_closedMono (c : Connection) :
    c.ClosedMono c.takeAcknowledgment.1 := by
  unfold Connection.takeAcknowledgment
  cases c.sent with
  | nil => exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
  | cons now more =>
    dsimp only
    split
    · exact Connection.fail_closedMono c ErrorCode.FLOW_CONTROL_ERROR
    · exact closedMono_of_map_state c _ _ rfl rfl rfl
        (fun s => by by_cases h : s.state = .closed <;> simp [h])
        (fun s hcl => by simp [hcl])

/-- `Connection.takeWindow` never reopens any closed stream. -/
theorem Connection.takeWindow_closedMono (c : Connection) (id inc : Nat) :
    c.ClosedMono (c.takeWindow id inc).1 := by
  unfold Connection.takeWindow
  by_cases hid : id = 0
  · simp only [hid, ↓reduceIte]
    split
    · exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
    · split
      · exact Connection.fail_closedMono c ErrorCode.FLOW_CONTROL_ERROR
      · exact Connection.ClosedMono.refl c
  · simp only [hid, ↓reduceIte]
    cases hs : c.stream? id with
    | none => exact Connection.ClosedMono.refl c
    | some stream =>
      dsimp only
      have hsid : stream.id = id := by simpa using List.find?_some hs
      by_cases hinc : inc = 0
      · simp only [hinc, ↓reduceIte]
        exact Connection.failed_closedMono c (.stream id ErrorCode.PROTOCOL_ERROR)
      · simp only [hinc, ↓reduceIte]
        by_cases hov : largestWindow < stream.sendWindow + inc
        · simp only [hov, ↓reduceIte]
          exact Connection.failed_closedMono c (.stream id ErrorCode.FLOW_CONTROL_ERROR)
        · simp only [hov, ↓reduceIte]
          apply closedMono_of_update_self c c _ rfl rfl rfl
          intro t ht htcl
          have hs' : c.stream? stream.id = some stream := by simpa [hsid] using hs
          rw [hs'] at ht; cases ht; exact htcl

/-- `Connection.takeData` never reopens any closed stream. -/
theorem Connection.takeData_closedMono (c : Connection) (frame : DataFrame) (isDropped : Bool) :
    c.ClosedMono (c.takeData frame isDropped).1 := by
  unfold Connection.takeData
  cases hm : (if isDropped then none else c.stream? frame.stream_identifier) with
  | none =>
    simp only [hm]
    exact Connection.countData_closedMono c frame.payload
  | some stream =>
    simp only [hm]
    have hs : c.stream? frame.stream_identifier = some stream := by
      cases isDropped <;> simp at hm; exact hm
    have hsid : stream.id = frame.stream_identifier := by simpa using List.find?_some hs
    by_cases hrw : stream.receiveWindow < frame.payload
    · simp only [hrw, ↓reduceIte]
      exact andThen_closedMono c _ _ (Connection.countData_closedMono c frame.payload)
        (fun _ => Connection.failed_closedMono _ _)
    · simp only [hrw, ↓reduceIte]
      cases hdata : stream.inbound.data frame.data with
      | error _ =>
        exact andThen_closedMono c _ _ (Connection.countData_closedMono c frame.payload)
          (fun _ => Connection.failed_closedMono _ _)
      | ok p =>
        dsimp only
        by_cases hcrw : c.receiveWindow < frame.payload
        · simp only [hcrw, ↓reduceIte]
          exact Connection.fail_closedMono c ErrorCode.FLOW_CONTROL_ERROR
        · simp only [hcrw, ↓reduceIte]
          let s' : Stream := { stream with inbound := p.1, receiveWindow := stream.receiveWindow - frame.payload }
          have h1 : c.ClosedMono (c.update s') := by
            apply closedMono_of_update_self c c s' rfl rfl rfl
            intro t ht htcl
            have hs' : c.stream? s'.id = some stream := by simpa [s', hsid] using hs
            rw [hs'] at ht; cases ht; exact htcl
          have hup : c.ClosedMono { c.update s' with receiveWindow := c.receiveWindow - frame.payload } :=
            h1.trans (closedMono_of_meta (c.update s') _ rfl rfl rfl)
          apply andThen_closedMono c _ _ hup
          intro _
          by_cases hend : frame.end_stream_flag
          · simp only [hend]
            exact Connection.endInbound_closedMono _ _
          · simp only [hend]
            exact Connection.ClosedMono.refl _

/-- `Connection.takeFields` never reopens any closed stream. -/
theorem Connection.takeFields_closedMono (c : Connection) (id : Nat) (fields : Fields) (isEnd : Bool) :
    c.ClosedMono (c.takeFields id fields isEnd).1 := by
  unfold Connection.takeFields
  cases hs : c.stream? id with
  | none => exact Connection.ClosedMono.refl c
  | some stream =>
    dsimp only
    have hsid : stream.id = id := by simpa using List.find?_some hs
    by_cases h1 : stream.state = .reservedRemote && c.ours.maxConcurrentStreams.any (· ≤ c.active false)
    · simp only [h1, ↓reduceIte]
      exact Connection.failed_closedMono c (.stream id ErrorCode.REFUSED_STREAM)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : c.ours.maxHeaderListSize.any (· < listSize fields) || c.choices.mostFields.any (· < listSize fields)
      · simp only [h2, ↓reduceIte]
        exact Connection.reset_closedMono c id ErrorCode.CANCEL
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases hfl : stream.inbound.fields c.choices.isStrict fields isEnd with
        | error _ => exact Connection.failed_closedMono c (.stream id ErrorCode.PROTOCOL_ERROR)
        | ok p =>
          dsimp only
          let s' : Stream := { stream with inbound := p.1, state := (stream.state.after .receiveHeaders).getD stream.state }
          have hup : c.ClosedMono (c.update s') := by
            apply closedMono_of_update_self c c s' rfl rfl rfl
            intro t ht htcl
            have hs' : c.stream? s'.id = some stream := by simpa [s', hsid] using hs
            rw [hs'] at ht; cases ht
            simp [s', htcl, State.after_closed]
          split
          · exact Connection.failed_closedMono c (.stream id ErrorCode.PROTOCOL_ERROR)
          · apply andThen_closedMono c _ _ hup
            intro _
            by_cases hend : isEnd
            · simp only [hend]
              exact Connection.endInbound_closedMono _ _
            · simp only [hend]
              exact Connection.ClosedMono.refl _

/-- `Connection.takePromise` for a fresh even stream (`promised > lastPromised`) never reopens
any closed stream and increases `lastPromised`. -/
theorem Connection.takePromise_closedMono (isAuthoritative : Head → Bool) (c : Connection)
    (on promised : Nat) (fields : Fields) (isRefused : Bool)
    (hwf : c.WF) (heven : promised % 2 = 0) (hgt : c.lastPromised < promised) :
    c.ClosedMono (c.takePromise isAuthoritative on promised fields isRefused).1 := by
  have hnone : c.stream? promised = none := by
    apply stream?_none_of_forall_ne
    intro s hs
    have hle := hwf.id_le_last s hs
    split at hle <;> omega
  let st : Stream :=
    { id := promised, state := .reservedRemote,
      sendWindow := c.peer.initialWindowSize,
      receiveWindow := c.ours.initialWindowSize,
      inbound := { method := "GET".toUTF8 } }
  let cP : Connection := { c with lastPromised := promised }
  have hcP_mono : c.ClosedMono cP := by
    refine ⟨Nat.le_refl _, Nat.le_of_lt hgt, fun j hcl => ?_⟩
    cases hs : c.stream? j with
    | some s =>
      rw [stateOf_of_stream? _ _ _ hs] at hcl
      rw [stateOf_of_stream? cP j s hs]
      exact hcl
    | none =>
      rw [stateOf_of_none _ _ hs] at hcl
      have hs' : cP.stream? j = none := hs
      rw [stateOf_of_none _ _ hs']
      by_cases hjodd : j % 2 = 1
      · simp only [hjodd, ↓reduceIte, cP] at hcl ⊢; exact hcl
      · simp only [hjodd, ↓reduceIte, cP] at hcl ⊢
        by_cases hle : c.lastPromised < j
        · simp [hle] at hcl
        · have hle' : ¬(promised < j) := by omega
          simp [hle']
  let cS : Connection := { cP with streams := cP.streams ++ [st] }
  have hbase : c.ClosedMono cS := by
    refine ⟨Nat.le_refl _, Nat.le_of_lt hgt, fun j hcl => ?_⟩
    by_cases hj : j = promised
    · subst hj
      rw [stateOf_of_none _ _ hnone] at hcl
      have : ¬(j % 2 = 1) := by omega
      rw [ite_eq_right this, ite_eq_left hgt] at hcl
      cases hcl
    · cases hs : c.stream? j with
      | some s =>
        have hs' : cS.stream? j = some s := find?_append_left _ hs
        rw [stateOf_of_stream? _ _ _ hs] at hcl
        rw [stateOf_of_stream? _ _ _ hs']
        exact hcl
      | none =>
        have hs' : cS.stream? j = none := by
          show (c.streams ++ [st]).find? (·.id = j) = none
          rw [find?_append_none _ hs]
          have hne : st.id ≠ j := fun he => hj he.symm
          simp [hne]
        rw [stateOf_of_none _ _ hs] at hcl
        rw [stateOf_of_none _ _ hs']
        by_cases hjodd : j % 2 = 1
        · simp only [hjodd, ↓reduceIte, cS, cP] at hcl ⊢; exact hcl
        · simp only [hjodd, ↓reduceIte, cS, cP] at hcl ⊢
          by_cases hle : c.lastPromised < j
          · rw [ite_eq_left hle] at hcl; cases hcl
          · have hle' : ¬(promised < j) := by omega
            rw [ite_eq_right hle']
  unfold Connection.takePromise
  dsimp only
  cases hend : cP.ending.any (· < promised) with
  | true =>
    simp only [↓reduceIte]
    exact hcP_mono
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases href : isRefused with
    | true =>
      simp only [↓reduceIte]
      exact hbase.trans (Connection.reset_closedMono cS promised ErrorCode.CANCEL)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hp : Head.parse cS.choices.isStrict fields with
      | error _ => exact hbase.trans (Connection.failed_closedMono cS (.stream promised ErrorCode.PROTOCOL_ERROR))
      | ok req =>
        dsimp only
        cases hg : isGoodPromise isAuthoritative req with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact hbase.trans (Connection.failed_closedMono cS (.stream promised ErrorCode.PROTOCOL_ERROR))
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases htp : cS.choices.takesPushes with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact hbase.trans (Connection.reset_closedMono cS promised ErrorCode.CANCEL)
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hmr : cS.choices.mostReserved ≤ (cP.streams.filter (·.state = .reservedRemote)).length
            · rw [ite_eq_left hmr]
              exact hbase.trans (Connection.failed_closedMono cS (.stream promised ErrorCode.ENHANCE_YOUR_CALM))
            · rw [ite_eq_right hmr]
              apply hbase.trans
              apply closedMono_of_update_self cS cS
                { st with inbound := { method := req.method }, promised := some req } rfl rfl rfl
              intro t ht htcl
              have hf : cS.stream? promised = some st := by
                show (c.streams ++ [st]).find? (·.id = promised) = some st
                rw [find?_append_none _ hnone]; simp [st]
              rw [hf] at ht; cases ht; cases htcl

/-- spec 069 FR8: what an encoder picks for the next block always goes out, when the last size that the peer has allowed is that of its settings:
`Connection.encode` finds in it just the fields that it was given. -/
theorem Connection.encode_pick (own : Connection) (encoder : Hpack.Encoder) (fields : Fields)
    (h : ∀ last, own.encoderSizes.getLast? = some last → last ≤ own.peer.headerTableSize) :
    (own.encode fields (own.pick encoder fields)).isSome = true := by
  obtain ⟨after, hrun⟩ := encoder.run_updates own.peer.headerTableSize own.encoder own.encoderSizes fields h
  simp [Connection.encode, Connection.pick, hrun, guard]

private theorem Connection.decode_meta {c c' : Connection} {block : Bytes} {fields sensitive : Fields}
    (h : c.decode block = some (c', fields, sensitive)) :
    c'.streams = c.streams ∧ c'.lastOwn = c.lastOwn ∧ c'.lastPromised = c.lastPromised ∧
    c'.block = c.block ∧ c'.choices = c.choices := by
  unfold Connection.decode at h
  cases ha : Hpack.readAll c.choices.hpack (block.size + 1) block.toList with
  | error _ => simp [ha] at h
  | ok all =>
    simp only [ha] at h
    cases hr : Hpack.run c.ours.headerTableSize false c.decoder all with
    | error _ =>
      cases hns : c.needsSize with
      | none => simp [hns, hr] at h
      | some size =>
        simp only [hns] at h
        cases all with
        | nil => simp at h
        | cons first rest =>
          cases first with
          | resize maximum => by_cases hle : maximum ≤ size <;> simp [hle, hr, guard] at h
          | _ => simp at h
    | ok p =>
      have hdone : ∀ {x : Connection × Fields × Fields}, some x = some (c', fields, sensitive) →
          x.1 = { c with decoder := p.1, needsSize := none } →
          c'.streams = c.streams ∧ c'.lastOwn = c.lastOwn ∧ c'.lastPromised = c.lastPromised ∧
            c'.block = c.block ∧ c'.choices = c.choices := by
        intro x hx h1
        cases hx
        simp only at h1
        subst h1
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases hns : c.needsSize with
      | none =>
        simp only [hns, hr, Option.pure_def] at h
        exact hdone h rfl
      | some size =>
        simp only [hns] at h
        cases all with
        | nil => simp at h
        | cons first rest =>
          cases first with
          | resize maximum =>
            by_cases hle : maximum ≤ size
            · simp only [hle, guard, ↓reduceIte, hr, Option.pure_def, Bind.bind, Option.bind] at h
              exact hdone h rfl
            · simp only [hle, guard, ↓reduceIte, Bind.bind, Option.bind] at h
              cases h
          | _ => simp at h

private theorem Connection.takeBlock_closedMono (isAuthoritative : Head → Bool)
    (c : Connection) (block : Block) (hwf : c.WF)
    (hprom : ∀ p, block.promised = some p → p % 2 = 0 ∧ c.lastPromised < p) :
    c.ClosedMono (c.takeBlock isAuthoritative block).1 := by
  unfold Connection.takeBlock
  cases hd : c.decode block.bytes with
  | none => exact Connection.fail_closedMono c ErrorCode.COMPRESSION_ERROR
  | some p =>
    obtain ⟨dec, fields, sensitive⟩ := p
    dsimp only
    obtain ⟨hstreams, hlo, hlp, _, _⟩ := Connection.decode_meta hd
    let dec' : Connection := { dec with block := none }
    have hdec_wf : dec'.WF := by
      refine ⟨hlo ▸ hwf.lastOwn_odd, ?_, (fun _ hb => by cases hb)⟩
      intro s hs
      have hs' : s ∈ c.streams := by simpa [dec', hstreams] using hs
      have hle := hwf.id_le_last s hs'
      simpa [dec', hlo, hlp] using hle
    have hdec_mono : c.ClosedMono dec' :=
      closedMono_of_meta c dec' hstreams hlo hlp
    cases hpr : block.promised with
    | some promised =>
      obtain ⟨heven, hgt⟩ := hprom promised hpr
      exact hdec_mono.trans (Connection.takePromise_closedMono isAuthoritative dec' block.id promised
        fields block.isDropped hdec_wf heven (by simpa [dec', hlp] using hgt))
    | none =>
      by_cases hdrop : block.isDropped
      · simp only [hdrop, ↓reduceIte]
        exact hdec_mono
      · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
        exact hdec_mono.trans (Connection.takeFields_closedMono dec' block.id fields block.isEnd)

private theorem Connection.addToBlock_closedMono (isAuthoritative : Head → Bool)
    (c : Connection) (block : Block) (isWhole : Bool) (hwf : c.WF)
    (hprom : ∀ p, block.promised = some p → p % 2 = 0 ∧ c.lastPromised < p) :
    c.ClosedMono (c.addToBlock isAuthoritative block isWhole).1 := by
  unfold Connection.addToBlock
  by_cases h1 : c.choices.mostBlock < block.bytes.size
  · simp only [h1, ↓reduceIte]
    exact Connection.fail_closedMono c ErrorCode.ENHANCE_YOUR_CALM
  · simp only [h1, ↓reduceIte]
    by_cases h2 : isWhole
    · simp only [h2, ↓reduceIte]
      exact Connection.takeBlock_closedMono isAuthoritative c block hwf hprom
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact Connection.ClosedMono.refl c

private theorem Connection.takeExtension_closedMono (c : Connection) (frame : HttpFrame) :
    c.ClosedMono (c.takeExtension frame).1 := by
  unfold Connection.takeExtension
  split
  · exact Connection.ClosedMono.refl c
  · split
    · exact Connection.ClosedMono.refl c
    · exact Connection.ClosedMono.refl c
    · exact Connection.failed_closedMono c _

private theorem Connection.act_closedMono (isAuthoritative : Head → Bool)
    (c : Connection) (isDropped : Bool) (frame : Frame) (hwf : c.WF) :
    c.ClosedMono (c.act isAuthoritative isDropped frame).1 := by
  cases frame with
  | data df => exact Connection.takeData_closedMono c df isDropped
  | headers hf =>
    exact Connection.addToBlock_closedMono isAuthoritative c _ hf.end_headers_flag hwf
      (fun _ h => by cases h)
  | push_promise pf =>
    unfold Connection.act
    dsimp only
    by_cases hbad : !c.ours.enablePush || pf.promised_stream_id % 2 = 1 || pf.promised_stream_id ≤ c.lastPromised
    · simp only [hbad, ↓reduceIte]
      exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hcond : pf.promised_stream_id % 2 ≠ 1 ∧ c.lastPromised < pf.promised_stream_id := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hbad
        exact ⟨hbad.1.2, hbad.2⟩
      have heven : pf.promised_stream_id % 2 = 0 := by omega
      let isOnTunnel := (c.stream? pf.stream_identifier).any
        (fun stream => stream.state != .closed && stream.inbound.isTunnel)
      let taken := c.addToBlock isAuthoritative
        { id := pf.stream_identifier, promised := some pf.promised_stream_id,
          bytes := pf.field_block_fragment, isDropped := isDropped || isOnTunnel }
        pf.end_headers_flag
      have hadd : c.ClosedMono taken.1 :=
        Connection.addToBlock_closedMono isAuthoritative c _ pf.end_headers_flag hwf
          (fun p hp => by cases hp; exact ⟨heven, hcond.2⟩)
      by_cases htun : isOnTunnel = true
      · change c.ClosedMono (if isOnTunnel then andThen taken (·.failed (.stream pf.stream_identifier ErrorCode.PROTOCOL_ERROR)) else taken).1
        rw [ite_eq_left htun]
        exact andThen_closedMono c taken _ hadd (fun _ => Connection.failed_closedMono _ _)
      · change c.ClosedMono (if isOnTunnel then andThen taken (·.failed (.stream pf.stream_identifier ErrorCode.PROTOCOL_ERROR)) else taken).1
        rw [ite_eq_right htun]
        exact hadd
  | rst_stream rf => exact (Connection.takeReset_respects_state c rf.stream_identifier rf.error_code).1
  | settings sf =>
    unfold Connection.act
    dsimp only
    by_cases hack : sf.ack_flag
    · simp only [hack, ↓reduceIte, Outcome.telling]
      exact Connection.takeAcknowledgment_closedMono c
    · simp only [hack, Bool.false_eq_true, ↓reduceIte, Outcome.telling]
      exact Connection.takeSettings_closedMono c sf.setting
  | ping pf =>
    unfold Connection.act
    dsimp only
    by_cases hack : pf.ack_flag
    · simp only [hack, ↓reduceIte]; exact Connection.ClosedMono.refl c
    · simp only [hack, Bool.false_eq_true, ↓reduceIte]; exact Connection.ClosedMono.refl c
  | goaway gf => exact Connection.takeGoaway_closedMono c gf.last_stream_id gf.error_code gf.additional_debug_data
  | window_update wf =>
    unfold Connection.act
    dsimp only
    by_cases hd : isDropped
    · simp only [hd, ↓reduceIte]; exact Connection.ClosedMono.refl c
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact Connection.takeWindow_closedMono c wf.stream_identifier wf.window_size_increment
  | continuation _ => exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
  | priority_update _ => exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
  | priority _ => exact Connection.ClosedMono.refl c
  | unknown uf => exact Connection.takeExtension_closedMono c uf

private theorem Connection.refuse_closedMono (c : Connection) (why : Failure) (start : FrameStart) :
    c.ClosedMono (c.refuse why start).1 := by
  unfold Connection.refuse
  cases hb : c.block with
  | some block =>
    dsimp only
    cases hok : (decide (start.type = 0x09) && decide (start.id = block.id)) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases why with
      | connection code => exact Connection.fail_closedMono c code
      | stream id code =>
        by_cases ht : start.type = 0x00
        · simp only [ht, ↓reduceIte]
          exact andThen_closedMono c _ _ (Connection.countData_closedMono c start.length)
            (fun _ => Connection.failed_closedMono _ _)
        · simp only [ht, ↓reduceIte]
          exact andThen_closedMono c (c, [], []) _ (Connection.ClosedMono.refl c)
            (fun _ => Connection.failed_closedMono c (.stream id code))
  | none =>
    dsimp only
    cases hok : (c.theirs.isSome || decide (start.type = 0x04)) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases why with
      | connection code => exact Connection.fail_closedMono c code
      | stream id code =>
        by_cases ht : start.type = 0x00
        · simp only [ht, ↓reduceIte]
          exact andThen_closedMono c _ _ (Connection.countData_closedMono c start.length)
            (fun _ => Connection.failed_closedMono _ _)
        · simp only [ht, ↓reduceIte]
          exact andThen_closedMono c (c, [], []) _ (Connection.ClosedMono.refl c)
            (fun _ => Connection.failed_closedMono c (.stream id code))

private theorem Connection.misplaced_closedMono (isAuthoritative : Head → Bool)
    (c : Connection) (why : Failure) (frame : Frame) (hwf : c.WF) :
    c.ClosedMono (c.misplaced isAuthoritative why frame).1 := by
  unfold Connection.misplaced
  cases why with
  | connection code => cases frame <;> exact Connection.fail_closedMono c _
  | stream id code =>
    cases frame with
    | continuation _ => exact Connection.fail_closedMono c ErrorCode.PROTOCOL_ERROR
    | data df =>
      exact andThen_closedMono c _ _ (Connection.countData_closedMono c df.payload)
        (fun _ => Connection.failed_closedMono _ _)
    | headers hf =>
      exact andThen_closedMono c _ _ (Connection.act_closedMono isAuthoritative c true (.headers hf) hwf)
        (fun _ => Connection.failed_closedMono _ _)
    | _ => exact Connection.failed_closedMono c (.stream id code)

/-- `Connection.receive` never reopens any closed stream (tracked or skipped). -/
theorem Connection.receive_closedMono (isAuthoritative : Head → Bool) (c : Connection)
    (frame : Received) (hwf : c.WF) :
    c.ClosedMono (c.receive isAuthoritative frame).1 := by
  have step_err : ∀ (c₁ : Connection) (why : Failure) (start : FrameStart),
      c₁.ClosedMono
        (if c₁.choices.mostIdle < c₁.idle then c₁.fail ErrorCode.ENHANCE_YOUR_CALM
         else c₁.refuse why start).1 := by
    intro c₁ why start
    by_cases hidle : c₁.choices.mostIdle < c₁.idle
    · rw [ite_eq_left hidle]; exact Connection.fail_closedMono c₁ ErrorCode.ENHANCE_YOUR_CALM
    · rw [ite_eq_right hidle]; exact Connection.refuse_closedMono c₁ why start
  have step_ok : ∀ (c₁ : Connection) (f : Frame), c₁.WF →
      c₁.ClosedMono
        (if c₁.choices.mostIdle < c₁.idle then c₁.fail ErrorCode.ENHANCE_YOUR_CALM
         else if c₁.choices.checksPadding && !(paddingOf f).toList.all (· == 0) then c₁.fail ErrorCode.PROTOCOL_ERROR
         else match c₁.block, f with
           | some block, .continuation next =>
             if next.stream_identifier != block.id then c₁.fail ErrorCode.PROTOCOL_ERROR
             else c₁.addToBlock isAuthoritative { block with bytes := block.bytes ++ next.field_block_fragment } next.end_headers_flag
           | some _, _ => c₁.fail ErrorCode.PROTOCOL_ERROR
           | none, f =>
             let isFirst := match f with
               | .settings sf => !sf.ack_flag
               | _ => false
             let id := streamOf f
             if c₁.theirs.isNone && !isFirst then c₁.fail ErrorCode.PROTOCOL_ERROR
             else if id = 0 then c₁.act isAuthoritative false f
             else if id % 2 = 0 && c₁.ending.any (· < id) && id ≤ c₁.lastPromised then c₁.act isAuthoritative true f
             else
               let (state, closed) := c₁.stateOf id
               match state.receive true closed id f with
               | .yes => c₁.act isAuthoritative false f
               | .dropped =>
                 let isLate := c₁.choices.detectsLate && !(f matches .rst_stream _ | .window_update _) &&
                   (c₁.stream? id).any fun stream => stream.closedAt < c₁.settingsDone
                 if isLate then c₁.fail ErrorCode.PROTOCOL_ERROR else c₁.act isAuthoritative true f
               | .failed why => c₁.misplaced isAuthoritative why f).1 := by
    intro c₁ f hc₁_wf
    by_cases hidle : c₁.choices.mostIdle < c₁.idle
    · rw [ite_eq_left hidle]; exact Connection.fail_closedMono c₁ ErrorCode.ENHANCE_YOUR_CALM
    · rw [ite_eq_right hidle]
      by_cases hpad : (c₁.choices.checksPadding && !(paddingOf f).toList.all (· == 0)) = true
      · rw [ite_eq_left hpad]; exact Connection.fail_closedMono c₁ ErrorCode.PROTOCOL_ERROR
      · rw [ite_eq_right hpad]
        cases hb : c₁.block with
        | some b =>
          cases f with
          | continuation cf =>
            dsimp only
            by_cases hne : (cf.stream_identifier != b.id) = true
            · rw [ite_eq_left hne]; exact Connection.fail_closedMono c₁ ErrorCode.PROTOCOL_ERROR
            · rw [ite_eq_right hne]
              exact Connection.addToBlock_closedMono isAuthoritative c₁ _ cf.end_headers_flag hc₁_wf
                (fun p hp => by have hbwf := hc₁_wf.block_wf b hb; rw [hp] at hbwf; exact hbwf)
          | _ => exact Connection.fail_closedMono c₁ ErrorCode.PROTOCOL_ERROR
        | none =>
          dsimp only
          clear hpad hidle
          by_cases h1 : (c₁.theirs.isNone && !(match f with | .settings sf => !sf.ack_flag | _ => false)) = true
          · rw [ite_eq_left h1]; exact Connection.fail_closedMono c₁ ErrorCode.PROTOCOL_ERROR
          · rw [ite_eq_right h1]
            by_cases hz : streamOf f = 0
            · rw [ite_eq_left hz]; exact Connection.act_closedMono isAuthoritative c₁ false f hc₁_wf
            · rw [ite_eq_right hz]
              by_cases hgo : (decide (streamOf f % 2 = 0) && c₁.ending.any (· < streamOf f) && decide (streamOf f ≤ c₁.lastPromised)) = true
              · rw [ite_eq_left hgo]; exact Connection.act_closedMono isAuthoritative c₁ true f hc₁_wf
              · rw [ite_eq_right hgo]
                cases hrx : (c₁.stateOf (streamOf f)).1.receive true (c₁.stateOf (streamOf f)).2 (streamOf f) f with
                | yes => exact Connection.act_closedMono isAuthoritative c₁ false f hc₁_wf
                | dropped =>
                  dsimp only
                  clear hrx
                  have hif : ∀ (b : Bool), c₁.ClosedMono
                      (if b then c₁.fail ErrorCode.PROTOCOL_ERROR else c₁.act isAuthoritative true f).1 := by
                    intro b; cases b
                    · exact Connection.act_closedMono isAuthoritative c₁ true f hc₁_wf
                    · exact Connection.fail_closedMono c₁ ErrorCode.PROTOCOL_ERROR
                  exact hif _
                | failed why => exact Connection.misplaced_closedMono isAuthoritative c₁ why f hc₁_wf
  unfold Connection.receive
  by_cases hcl : c.isClosed = true
  · rw [ite_eq_left hcl]; exact Connection.ClosedMono.refl c
  · rw [ite_eq_right hcl]
    cases frame with
    | error p =>
      exact (closedMono_of_meta c { c with idle := c.idle + 1 } rfl rfl rfl).trans
        (step_err { c with idle := c.idle + 1 } p.1 p.2)
    | ok f =>
      cases hi : isIdle f with
      | true =>
        simp only [hi, ↓reduceIte]
        have hc₁_wf : ({ c with idle := c.idle + 1 } : Connection).WF :=
          ⟨hwf.lastOwn_odd, hwf.id_le_last, hwf.block_wf⟩
        exact (closedMono_of_meta c { c with idle := c.idle + 1 } rfl rfl rfl).trans
          (step_ok { c with idle := c.idle + 1 } f hc₁_wf)
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte]
        exact step_ok c f hwf

/-- Receiving any frame other than a matching `CONTINUATION` while a header block is open fails
the connection with `PROTOCOL_ERROR`. -/
theorem Connection.receive_during_block_rejects_other
    (isAuthoritative : Head → Bool) (c : Connection) (b : Block) (f : Frame)
    (hopen : c.isClosed = false)
    (hnotIdle : c.idle + 1 ≤ c.choices.mostIdle)
    (hpad : c.choices.checksPadding = false ∨ (paddingOf f).toList.all (· == 0) = true)
    (hb : c.block = some b)
    (hother : ∀ cf : ContinuationFrame, f = .continuation cf → cf.stream_identifier ≠ b.id) :
    (c.receive isAuthoritative (.ok f)).1.isClosed = true ∧
    (c.receive isAuthoritative (.ok f)).2.2 = [.failed ErrorCode.PROTOCOL_ERROR] := by
  unfold Connection.receive
  simp only [hopen, Bool.false_eq_true, ↓reduceIte]
  cases hi : isIdle f with
  | true =>
    have hle : ¬(c.choices.mostIdle < c.idle + 1) := by omega
    simp only [↓reduceIte, hle]
    have hp : (c.choices.checksPadding && !(paddingOf f).toList.all (· == 0)) = false := by
      rcases hpad with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hp, Bool.false_eq_true, ↓reduceIte, hb]
    cases f with
    | continuation cf =>
      have hne : (cf.stream_identifier != b.id) = true := bne_iff_ne.mpr (hother cf rfl)
      simp [hne, Connection.fail]
    | _ => simp [Connection.fail]
  | false =>
    have hle : ¬(c.choices.mostIdle < c.idle) := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hle]
    have hp : (c.choices.checksPadding && !(paddingOf f).toList.all (· == 0)) = false := by
      rcases hpad with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hp, Bool.false_eq_true, ↓reduceIte, hb]
    cases f with
    | continuation cf =>
      have hne : (cf.stream_identifier != b.id) = true := bne_iff_ne.mpr (hother cf rfl)
      simp [hne, Connection.fail]
    | _ => simp [Connection.fail]

/-- Receiving any frame other than a non-ACK `SETTINGS` before the server's preface fails the
connection with `PROTOCOL_ERROR`. -/
theorem Connection.receive_before_preface_rejects_non_settings
    (isAuthoritative : Head → Bool) (c : Connection) (f : Frame)
    (hopen : c.isClosed = false)
    (hnotIdle : c.idle + 1 ≤ c.choices.mostIdle)
    (hpad : c.choices.checksPadding = false ∨ (paddingOf f).toList.all (· == 0) = true)
    (hb : c.block = none)
    (hpreface : c.theirs = none)
    (hnotSet : ∀ sf : SettingsFrame, f = .settings sf → sf.ack_flag = true) :
    (c.receive isAuthoritative (.ok f)).1.isClosed = true ∧
    (c.receive isAuthoritative (.ok f)).2.2 = [.failed ErrorCode.PROTOCOL_ERROR] := by
  unfold Connection.receive
  simp only [hopen, Bool.false_eq_true, ↓reduceIte]
  cases hi : isIdle f with
  | true =>
    have hle : ¬(c.choices.mostIdle < c.idle + 1) := by omega
    simp only [↓reduceIte, hle]
    have hp : (c.choices.checksPadding && !(paddingOf f).toList.all (· == 0)) = false := by
      rcases hpad with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hp, Bool.false_eq_true, ↓reduceIte, hb]
    cases f with
    | settings sf =>
      have hack : sf.ack_flag = true := hnotSet sf rfl
      simp [hpreface, hack, Connection.fail]
    | _ => simp [hpreface, Connection.fail]
  | false =>
    have hle : ¬(c.choices.mostIdle < c.idle) := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hle]
    have hp : (c.choices.checksPadding && !(paddingOf f).toList.all (· == 0)) = false := by
      rcases hpad with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hp, Bool.false_eq_true, ↓reduceIte, hb]
    cases f with
    | settings sf =>
      have hack : sf.ack_flag = true := hnotSet sf rfl
      simp [hpreface, hack, Connection.fail]
    | _ => simp [hpreface, Connection.fail]

/-- A closed connection accepts no frames and changes no state. -/
theorem Connection.receive_when_closed (isAuthoritative : Head → Bool) (c : Connection)
    (frame : Received) (h : c.isClosed = true) :
    c.receive isAuthoritative frame = (c, [], []) := by
  simp [Connection.receive, h]

/-- A client always rejects `PRIORITY_UPDATE` frames with a connection `PROTOCOL_ERROR`. -/
theorem Connection.act_rejects_priority_update (isAuthoritative : Head → Bool) (c : Connection)
    (isDropped : Bool) (pf : PriorityUpdateFrame) :
    (c.act isAuthoritative isDropped (.priority_update pf)).1.isClosed = true ∧
    (c.act isAuthoritative isDropped (.priority_update pf)).2.2 = [.failed ErrorCode.PROTOCOL_ERROR] := by
  simp [Connection.act, Connection.fail]

end Net.Http2

/-- spec 069 FR23: how a client of HTTP/2 keeps to the states of its streams (RFC 9113, 5.1). It says:

1. of the states alone, that no move leaves `closed` or leads to `idle`, that no moves lead back, and which state a `RST_STREAM`
   closes;
2. which frames do not go out on a closed and on an idle stream, what becomes of each that comes on an idle one, and that a
   frame on the wrong kind of stream is an error of the connection;
3. of what a client sends (`request`, `sendData`, `sendTrailers`, `abort`, `prioritize`), that it goes out in a state that
   allows it, and that closed streams stay closed;
4. of `receive`, that a closed connection takes nothing, and that no frame opens a closed stream again on a connection that is
   well formed (`Connection.WF`).

A connection begins well formed (`Connection.start_wf`), and a request keeps it so. That what comes from the peer keeps it so is
not proved yet, so this says nothing of a whole connection. All states with all frames are in `State.canSend_respects_state` and
`State.receive_respects_state`, and an open field block, the first `SETTINGS` and `PRIORITY_UPDATE` in the three theorems before
this one. -/
theorem Net.h2_states_respected :
    let open' := Net.Http2.State.open
    -- 1. State.after lifecycle invariants
    (∀ (m : Net.Http2.Move), Net.Http2.State.closed.after m = none) ∧
    (∀ (ms : List Net.Http2.Move) (s : Net.Http2.State),
      ms.foldlM Net.Http2.State.after .closed = some s → s = .closed) ∧
    (∀ (s : Net.Http2.State) (m : Net.Http2.Move), s.after m ≠ some .idle) ∧
    (∀ (ms : List Net.Http2.Move) (s s' : Net.Http2.State),
      ms.foldlM Net.Http2.State.after s = some s' → Net.Http2.State.le s s') ∧
    (∀ (s : Net.Http2.State),
      (s.after .sendReset = some .closed ↔ s ≠ .idle ∧ s ≠ .closed) ∧
      (s.after .receiveReset = some .closed ↔ s ≠ .idle ∧ s ≠ .closed)) ∧
    -- 2. State.canSend / State.receive / placement invariants
    (∀ (isClient : Bool) (f : Net.Http2.Frame),
      (match f with
       | .data _ | .headers _ | .push_promise _ | .rst_stream _ | .window_update _ =>
         Net.Http2.State.closed.canSend isClient f = false
       | _ => True)) ∧
    (∀ (isClient : Bool) (f : Net.Http2.Frame),
      (match f with
       | .data _ | .push_promise _ | .rst_stream _ | .window_update _ | .continuation _ =>
         Net.Http2.State.idle.canSend isClient f = false
       | _ => True)) ∧
    (∀ (most length type flags id : Nat),
      Net.Http2.isInPlace type id = false →
      Net.Http2.headerFailure? most length type flags id = some (.connection Net.Http2.ErrorCode.PROTOCOL_ERROR)) ∧
    (∀ (isClient : Bool) (c : Net.Http2.Closed) (id : Nat) (f : Net.Http2.Frame),
      match f with
      | .priority _ | .unknown _ => Net.Http2.State.idle.receive isClient c id f = .yes
      | .headers _ => Net.Http2.State.idle.receive isClient c id f =
          if isClient then .failed (.connection Net.Http2.ErrorCode.PROTOCOL_ERROR) else .yes
      | _ => Net.Http2.State.idle.receive isClient c id f =
          .failed (.connection Net.Http2.ErrorCode.PROTOCOL_ERROR)) ∧
    -- 3. Connection-level sending invariants
    (∀ (own own' : Net.Http2.Connection) (head : Net.Http2.Head) (hasContent : Bool)
      (picked : List Net.Hpack.Representation) (order : List String)
      (priority : Option (Bool × Nat × Nat)) (known : Net.Http1.Knowledge)
      (id : Nat) (frames : List Net.Http2.Frame),
      own.WF → own.request head hasContent picked order priority known = some (own', id, frames) →
      id = own.next ∧ (own.stateOf id).1 = .idle ∧ own'.WF ∧ own.ClosedMono own') ∧
    (∀ (own own' : Net.Http2.Connection) (id : Nat) (data : Net.Bytes) (isEnd : Bool)
      (padding : Option Nat) (frames : List Net.Http2.Frame),
      own.sendData id data isEnd padding = some (own', frames) →
      ∃ (s s' : Net.Http2.State) (df : Net.Http2.DataFrame),
        (own.stateOf id).1 = s ∧ frames = [.data df] ∧
        s.canSend true (.data df) = true ∧ (s = open' ∨ s = .halfClosedRemote) ∧
        s' = (if isEnd then (s.after .sendEnd).getD s else s) ∧
        (own'.stateOf id).1 = s' ∧ own.ClosedMono own') ∧
    (∀ (own own' : Net.Http2.Connection) (id : Nat) (known : Net.Http1.Knowledge)
      (fields : Net.Http.Fields) (picked : List Net.Hpack.Representation) (frames : List Net.Http2.Frame),
      own.sendTrailers id known fields picked = some (own', frames) →
      ∃ (s s' : Net.Http2.State) (hf : Net.Http2.HeadersFrame) (rest : List Net.Http2.Frame),
        (own.stateOf id).1 = s ∧ (s = open' ∨ s = .halfClosedRemote) ∧
        s.after .sendEnd = some s' ∧ frames = .headers hf :: rest ∧
        s.canSend true (.headers hf) = true ∧
        (own'.stateOf id).1 = s' ∧ own.ClosedMono own') ∧
    (∀ (own : Net.Http2.Connection) (id code : Nat),
      ((own.stateOf id).1 = .idle ∨ (own.stateOf id).1 = .closed →
        (own.abort id code).2 = [] ∧ (own.abort id code).1 = own) ∧
      own.ClosedMono (own.abort id code).1) ∧
    (∀ (own : Net.Http2.Connection) (id : Nat) (priority : Net.Http.Priority)
      (frames : List Net.Http2.Frame),
      own.prioritize id priority = some frames →
      id ≠ 0 ∧ (own.stateOf id).1 ≠ .closed ∧ (id % 2 = 0 → (own.stateOf id).1 ≠ .idle)) ∧
    -- 4. Connection-level receive & closed-stream monotonicity
    (∀ (isAuthoritative : Net.Http2.Head → Bool) (c : Net.Http2.Connection)
      (frame : Net.Http2.Received),
      c.isClosed = true → c.receive isAuthoritative frame = (c, [], [])) ∧
    (∀ (isAuthoritative : Net.Http2.Head → Bool) (c : Net.Http2.Connection)
      (frame : Net.Http2.Received),
      c.WF → c.ClosedMono (c.receive isAuthoritative frame).1) := by
  refine ⟨Net.Http2.State.after_closed,
    Net.Http2.State.foldlM_after_closed,
    Net.Http2.State.after_ne_idle,
    Net.Http2.State.foldlM_after_le,
    fun s => ⟨(Net.Http2.State.after_reset_iff s).1, (Net.Http2.State.after_reset_iff s).2.1⟩,
    Net.Http2.State.canSend_closed_forbidden,
    Net.Http2.State.canSend_idle_forbidden,
    Net.Http2.headerFailure?_not_inPlace,
    fun isClient c id f => by
      cases f <;> cases isClient <;> simp [Net.Http2.State.receive],
    fun _ _ _ _ _ _ _ _ _ _ hwf h =>
      let r := Net.Http2.Connection.request_respects_state hwf h
      ⟨r.1, r.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2⟩,
    fun own own' id data isEnd padding frames h => by
      obtain ⟨st, st', df, hs, hf, hcan, hor, hst', hs', hmono⟩ :=
        Net.Http2.Connection.sendData_respects_state h
      exact ⟨st.state, st'.state, df, by simp [Net.Http2.Connection.stateOf, hs],
        hf, hcan, hor, hst', by simp [Net.Http2.Connection.stateOf, hs'], hmono⟩,
    fun own own' id known fields picked frames h => by
      obtain ⟨st, st', hf, rest, hs, hor, hafter, hframes, hcan, _, hs', hmono⟩ :=
        Net.Http2.Connection.sendTrailers_respects_state h
      exact ⟨st.state, st'.state, hf, rest, by simp [Net.Http2.Connection.stateOf, hs],
        hor, hafter, hframes, hcan, by simp [Net.Http2.Connection.stateOf, hs'], hmono⟩,
    fun own id code =>
      let r := Net.Http2.Connection.abort_respects_state own id code
      ⟨r.1, r.2.2⟩,
    fun own id priority frames h =>
      let r := Net.Http2.Connection.prioritize_respects_state h
      ⟨r.1, r.2.1, r.2.2.2.2⟩,
    Net.Http2.Connection.receive_when_closed,
    Net.Http2.Connection.receive_closedMono⟩
