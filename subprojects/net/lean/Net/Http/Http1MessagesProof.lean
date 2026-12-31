import Net.Http.Http1Messages

/-!
# Where one request ends and the next one begins

Proofs about `Net.Http1.Parser`: no byte of a request's content is a part of another request, whatever comes and whatever a server does
with what it is told (RFC 9112, 6.3 and 9.3; spec 069 FR23). What has a content that is read tells its bytes as content (`content_is_content`,
`chunk_is_content`), and another request begins only behind its end (`begins_behind_ends`). Behind one whose content is not read nothing
begins any more (`nothing_behind_unread`).
-/

namespace Net.Http1

open Net.Http

/-- What whoever has a reader can do with it. -/
inductive Call where
  | feed (bytes : List UInt8)
  | answer (follows : Follows)
  | closes
  | again
  | finish

/-- The reader behind a call, and what it has told. -/
def Parser.call (own : Parser) : Call → Parser × Option Piece
  | .feed bytes => ((own.next bytes).1, (own.next bytes).2.1)
  | .answer follows => (own.answer follows, none)
  | .closes => (own.closes, none)
  | .again => (own.again, none)
  | .finish => own.finish

/-- All that is told by some calls, one after the other. -/
def Parser.calls (own : Parser) : List Call → List Piece
  | [] => []
  | one :: more => (own.call one).2.toList ++ (own.call one).1.calls more

/-! ## A content that is not read -/

/-- No other message can come: the last one is over, or something was wrong. -/
def Parser.IsOver (own : Parser) : Prop :=
  match own.place with
  | .last | .failed _ => True
  | .done => own.persists = false ∧ own.follows.another = false ∧ own.isInterim = false
  | _ => False

/-- What can still be told then. -/
def Piece.IsLast : Piece → Prop
  | .ends persists => persists = false
  | .failed _ => True
  | _ => False

theorem Parser.IsOver.next {own : Parser} (isOver : own.IsOver) (bytes : List UInt8) :
    (own.next bytes).1.IsOver ∧ ∀ piece, (own.next bytes).2.1 = some piece → piece.IsLast := by
  unfold Parser.IsOver at isOver
  cases at_ : own.place <;> simp only [at_] at isOver
  case last =>
    simp only [Parser.next, at_]
    repeat' split
    all_goals simp [Parser.IsOver, Piece.IsLast]
  case failed => simp [Parser.next, at_, Parser.IsOver, Piece.IsLast]
  case done => simp [Parser.next, at_, isOver, Parser.IsOver, Piece.IsLast]

theorem Parser.IsOver.call {own : Parser} (isOver : own.IsOver) (one : Call) :
    (own.call one).1.IsOver ∧ ∀ piece, (own.call one).2 = some piece → piece.IsLast := by
  cases one with
  | feed bytes => exact isOver.next bytes
  | answer | closes | again | finish =>
    unfold Parser.IsOver at isOver
    cases at_ : own.place <;> simp only [at_] at isOver
    all_goals simp [Parser.call, Parser.answer, Parser.closes, Parser.again, Parser.finish, at_, isOver, Parser.IsOver, Piece.IsLast]

theorem Parser.IsOver.calls {own : Parser} (isOver : own.IsOver) (all : List Call) :
    ∀ piece ∈ own.calls all, piece.IsLast := by
  induction all generalizing own with
  | nil => simp [Parser.calls]
  | cons one more step =>
    intro piece isTold
    simp only [Parser.calls, List.mem_append, Option.mem_toList] at isTold
    exact isTold.elim (isOver.call one |>.2 piece) (step (isOver.call one).1 piece)

/-- spec 069 FR23: behind a request whose content a server does not read, nothing is told but its end, whatever bytes come and whatever
is called: it "MUST read the entire request message body or close the connection after sending its response; otherwise, the remaining
data on a persistent connection would be misinterpreted as the next request" (RFC 9112, 9.3). -/
theorem nothing_behind_unread (own : Parser) (head : Message) (length : Except Error Length) (method target : Bytes)
    (at_ : own.place = .answer head length) (isRequest : head.start = .request method target)
    (hasContent : length ≠ .ok .none ∧ length ≠ .ok (.exactly 0)) (another : Bool) (all : List Call) :
    ∀ piece ∈ (own.answer { content := false, another }).calls all, piece.IsLast := by
  refine Parser.IsOver.calls ?_ all
  simp only [Parser.answer, at_, isRequest]
  split <;> simp_all [Parser.IsOver]

/-! ## A content that is read -/

/-- spec 069 FR23: the bytes of a content are told as that, as many as it has, and those behind them are left. -/
theorem content_is_content (own : Parser) (n : Nat) (at_ : own.place = .exactly n) (bytes : List UInt8) (isSome : bytes ≠ []) :
    (own.next bytes).2 = (some (.content ⟨(bytes.take n).toArray⟩), bytes.drop n) := by
  have isFull : bytes.isEmpty = false := by simpa using isSome
  simp [Parser.next, at_, isFull]

/-- spec 069 FR23: and so are those of a chunk. -/
theorem chunk_is_content (own : Parser) (n : Nat) (at_ : own.place = .data n) (bytes : List UInt8) (isSome : bytes ≠ []) :
    (own.next bytes).2 = (some (.content ⟨(bytes.take n).toArray⟩), bytes.drop n) := by
  have isFull : bytes.isEmpty = false := by simpa using isSome
  simp [Parser.next, at_, isFull]

/-- In a message, from its first line to its end, or behind something wrong. -/
def Parser.IsInside (own : Parser) : Prop :=
  match own.place with
  | .before | .last | .another => False
  | _ => True

/-- What a call from inside of a message does: it stays there and no message begins, or it tells the end. -/
def StaysInside (after : Parser × Option Piece) : Prop :=
  after.1.IsInside ∧ after.2 ≠ some .begins ∨ ∃ persists, after.2 = some (.ends persists)

theorem Parser.IsInside.next {own : Parser} (isInside : own.IsInside) (bytes : List UInt8) :
    StaysInside ((own.next bytes).1, (own.next bytes).2.1) := by
  unfold Parser.IsInside at isInside
  unfold StaysInside
  cases at_ : own.place <;> simp only [at_] at isInside
  case done => exact .inr ⟨own.persists || own.isInterim && !own.departs.endsBehindInterim, by simp [Parser.next, at_]⟩
  all_goals
    left
    simp only [Parser.next, at_]
    repeat' split
    all_goals simp_all [Parser.IsInside]

theorem Parser.IsInside.call {own : Parser} (isInside : own.IsInside) (one : Call) : StaysInside (own.call one) := by
  cases one with
  | feed bytes => exact isInside.next bytes
  | finish =>
    unfold Parser.IsInside at isInside
    cases at_ : own.place <;> simp only [at_] at isInside
    all_goals simp [Parser.call, Parser.finish, at_, StaysInside, Parser.IsInside]
  | answer follows =>
    unfold Parser.IsInside at isInside
    left
    cases at_ : own.place <;> simp only [at_] at isInside
    all_goals
      simp only [Parser.call, Parser.answer, at_]
      repeat' split
      all_goals simp_all [Parser.IsInside]
  | closes | again =>
    unfold Parser.IsInside at isInside
    left
    cases at_ : own.place <;> simp only [at_] at isInside
    all_goals simp [Parser.call, Parser.closes, Parser.again, at_, Parser.IsInside]

/-- spec 069 FR23: once a message has begun, another one begins only behind its end, whatever bytes come, however they are cut, and whatever
is called. -/
theorem begins_behind_ends {own : Parser} (isInside : own.IsInside) (all : List Call) (before after : List Piece)
    (isTold : own.calls all = before ++ .begins :: after) : ∃ persists, .ends persists ∈ before := by
  induction all generalizing own before with
  | nil => simp [Parser.calls] at isTold
  | cons one more step =>
    simp only [Parser.calls] at isTold
    cases told : (own.call one).2 with
    | none =>
      rw [told] at isTold
      rcases isInside.call one with ⟨stays, _⟩ | ⟨persists, ends⟩
      · exact step stays before isTold
      · simp [told] at ends
    | some piece =>
      rw [told] at isTold
      cases before with
      | nil =>
        have : piece = .begins := by simpa using (List.cons.inj isTold).1
        rcases isInside.call one with ⟨_, isOther⟩ | ⟨persists, ends⟩
        · exact absurd (told.trans (congrArg some this)) isOther
        · rw [told, this] at ends; cases ends
      | cons first rest =>
        have isFirst : piece = first := by simpa using (List.cons.inj isTold).1
        have isRest : (own.call one).1.calls more = rest ++ .begins :: after := by simpa using (List.cons.inj isTold).2
        rcases isInside.call one with ⟨stays, _⟩ | ⟨persists, ends⟩
        · obtain ⟨persists, isThere⟩ := step stays rest isRest
          exact ⟨persists, List.mem_cons_of_mem _ isThere⟩
        · refine ⟨persists, ?_⟩
          rw [told] at ends
          simp [← isFirst, Option.some.inj ends]

/-- And a message begins with being told, which leaves its reader inside of it. -/
theorem begun_is_inside (own : Parser) (bytes : List UInt8) (isTold : (own.next bytes).2.1 = some .begins) :
    (own.next bytes).1.IsInside := by
  cases at_ : own.place
  case before =>
    revert isTold
    simp only [Parser.next, at_]
    generalize (if own.isServer || own.departs.skipsLinesBefore then _ else _ : List UInt8) = left
    split <;> simp [Parser.IsInside]
  all_goals
    exfalso
    revert isTold
    simp only [Parser.next, at_]
    repeat' split
    all_goals simp_all

end Net.Http1
