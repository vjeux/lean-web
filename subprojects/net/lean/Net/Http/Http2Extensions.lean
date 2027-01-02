import Net.Gen.Packets.Http3
import Net.Http.Http2

/-!
# Two extensions of HTTP/2

What the frames ALTSVC (RFC 7838, 4) and ORIGIN (RFC 8336, 2) have in them. For the frames of HTTP/2 itself both are of a type that nobody
knows, and who does not support them passes over them.
-/

namespace Net.Http2

open Net.Http

/-- "The ALTSVC frame type is 0xa (decimal 10)" (RFC 7838, 4). -/
def altSvcType : Nat := 0x0a

/-- "The ORIGIN frame type is 0xc (decimal 12)" (RFC 8336, 2.1). -/
def originType : Nat := 0x0c

/-- The payload of an ALTSVC frame (RFC 7838, 4). Origin-Len is "[a]n unsigned, 16-bit integer indicating the length, in octets, of the
Origin field." -/
structure AltSvcPayload where
  /-- "An OPTIONAL sequence of characters containing the ASCII serialization of an origin […] to which the alternative service is
  applicable." -/
  origin : Bytes
  /-- "A sequence of octets (length determined by subtracting the length of all preceding fields from the frame length) containing a value
  identical to the Alt-Svc field value defined in Section 3". -/
  alt_svc_field_value : Bytes
deriving DecidableEq, Repr

/-- How it is written. [RFC 7838: 4/8, 11, 13] -/
def AltSvcPayload.codec : Whole AltSvcPayload :=
  ((((Codec.number 2).called "Origin-Len").and fun origin_len => (Codec.bytes origin_len).called "Origin").andAll fun _ =>
    Whole.rest.called "Alt-Svc-Field-Value").without
    (fun ((_, origin), alt_svc_field_value) => { origin, alt_svc_field_value })
    (fun own => ((own.origin.size, own.origin), own.alt_svc_field_value))
    (fun ((origin_len, _), _) => origin_len)
    (fun ((origin_len, origin), alt_svc_field_value) h => by dsimp only at h; cases h; rfl)

/-- The payload of an ORIGIN frame: "zero or more instances of the Origin-Entry field", each "a length-delimited string" (RFC 8336, 2.1),
which HTTP/3 has too: "The ORIGIN frame has a layout that is nearly identical to the layout used in HTTP/2" (RFC 9412, 2.1). [RFC 8336: 2.1/2, 4, 6] -/
def originPayload : Whole (List Http3.OriginEntry) :=
  Whole.many Http3.OriginEntry.codec

/-- What an alternative service is for. "An ALTSVC frame from a server to a client on a stream other than stream 0 indicates that the
conveyed alternative service is associated with the origin of that stream", and one "on stream 0 indicates that the conveyed alternative
service is associated with the origin contained in the Origin field of the frame" (RFC 7838, 4). -/
inductive About where
  | stream (id : Nat)
  | origin (own : Origin)
deriving DecidableEq, Repr

/-- What a frame of the two says to a client. -/
inductive Extension where
  /-- Where the resources of an origin are, too, as a value of `Alt-Svc` (RFC 7838, 4). -/
  | alternatives (about : About) (value : Bytes)
  /-- Origins that the server "would like the client to consider as members of the Origin Set" (RFC 8336, 2). -/
  | origins (all : List Origin)
deriving DecidableEq, Repr

/-- What a frame of another type than those of RFC 9113 says to a client; `none` when nobody has to look at it.

* "An ALTSVC frame on stream 0 with empty (length 0) "Origin" information is invalid and MUST be ignored. An ALTSVC frame on a stream
  other than stream 0 containing non-empty "Origin" information is invalid and MUST be ignored" (RFC 7838, 4). What stands there and is no
  origin says nothing either, and neither does a frame without a value, for that is none of `Alt-Svc`.
* "The ORIGIN frame MUST be sent on stream 0; an ORIGIN frame on any other stream is invalid and MUST be ignored", and so is one with one of
  "[t]he first four flags (0x1, 0x2, 0x4, and 0x8)". "Each ASCII-Origin field in the frame's payload MUST be parsed as an ASCII serialization
  of an origin ([RFC6454], Section 6.2). If parsing fails, the field MUST be ignored" (RFC 8336, 2.2), and so is one that goes on behind the
  end of the frame.
* An ALTSVC frame without all of its origin "is too small to contain mandatory frame data": an error FRAME_SIZE_ERROR, of the connection on
  stream 0 and else of the stream (RFC 9113, 4.2).

[RFC 7838: 4/5, 12; RFC 8336: 2.1/7; 2.2/7, 8; A/7, 9, 13, 15, 16] -/
def Extension.read? (frame : HttpFrame) : Except Failure (Option Extension) :=
  let id := frame.stream_identifier
  let short : Failure := if id = 0 then .connection ErrorCode.FRAME_SIZE_ERROR else .stream id ErrorCode.FRAME_SIZE_ERROR
  if frame.type = altSvcType then
    match AltSvcPayload.codec.parse frame.frame_payload with
    | .ok own =>
      let about := if id = 0 then (Origin.parse? own.origin).map .origin else if own.origin.size = 0 then some (.stream id) else none
      .ok (if own.alt_svc_field_value.size = 0 then none else about.map (.alternatives · own.alt_svc_field_value))
    | .error _ => .error short
  else if frame.type = originType && id = 0 && frame.flags % 16 = 0 then
    .ok (some (.origins ((entries frame.frame_payload.size 0).filterMap fun one => Origin.parse? one.ascii_origin)))
  else .ok none
where
  /-- The entries from a place on, up to the first one that is not whole. Each has two bytes at least. -/
  entries : (fuel pos : Nat) → List Http3.OriginEntry
    | 0, _ => []
    | fuel + 1, pos => match Http3.OriginEntry.codec.read frame.frame_payload pos with
      | .ok (one, next) => one :: entries fuel next
      | .error _ => []

/-- An ALTSVC frame: on stream 0 with the origin that it is about, and on a stream without one (RFC 7838, 4). `none` for an origin that is
longer than its length can say. -/
def altSvcFrame? (about : About) (value : Bytes) : Option Frame := do
  let (id, origin) : Nat × Bytes := match about with
    | .stream id => (id, .empty)
    | .origin own => (0, own.ascii)
  let .ok frame_payload := AltSvcPayload.codec.write { origin, alt_svc_field_value := value } | none
  return .unknown { type := altSvcType, flags := 0, stream_identifier := id, frame_payload }

/-- ORIGIN frames with these origins, as few as there can be when none has more than `most` bytes: "senders are encouraged to include as
many origins as practical within a single ORIGIN frame" (RFC 8336, B). Without an origin it is an empty one. `none` when one of them has
no room in a frame. -/
def originFrames? (most : Nat) (all : List Origin) : Option (List Frame) :=
  (go [] 0 (all.map Origin.ascii)).mapM fun part => do
    let .ok frame_payload := originPayload.write (part.map ({ ascii_origin := · })) | none
    guard (frame_payload.size ≤ most)
    return .unknown { type := originType, flags := 0, stream_identifier := 0, frame_payload }
where
  /-- The entries of each frame. `now` are those of the last one, backwards, and `size` is how many bytes they have. -/
  go (now : List Bytes) (size : Nat) : List Bytes → List (List Bytes)
    | [] => [now.reverse]
    | own :: more =>
      let next := size + 2 + own.size
      if most < next && !now.isEmpty then now.reverse :: go [own] (2 + own.size) more else go (own :: now) next more

end Net.Http2
