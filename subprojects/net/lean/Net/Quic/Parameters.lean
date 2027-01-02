import Net.Gen.Packets.Quic
import Net.Gen.Registries.Quic
import Net.Quic.StreamKind

/-!
# Transport parameters

What each endpoint declares of itself during the handshake (RFC 9000, 7.4 and 18): how much it takes, how long it waits, and the connection IDs
that were used. "Transport parameters are declarations that are made unilaterally by each endpoint. Each endpoint can choose values for transport
parameters independent of the values chosen by its peer" (RFC 9000, 7.4).
-/

namespace Net.Quic

/-- The identifier of the parameter for datagrams (RFC 9221, 3): "Support for receiving the DATAGRAM frame types is advertised by means of a QUIC
transport parameter (name=max_datagram_frame_size, value=0x20)." -/
def ParameterId.max_datagram_frame_size : Nat := 0x20

/-- "The grease_quic_bit transport parameter (0x2ab2) is defined for QUIC version 1" (RFC 9287, 3). -/
def ParameterId.grease_quic_bit : Nat := 0x2ab2

/-- "In QUIC version 1, the Version Information is transmitted using a new version_information transport parameter" (RFC 9368, 3). -/
def ParameterId.version_information : Nat := 0x11

/-- The transport parameters of an endpoint: each has the value of its parameter, or what counts when that is absent. "Transport parameters have
a default value of 0 if the transport parameter is absent, unless otherwise stated" (RFC 9000, 18.2). Each has the name of the text. [RFC 9000: 7.4/2; 19.21/5] -/
structure Parameters where
  /-- A server's only. -/
  original_destination_connection_id : Option Bytes := none
  /-- In milliseconds: "Idle timeout is disabled when both endpoints omit this transport parameter or specify a value of 0" (RFC 9000,
  18.2). -/
  max_idle_timeout : Nat := 0
  /-- A server's only: "This parameter is a sequence of 16 bytes" (RFC 9000, 18.2). -/
  stateless_reset_token : Option Bytes := none
  /-- "The default for this parameter is the maximum permitted UDP payload of 65527" (RFC 9000, 18.2). -/
  max_udp_payload_size : Nat := 65527
  /-- "This is equivalent to sending a MAX_DATA (Section 19.9) for the connection immediately after completing the handshake" (RFC 9000,
  18.2). -/
  initial_max_data : Nat := 0
  /-- "This limit applies to newly created bidirectional streams opened by the endpoint that sends the transport parameter" (RFC 9000,
  18.2). -/
  initial_max_stream_data_bidi_local : Nat := 0
  /-- "This limit applies to newly created bidirectional streams opened by the endpoint that receives the transport parameter" (RFC 9000,
  18.2). -/
  initial_max_stream_data_bidi_remote : Nat := 0
  /-- "This limit applies to newly created unidirectional streams opened by the endpoint that receives the transport parameter" (RFC 9000,
  18.2). -/
  initial_max_stream_data_uni : Nat := 0
  /-- "If this parameter is absent or zero, the peer cannot open bidirectional streams until a MAX_STREAMS frame is sent" (RFC 9000, 18.2). -/
  initial_max_streams_bidi : Nat := 0
  /-- "If this parameter is absent or zero, the peer cannot open unidirectional streams until a MAX_STREAMS frame is sent" (RFC 9000,
  18.2). -/
  initial_max_streams_uni : Nat := 0
  /-- "If this value is absent, a default value of 3 is assumed (indicating a multiplier of 8)" (RFC 9000, 18.2). -/
  ack_delay_exponent : Nat := 3
  /-- In milliseconds: "If this value is absent, a default of 25 milliseconds is assumed" (RFC 9000, 18.2). -/
  max_ack_delay : Nat := 25
  /-- "This parameter is a zero-length value" (RFC 9000, 18.2), which is there or not. -/
  disable_active_migration : Bool := false
  /-- A server's only: "The preferred_address transport parameter contains an address and port for both IPv4 and IPv6" (RFC 9000, 18.2), and "The
  Connection ID and Stateless Reset Token fields of a preferred address are identical in syntax and semantics to the corresponding fields of a
  NEW_CONNECTION_ID frame (Section 19.15)" (RFC 9000, 18.2). -/
  preferred_address : Option PreferredAddress := none
  /-- "This value includes the connection ID received during the handshake, that received in the preferred_address transport parameter, and those
  received in NEW_CONNECTION_ID frames" (RFC 9000, 18.2). "If this transport parameter is absent, a default of 2 is assumed" (RFC 9000, 18.2). -/
  active_connection_id_limit : Nat := 2
  initial_source_connection_id : Option Bytes := none
  /-- A server's only. -/
  retry_source_connection_id : Option Bytes := none
  /-- "The max_datagram_frame_size transport parameter is an integer value (represented as a variable-length integer) that represents the maximum
  size of a DATAGRAM frame (including the frame type, length, and payload) the endpoint is willing to receive, in bytes. The default for this
  parameter is 0, which indicates that the endpoint does not support DATAGRAM frames" (RFC 9221, 3). -/
  max_datagram_frame_size : Nat := 0
  /-- Whether packets may have another value in the QUIC Bit (RFC 9287, 3). -/
  grease_quic_bit : Bool := false
  version_information : Option VersionInformation := none
deriving DecidableEq, Repr

namespace Parameters

/-- What an endpoint says that takes DATAGRAM frames: "For most uses of DATAGRAM frames, it is RECOMMENDED to send a value of 65535 in the max_datagram_frame_size transport parameter to indicate that this endpoint will accept any DATAGRAM frame that fits inside a QUIC packet" (RFC 9221, 3). -/
def anyDatagramFrame : Nat := 65535

/-- The least size of a UDP payload that every endpoint takes: "Values below 1200 are invalid" (RFC 9000, 18.2). -/
def leastPayload : Nat := 1200

/-- "Values above 20 are invalid" for `ack_delay_exponent` (RFC 9000, 18.2). -/
def mostExponent : Nat := 20

/-- Whether the numbers are ones that may be said. "Each endpoint validates the values provided by its peer" (RFC 9000, 7.4):

* `max_udp_payload_size` and `ack_delay_exponent` have the bounds above;
* `max_ack_delay`: "Values of 2^14 or greater are invalid" (RFC 9000, 18.2);
* `active_connection_id_limit`: "The value of the active_connection_id_limit parameter MUST be at least 2. An endpoint that receives a value less than 2 MUST
  close the connection with an error of type TRANSPORT_PARAMETER_ERROR" (RFC 9000, 18.2);
* the counts of streams: "If a max_streams transport parameter or a MAX_STREAMS frame is received with a value greater than 2^60, this would allow a maximum
  stream ID that cannot be expressed as a variable-length integer; see Section 16. If either is received, the connection MUST be closed immediately with a
  connection error of type TRANSPORT_PARAMETER_ERROR if the offending value was received in a transport parameter or of type FRAME_ENCODING_ERROR if it was
  received in a frame" (RFC 9000, 4.6). -/
def areValid (own : Parameters) : Bool :=
  leastPayload ≤ own.max_udp_payload_size && own.ack_delay_exponent ≤ mostExponent && own.max_ack_delay < 2 ^ 14 &&
    2 ≤ own.active_connection_id_limit && own.initial_max_streams_bidi ≤ mostStreams && own.initial_max_streams_uni ≤ mostStreams

/-- Whether a client may say them: "A client MUST NOT include any server-only transport parameter: original_destination_connection_id,
preferred_address, retry_source_connection_id, or stateless_reset_token" (RFC 9000, 18.2), so that the token "MUST NOT be sent by a client but MAY
be sent by a server" (RFC 9000, 18.2). [RFC 9000: 10.3/12] -/
def areClients (own : Parameters) : Bool :=
  own.original_destination_connection_id.isNone && own.preferred_address.isNone && own.retry_source_connection_id.isNone &&
    own.stateless_reset_token.isNone

/-! ## Reading -/

/-- The number that a value is: "Many transport parameters listed here have integer values. Those transport parameters that are identified as integers use a
variable-length integer encoding; see Section 16" (RFC 9000, 18.2). Nothing stands behind it. -/
def number? (value : Bytes) : Option Nat :=
  (VarInt.codec.parse value).toOption.map (·.value)

/-- With the value of one parameter, or `none` where it is no value of this one. "An endpoint MUST ignore transport parameters that it does not
support" (RFC 9000, 7.4.2): "Transport parameters with an identifier of the form "31 * N + 27" for integer values of N are reserved to exercise the
requirement that unknown transport parameters be ignored. These transport parameters have no semantics and can carry arbitrary values" (RFC 9000, 18.1). [RFC 9287: 3/1; RFC 9368: 3/3] -/
def take (own : Parameters) (id : Nat) (value : Bytes) : Option Parameters := do
  let isId := value.size ≤ 20
  if id = ParameterId.original_destination_connection_id then guard isId; return { own with original_destination_connection_id := value }
  if id = ParameterId.max_idle_timeout then return { own with max_idle_timeout := ← number? value }
  if id = ParameterId.stateless_reset_token then guard (value.size = 16); return { own with stateless_reset_token := value }
  if id = ParameterId.max_udp_payload_size then return { own with max_udp_payload_size := ← number? value }
  if id = ParameterId.initial_max_data then return { own with initial_max_data := ← number? value }
  if id = ParameterId.initial_max_stream_data_bidi_local then
    return { own with initial_max_stream_data_bidi_local := ← number? value }
  if id = ParameterId.initial_max_stream_data_bidi_remote then
    return { own with initial_max_stream_data_bidi_remote := ← number? value }
  if id = ParameterId.initial_max_stream_data_uni then return { own with initial_max_stream_data_uni := ← number? value }
  if id = ParameterId.initial_max_streams_bidi then return { own with initial_max_streams_bidi := ← number? value }
  if id = ParameterId.initial_max_streams_uni then return { own with initial_max_streams_uni := ← number? value }
  if id = ParameterId.ack_delay_exponent then return { own with ack_delay_exponent := ← number? value }
  if id = ParameterId.max_ack_delay then return { own with max_ack_delay := ← number? value }
  if id = ParameterId.disable_active_migration then guard (value.size = 0); return { own with disable_active_migration := true }
  if id = ParameterId.preferred_address then
    return { own with preferred_address := ← (PreferredAddress.codec.parse value).toOption }
  if id = ParameterId.active_connection_id_limit then return { own with active_connection_id_limit := ← number? value }
  if id = ParameterId.initial_source_connection_id then guard isId; return { own with initial_source_connection_id := value }
  if id = ParameterId.retry_source_connection_id then guard isId; return { own with retry_source_connection_id := value }
  if id = ParameterId.max_datagram_frame_size then return { own with max_datagram_frame_size := ← number? value }
  -- "The transport parameter is sent with an empty value; an endpoint that understands this transport parameter MUST treat receipt of a non-empty
  -- value of the transport parameter as a connection error of type TRANSPORT_PARAMETER_ERROR" (RFC 9287, 3).
  if id = ParameterId.grease_quic_bit then guard (value.size = 0); return { own with grease_quic_bit := true }
  if id = ParameterId.version_information then
    return { own with version_information := ← (VersionInformation.codec.parse value).toOption }
  return own

/-- The parameters that the peer sent, or the code of an error: "An endpoint MUST treat receipt of a transport parameter with an invalid value as
a connection error of type TRANSPORT_PARAMETER_ERROR", and "An endpoint SHOULD treat receipt of duplicate transport parameters as a connection
error of type TRANSPORT_PARAMETER_ERROR" (RFC 9000, 7.4). "The extension_data field of the quic_transport_parameters extension defined in [QUIC-TLS] contains the
QUIC transport parameters" (RFC 9000, 18), one behind the other, each with its length: "The Transport Parameter Length field contains the length of the Transport
Parameter Value field in bytes" (RFC 9000, 18). "A server that chooses a zero-length connection ID MUST NOT provide a preferred address.
Similarly, a server MUST NOT include a zero-length connection ID in this transport parameter. A client MUST treat a violation of these
requirements as a connection error of type TRANSPORT_PARAMETER_ERROR" (see RFC 9000, 18.2). [RFC 9000: 7.4/2; RFC 9001: 8.2/5] -/
def read (isServers : Bool) (bytes : Bytes) : Except Nat Parameters :=
  let found := do
    let all := (← (TransportParameters.codec.parse bytes).toOption).transport_parameter
    let ids := all.map (·.transport_parameter_id.value)
    guard (ids.eraseDups.length = ids.length)
    let own ← all.foldlM (fun own one => take own one.transport_parameter_id.value one.transport_parameter_value) {}
    guard (own.areValid && (isServers || own.areClients))
    guard (!(own.preferred_address.isSome && own.initial_source_connection_id.any (·.size = 0)))
    return own
  match found with
  | some own => .ok own
  | none => .error ErrorCode.TRANSPORT_PARAMETER_ERROR

/-! ## Writing -/

/-- The parameters that say something else than their absence, in the order of their identifiers, so that none is there twice: "An endpoint MUST NOT
send a parameter more than once in a given transport parameters extension" (RFC 9000, 7.4). -/
def list (own : Parameters) : Option (List TransportParameter) := do
  let number (id value default : Nat) : Option (List TransportParameter) := do
    if value = default then return []
    return [{ transport_parameter_id := .of id, transport_parameter_value := ← (VarInt.codec.write (.of value)).toOption }]
  let bytes (id : Nat) (value : Option Bytes) : List TransportParameter :=
    value.toList.map fun value => { transport_parameter_id := .of id, transport_parameter_value := value }
  let flag (id : Nat) (value : Bool) : List TransportParameter := bytes id (if value then some .empty else none)
  let plain : Parameters := {}
  let address ← own.preferred_address.mapM fun address => (PreferredAddress.codec.write address).toOption
  let versions ← own.version_information.mapM fun versions => (VersionInformation.codec.write versions).toOption
  return bytes ParameterId.original_destination_connection_id own.original_destination_connection_id ++
    (← number ParameterId.max_idle_timeout own.max_idle_timeout plain.max_idle_timeout) ++
    bytes ParameterId.stateless_reset_token own.stateless_reset_token ++
    (← number ParameterId.max_udp_payload_size own.max_udp_payload_size plain.max_udp_payload_size) ++
    (← number ParameterId.initial_max_data own.initial_max_data 0) ++
    (← number ParameterId.initial_max_stream_data_bidi_local own.initial_max_stream_data_bidi_local 0) ++
    (← number ParameterId.initial_max_stream_data_bidi_remote own.initial_max_stream_data_bidi_remote 0) ++
    (← number ParameterId.initial_max_stream_data_uni own.initial_max_stream_data_uni 0) ++
    (← number ParameterId.initial_max_streams_bidi own.initial_max_streams_bidi 0) ++
    (← number ParameterId.initial_max_streams_uni own.initial_max_streams_uni 0) ++
    (← number ParameterId.ack_delay_exponent own.ack_delay_exponent plain.ack_delay_exponent) ++
    (← number ParameterId.max_ack_delay own.max_ack_delay plain.max_ack_delay) ++
    flag ParameterId.disable_active_migration own.disable_active_migration ++ bytes ParameterId.preferred_address address ++
    (← number ParameterId.active_connection_id_limit own.active_connection_id_limit plain.active_connection_id_limit) ++
    bytes ParameterId.initial_source_connection_id own.initial_source_connection_id ++
    bytes ParameterId.retry_source_connection_id own.retry_source_connection_id ++ bytes ParameterId.version_information versions ++
    (← number ParameterId.max_datagram_frame_size own.max_datagram_frame_size 0) ++ flag ParameterId.grease_quic_bit own.grease_quic_bit

/-- Their bytes: "QUIC encodes transport parameters into a sequence of bytes, which is then included in the cryptographic handshake" (RFC 9000,
18). `more` are others, of extensions or that say nothing (RFC 9000, 18.1), and `arrange` puts all in another order. `none` when they are not
valid. [RFC 9001: 8.2/5] -/
def write (own : Parameters) (more : List TransportParameter := []) (arrange : List TransportParameter → List TransportParameter := id) :
    Option Bytes := do
  guard own.areValid
  let all := arrange ((← own.list) ++ more)
  let ids := all.map (·.transport_parameter_id.value)
  guard (ids.eraseDups.length = ids.length)
  (TransportParameters.codec.write { transport_parameter := all }).toOption

/-! ## What they say of streams -/

/-- How many bytes may be sent on a new stream to the endpoint that said them, `isTheirs` when that endpoint has opened the stream: "If present, transport
parameters that set initial per-stream flow control limits (initial_max_stream_data_bidi_local, initial_max_stream_data_bidi_remote, and
initial_max_stream_data_uni) are equivalent to sending a MAX_STREAM_DATA frame (Section 19.10) on every stream of the corresponding type immediately after
opening. If the transport parameter is absent, streams of that type start with a flow control limit of 0" (RFC 9000, 18.2). So each is for streams of one type:

* `initial_max_stream_data_bidi_local`: "In client transport parameters, this applies to streams with an identifier with the least significant two bits set to
  0x00; in server transport parameters, this applies to streams with the least significant two bits set to 0x01" (RFC 9000, 18.2);
* `initial_max_stream_data_bidi_remote`: "In client transport parameters, this applies to streams with an identifier with the least significant two bits set to
  0x01; in server transport parameters, this applies to streams with the least significant two bits set to 0x00" (RFC 9000, 18.2);
* `initial_max_stream_data_uni`: "In client transport parameters, this applies to streams with an identifier with the least significant two bits set to 0x03; in
  server transport parameters, this applies to streams with the least significant two bits set to 0x02" (RFC 9000, 18.2). -/
def streamLimit (own : Parameters) (isTheirs isOneWay : Bool) : Nat :=
  if isOneWay then own.initial_max_stream_data_uni
  else if isTheirs then own.initial_max_stream_data_bidi_local else own.initial_max_stream_data_bidi_remote

/-- How many streams of a type the other endpoint may open: "Setting this parameter is equivalent to sending a MAX_STREAMS (Section 19.11) of the
corresponding type with the same value" (RFC 9000, 18.2). -/
def streamCount (own : Parameters) (isOneWay : Bool) : Nat :=
  if isOneWay then own.initial_max_streams_uni else own.initial_max_streams_bidi

/-! ## What is kept for 0-RTT -/

/-- What a client remembers of a server's for the next connection: "Using 0-RTT depends on both client and server using protocol parameters that were negotiated from
a previous connection" (RFC 9000, 7.4.1). "To enable 0-RTT, endpoints store the values of the server transport parameters
with any session tickets it receives on the connection." "A client that attempts to send 0-RTT data MUST remember all other transport parameters
used by the server that it is able to process", but "A client MUST NOT use remembered values for the following parameters: ack_delay_exponent,
max_ack_delay, initial_source_connection_id, original_destination_connection_id, preferred_address, retry_source_connection_id, and
stateless_reset_token. The client MUST use the server's new values in the handshake instead; if the server does not provide new values, the default
values are used" (RFC 9000, 7.4.1). "A client need not store a transport parameter it cannot process" (RFC 9000, 7.4.1), and none of these is kept here. [RFC 9000: 9.6.2/10; RFC 9221: 3/12] -/
def remembered (own : Parameters) : Parameters :=
  let plain : Parameters := {}
  { own with ack_delay_exponent := plain.ack_delay_exponent, max_ack_delay := plain.max_ack_delay, initial_source_connection_id := none,
             original_destination_connection_id := none, preferred_address := none, retry_source_connection_id := none,
             stateless_reset_token := none }

/-! ## The connection IDs of a handshake -/

/-- The connection IDs of a handshake as a client has seen them. -/
structure Ids where
  /-- The Destination Connection ID of its first Initial packet. -/
  original : Bytes
  /-- The Source Connection ID of the first Initial packet of the server. -/
  server : Bytes
  /-- That of a Retry packet, when one came. -/
  retry : Option Bytes := none

/-- Whether a server has said the connection IDs that it and the client used: "The choice each endpoint makes about connection IDs during the handshake is
authenticated by including all values in transport parameters; see Section 7.4" (RFC 9000, 7.3). "The values provided by a peer for these transport parameters MUST
match the values that an endpoint used in the Destination and Source Connection ID fields of Initial packets that it sent (and received, for servers). Endpoints MUST validate that received transport parameters match
received connection ID values": "An endpoint MUST treat the absence of the initial_source_connection_id transport parameter from either endpoint or
the absence of the original_destination_connection_id transport parameter from the server as a connection error of type TRANSPORT_PARAMETER_ERROR",
and so are

* "absence of the retry_source_connection_id transport parameter from the server after receiving a Retry packet,"
* "presence of the retry_source_connection_id transport parameter when no Retry packet was received, or"
* "a mismatch between values received from a peer in these transport parameters and the value sent in the corresponding Destination or Source
  Connection ID fields of Initial packets."

"If a zero-length connection ID is selected, the corresponding transport parameter is included with a zero-length value" (RFC 9000, 7.3). [RFC 9000: 7.3/25 to 27; 17.2.5.3/15] -/
def idFailure? (own : Parameters) (ids : Ids) : Option Nat :=
  if own.initial_source_connection_id = some ids.server && own.original_destination_connection_id = some ids.original &&
      own.retry_source_connection_id = ids.retry then
    none
  else some ErrorCode.TRANSPORT_PARAMETER_ERROR

end Parameters

end Net.Quic
