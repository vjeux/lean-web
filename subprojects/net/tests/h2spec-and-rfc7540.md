# Tests of h2spec that follow RFC 7540

h2spec has 204 tests, and three of them end otherwise here than it wants. It was written for RFC 7540, which RFC 9113 replaced in 2022, and for these three the two texts differ. This library follows RFC 9113.

| Test | What h2spec waits for, by RFC 7540 | What RFC 9113 says, and what happens here |
|---|---|---|
| `server/http2/5.3.1/1` and `2`: a `HEADERS` and a `PRIORITY` frame by which a stream depends on itself | an error of the stream: “A stream cannot depend on itself. An endpoint MUST treat this as a stream error (Section 5.4.2) of type PROTOCOL_ERROR.” (RFC 7540 §5.3.1) | “This update to HTTP/2 deprecates the priority signaling defined in RFC 7540” (§5.3.2), and of a stream that depends on itself it says nothing. The server reads the five bytes and does nothing with them, so it answers the first request and passes over the second frame |
| `client/5.1/8`: a `DATA` frame behind a response that is whole | the end of the connection, with STREAM_CLOSED: “an endpoint that receives any frames after receiving a frame with the END_STREAM flag set MUST treat that as a connection error” (RFC 7540 §5.1) | “If a DATA frame is received whose stream is not in the "open" or "half-closed (local)" state, the recipient MUST respond with a stream error (Section 5.4.2) of type STREAM_CLOSED.” (§6.1) So the client resets this stream, and the connection goes on. h2spec itself waits for that in its test `client/6.1/2`, which sends the same frames |

The server of Node 26.15.1 was asked the same 147 tests on Jan 2 2027, by hand: it passes 136, fails 10, and has one skipped, since it says no limit for streams that are open at once.
