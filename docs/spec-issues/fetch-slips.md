# Thirteen places in Fetch that ask for something that isn't there

**Section**: Fetch (Review Draft of December 2026) §3.1, §3.5, §4, §4.2, §4.3, §4.6, §4.7, §4.8, §4.11, §4.12, §5.2, §5.3, §5.4 and §5.6.

**What the text says.** Thirteen places have a name, a kind of value or a null that the steps around them don't have. Each is read as those have it.

| Section, and where in it | What is there | What is read | What shows it |
|---|---|---|---|
| §4.2, override fetch, step 4 | “If _type_ is *"scheme fetch"*”, and *"HTTP fetch"* | *"scheme-fetch"* and *"http-fetch"* | the algorithm's own header, and the four calls in §4.1, step 11 |
| §4.8, CORS-preflight fetch, steps 8.4 to 8.15 | _methods_ and _headerNames_ are asked what they contain, and gone through | an empty list where the header isn't there | “extract header list values” returns null then (§2.2.2) |
| §4.11, TAO check, steps 4 and 5 | _values_ is asked what it contains | the same | “get, decode, and split” returns null then; the algorithm next to it says so in its step 3 |
| §3.1, determine the same-site mode, steps 1 and 3 | the request's method is *"GET"* or *"POST"* | ``` `GET` ``` in step 3; step 1 is left out | a method is a byte sequence (§2.2.1), and a `PUT` has cookies too |
| §3.5, legacy extract an encoding, steps 2 and 3 | _mimeType_[*"charset"*] | the parameter of that name | the algorithm above it says “_mimeType_'s parameters[*"charset"*]”, and a MIME type is a struct (MIME Sniffing §4.1) |
| §4.3, scheme fetch, *"blob"*, steps 13.4 and 14.15 | the value of ``` `Content-Type` ``` is the Blob's `type`, a string | its bytes, isomorphic encoded | the length in the same step is “serialized and isomorphic encoded” |
| §4.7, HTTP-network fetch, step 18.1.1.1 | the decoded size grows by _bytes_'s length, and the next step asks whether _bytes_ is failure | it grows when there are bytes | “handle content codings” returns failure for what can't be decoded |
| §4.6, HTTP-network-or-cache fetch, step 8.10.4.2 | “Increment _inflightKeepaliveBytes_ by _inflightRequest_'s body's length” | nothing for a request without a body | step 8.6 asks first whether there is one |
| §4.12, total request length, steps 2 and 4, and §5.6, `fetchLater()`, step 6 | the referrer is serialized, the body has a length, and _activateAfter_ is compared with 0 | the referrer as the `referrer` getter has it, nothing for a body that isn't there, and no comparison for null | a referrer can be *"client"* or *"no-referrer"* (§2.2.5), and step 4 of `fetchLater()` makes _activateAfter_ null |
| §5.6, `fetchLater()`, step 11, and §4, step 11.3 | what wants a document (§4.12) and what wants a `Window` (HTML §4.6.7.7) are given _request_'s client | the client's global object, and its document | a client is an environment settings object |
| §5.2, extract a body with type, step 10 | the source of a `URLSearchParams` is what its serializer gives, an ASCII string, and step 11 asks whether it is a byte sequence | its bytes, isomorphic encoded | without them the body has no action, and its stream never ends |
| §5.3, `textStream()`, step 6 | _stream_ is “piped through” _decoder_, a `TextDecoderStream` | its transform | “piped through” takes a `TransformStream` (Streams §9.5), and a `TextDecoderStream` has one (Streams §9.3.2, “an associated transform”) |
| §5.4, the constructor of `Request`, step 41.2 | “Set _finalBody_ to the result of creating a proxy for _inputBody_”, which is a body | a body with a proxy for its stream, and its source and length | “create a proxy” takes a `ReadableStream` (Streams §9.5), and the next step makes _finalBody_ the request's body |

**The problem.** Read as written, the first returns null for every fetch, and the next two stop for most responses, which have none of these headers. The others stop where their case comes up.

**A program.**

```js
const response = await fetch("/");
console.log(response.status);
```

**What browsers do.** Run on Dec 31 2026 and Jan 1 2027 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit:

- `fetch()` of an address that answers gives its status in all three, with a preflight whose answer has no ``` `Access-Control-Allow-Methods` ``` as well.
- A `PUT` from a page with cookies gives 200 in all three.
- `new Response(new URLSearchParams({ a: "b c" })).text()` gives `a=b+c` in all three (Jan 2 2027).
- `new Request(new Request("/", { method: "POST", body: "abc" }))` has the body of the first one in all three, whose `bodyUsed` is true then (Jan 2 2027).
- `new Response("aé").textStream()` gives `aé` in Chromium, which alone has it (Jan 2 2027).
- `fetch()` of a Blob with the type `text/X` has ``` `Content-Type` ``` `text/x`, and one of a Blob without a type an empty value, in all three.
- `fetch("/", { keepalive: true })` beside a `POST` of 65,536 bytes with `keepalive`: both are answered in Chromium and WebKit. Firefox refuses the second.
- `fetchLater()` is there in Chromium only. Of its 65,536 bytes a request takes the length of its address without the fragment, that of its body, that of its headers' names and values, and for the referrer 12 when nobody has said one or `about:client`, and none for an empty one. 12 is the length of `about:client`, as the `referrer` getter has it. Another referrer, `/12345` of the same origin, takes the length of its address.

**What the transcription does.** Each place has its correction in `spec-data/fetch/2026-12/corrections.txt` under the name of this page. [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
