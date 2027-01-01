# The URL parser gets the bytes of `Location`

**Section**: Fetch (Review Draft of December 2026) §2.2.6 Responses, “The location URL of _response_”, step 3, beside URL §4.4.

**What the text says.** “If _location_ is a header value, then set _location_ to the result of parsing _location_ with _response_'s URL.” The URL parser takes “a scalar value string _input_” (URL §4.4).

**The problem.** A header value is a byte sequence (§2.2.2), and nothing says which string is meant. For bytes up to 0x7F every reading gives the same string. For others there are three, and they give three addresses: the bytes as UTF-8, one code point for each byte (isomorphic decoding, as Fetch does with other header values), or each byte percent-encoded as it is.

**A program.** With a server that answers `/r` with 302 and the bytes `2F C3 A9` in `Location`:

```js
console.log((await fetch("/r")).url);
```

**What web-platform-tests asserts.** `fetch/api/redirect/redirect-location-escape.tentative.any.js` has five cases: bytes that are UTF-8, the same percent-encoded, both in one address, such bytes behind a percent sign, and FF, which is no UTF-8. In each the bytes above 0x7F come out percent-encoded as they are, and what was percent-encoded before stays as it was: `%FF` for the last. The file calls itself tentative, since the text doesn't say so.

**What browsers do.** Run on Dec 31 2026 and, for the last four rows, on Jan 1 2027:

| The bytes in `Location` | Chromium 159.0.8154.112 | Firefox 162.0.2 | Playwright's build 2413 of WebKit |
|---|---|---|---|
| `/say/` and C3 A9, which is “é” in UTF-8 | asks for `/say/%C3%A9` | the same | `/say/%C3%83%C2%A9` |
| `/say/` and E9, which is no UTF-8 | asks for `/say/%E9` | the same | `/say/%C3%AF%C2%BF%C2%BD` |
| `/say/?a=` and C3 A9 | asks for `/say/?a=%C3%A9` | the same | `/say/?a=%C3%83%C2%A9` |
| `/say?a=` and E2 98 83 | `/say?a=%E2%98%83` | the same | `/say?a=%C3%A2%C2%98%C2%83` |
| the same and `%e2%98%83` behind it | `/say?a=%E2%98%83%e2%98%83` | the same | `/say?a=%C3%A2%C2%98%C2%83%E2%98%83` |
| `/say?a=%` and E2 98 83 | `/say?a=%%E2%98%83` | the same | `/say?a=%%C3%A2%C2%98%C2%83` |
| `/say?a=` and FF | `/say?a=%FF` | the same | `/say?a=%C3%AF%C2%BF%C2%BD` |

Chromium and Firefox keep the bytes. That is UTF-8 in most rows, and no decoding gives `%E9` or `%FF`. WebKit has one code point for each byte where the bytes are UTF-8, and it writes what was percent-encoded before with capital letters. That is this build of it, for Linux.

**What the transcription does.** What web-platform-tests asserts, and Chromium and Firefox do: a byte above 0x7F is percent-encoded as it is (`TheAddressInBytes` in `spec-data/fetch/2026-12/network.notation`; `corrections.txt`, `address-of-a-redirect-in-bytes`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** [whatwg/fetch#883](https://github.com/whatwg/fetch/issues/883), from March 2019, is about this step: what it asks for is what the tests above assert.
