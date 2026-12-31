# The URL parser gets the bytes of `Location`

**Section**: Fetch (Review Draft of December 2026) §2.2.6 Responses, “The location URL of _response_”, step 3, beside URL §4.4.

**What the text says.** “If _location_ is a header value, then set _location_ to the result of parsing _location_ with _response_'s URL.” The URL parser takes “a scalar value string _input_” (URL §4.4).

**The problem.** A header value is a byte sequence (§2.2.2), and nothing says which string is meant. For bytes up to 0x7F every reading gives the same string. For others there are three, and they give three addresses: the bytes as UTF-8, one code point for each byte (isomorphic decoding, as Fetch does with other header values), or each byte percent-encoded as it is.

**A program.** With a server that answers `/r` with 302 and the bytes `2F C3 A9` in `Location`:

```js
console.log((await fetch("/r")).url);
```

**What browsers do.** Run on Dec 31 2026:

| The bytes in `Location` | Chromium 159.0.8154.112 | Firefox 162.0.2 | Playwright's build 2413 of WebKit |
|---|---|---|---|
| `/say/` and C3 A9, which is “é” in UTF-8 | asks for `/say/%C3%A9` | the same | `/say/%C3%83%C2%A9` |
| `/say/` and E9, which is no UTF-8 | asks for `/say/%E9` | the same | `/say/%C3%AF%C2%BF%C2%BD` |
| `/say/?a=` and C3 A9 | asks for `/say/?a=%C3%A9` | the same | `/say/?a=%C3%83%C2%A9` |

Chromium and Firefox keep the bytes. That is UTF-8 for the first and the third row, and no decoding gives the second. WebKit has one code point for each byte in the first and the third row.

**What the transcription does.** What Chromium and Firefox do: a byte above 0x7F is percent-encoded as it is (`TheAddressInBytes` in `spec-data/fetch/2026-12/network.notation`; `corrections.txt`, `address-of-a-redirect-in-bytes`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
