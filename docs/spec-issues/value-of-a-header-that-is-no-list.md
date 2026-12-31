# The value of `Location` is a list where the next step wants a header value

**Section**: Fetch (Review Draft of December 2026) §2.2.6 Responses, “The location URL of _response_”, steps 2 and 3, and §4.8 CORS-preflight fetch, steps 8.8 and 8.10, with §2.2.2 Headers, “To extract header list values”.

**What the text says.** “To extract header list values” ends with “Return _values_”, a list. The location URL is made of it: “Let _location_ be the result of extracting header list values given ``Location`` and _response_'s header list. If _location_ is a header value, then set _location_ to the result of parsing _location_ with _response_'s URL.” And the CORS-preflight fetch has “Let _max-age_ be the result of extracting header list values given ``Access-Control-Max-Age`` and _response_'s header list” and then “If _max-age_ is greater than an imposed limit on max-age”.

**The problem.** A header value is a byte sequence (§2.2.2), and a list is none, so the first of the two never parses a location, and gives back a list where it says that it returns “null, failure, or a URL”: no redirect would ever be followed. The second compares a list with a number.

**A program.**

```js
const response = await fetch("/redirect.py?location=/common/blank.html");
console.log(response.redirected, response.url);
```

**What browsers do.** Run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, `fetch()` of an address of the page's own origin that answers 302:

| The answer has | Chromium | Firefox | WebKit |
|---|---|---|---|
| one `Location` | follows it, `redirected` is true | the same | the same |
| two `Location`s, the same address | follows it | follows it | follows it |
| two `Location`s, `/a` and `/b` | a `TypeError` | a `TypeError` | asks for `/a, /b` |
| no `Location` | gives the answer itself, 302 | the same | the same |
| `Location: http://:` | a `TypeError` | a `TypeError` | a `TypeError` |

For two headers the text has a failure (“If the ABNF for _name_ allows a single header and _list_ contains more than one, then return failure”), and so a network error, whether they are the same or not. All three depart from that where they are the same, and WebKit where they aren't. Rows of `docs/disagreements.md` come with their cases, as soon as a fetch gets through here.

With an `Access-Control-Max-Age` of 600, and without one, a second fetch sends no preflight in any of the three; with 0 each sends it again; with `x` only Firefox does.

**What the transcription does.** Of the list with one value that such a header gives, both steps take the value (`spec-data/fetch/2026-12/corrections.txt`, `value-of-a-header-that-is-no-list`). For these two headers there is never more than one: the ABNF of each allows a single header, and “extract header list values” returns failure for several. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
