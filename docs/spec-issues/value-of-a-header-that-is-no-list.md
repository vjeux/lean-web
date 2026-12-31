# The value of `Location` is a list where the next step wants a header value

**Section**: Fetch (Review Draft of December 2026) §2.2.6 Responses, “The location URL of _response_”, steps 2 and 3, and §4.8 CORS-preflight fetch, steps 8.8 and 8.10, with §2.2.2 Headers, “To extract header list values”.

**What the text says.** “To extract header list values” ends with “Return _values_”, a list. The location URL is made of it: “Let _location_ be the result of extracting header list values given ``Location`` and _response_'s header list. If _location_ is a header value, then set _location_ to the result of parsing _location_ with _response_'s URL.” And the CORS-preflight fetch has “Let _max-age_ be the result of extracting header list values given ``Access-Control-Max-Age`` and _response_'s header list” and then “If _max-age_ is greater than an imposed limit on max-age”.

**The problem.** A header value is a byte sequence (§2.2.2), and a list is none, so the first of the two never parses a location, and gives back a list where it says that it returns “null, failure, or a URL”: no redirect would ever be followed. The second compares a list with a number.

**A program.**

```js
const response = await fetch("/redirect.py?location=/common/blank.html");
console.log(response.redirected, response.url);
```

**What browsers do.** All of them follow redirects, to the address in `Location`.

**What the transcription does.** Of the list with one value that such a header gives, both steps take the value (`spec-data/fetch/2026-12/corrections.txt`, `value-of-a-header-that-is-no-list`). For these two headers there is never more than one: the ABNF of each allows a single header, and “extract header list values” returns failure for several. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
