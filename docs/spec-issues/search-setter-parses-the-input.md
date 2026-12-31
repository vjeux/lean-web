# The URL standard's `search` setter keeps tabs and newlines in `searchParams`

**Section**: URL Standard (Review Draft of August 2026), §6.1, the `search` setter, step 6.

**What the text says.** Step 5: “Basic URL parse _input_ with _url_ as url and query state as state override.” Step 6: “Set this's query object's list to the result of parsing _input_.”

**The problem.** The basic URL parser takes ASCII tabs and newlines out of its input before it does anything else (§4.4, step 3), so the URL's query is without them. The list comes from _input_, which still has them, and says something else than the URL that it belongs to.

**A program.** With `searchParams` asked for before the query is set:

```js
const url = new URL("https://example.com/");
url.searchParams;
url.search = "\ta=b\n";
console.log(url.search, JSON.stringify([...url.searchParams]));
```

**What browsers do.** All three have `?a=b` for the query. For the list, Firefox 162.0.2 and Playwright's build 2413 of WebKit have `[["a","b"]]`, and Chromium 159.0.8154.112 has `[["\ta","b\n"]]`. Without the second line all three have `[["a","b"]]`: Chromium makes the list when it is asked for first, and then from the URL. They were run on Dec 31 2026. WPT asserts what the first two do (`url/url-setters-stripping.any.js`, “Setting search with leading U+0009 updates searchParams”, and 35 more).

**What the transcription does.** Step 6 parses the URL's query (`spec-data/url/2026-08/corrections.txt`, `search-setter-parses-the-input`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Fixed in the living standard, whose step 6 says on Dec 31 2026: “Set this's query object's list to the result of parsing _url_'s query.”
