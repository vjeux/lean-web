# A keepalive request counts its own body twice

**Section**: Fetch (Review Draft of December 2026) §4.6 HTTP-network-or-cache fetch, step 8.10, beside §4, step 16, and §2.4 Fetch groups.

**What the text says.** For a request with keepalive and a body: “Let _inflightRecords_ be the set of fetch records in _group_ whose request's keepalive is true and done flag is unset. For each _fetchRecord_ of _inflightRecords_: … Increment _inflightKeepaliveBytes_ by _inflightRequest_'s body's length. If the sum of _contentLength_ and _inflightKeepaliveBytes_ is greater than 64 kibibytes, then return a network error.”

**The problem.** The record of this very request is one of them: “If _request_ is a subresource request: Let _record_ be a new fetch record whose request is _request_ … Append _record_ to _request_'s client's fetch group's fetch records” (§4, step 16), before main fetch runs. Its body is in _contentLength_ and in _inflightKeepaliveBytes_, so a body may have half of what is meant.

**A program.**

```js
const response = await fetch("/", { method: "POST", keepalive: true, body: "*".repeat(65536) });
console.log(response.status);
```

**What browsers do.** Run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit: 65,536 bytes are sent, and with 65,537 the promise is rejected with a `TypeError`, in all three. Two requests at once with 32,768 bytes each go through in Chromium and WebKit, and are both refused in Firefox. WPT wants the full 64 kibibytes to go through (`fetch/api/request/request-keepalive-quota.html`, “A Keep-Alive fetch() with a body at the Quota Limit should succeed.”).

**What the transcription does.** The set has the other requests only: their record's request is not the one that is fetched (`spec-data/fetch/2026-12/corrections.txt`, `keepalive-request-that-counts-itself`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
