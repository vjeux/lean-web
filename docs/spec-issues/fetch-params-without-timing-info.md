# Two fetches begin without the timing info that the network writes into

**Section**: Fetch (Review Draft of December 2026) §4.8 CORS-preflight fetch, step 7, and §4.6 HTTP-network-or-cache fetch, the step that revalidates a stale response in parallel, beside §2 Infrastructure, “A fetch params”, and §4.7 HTTP-network fetch, step 4.

**What the text says.** The preflight is sent by “running HTTP-network-or-cache fetch given a new fetch params whose request is _preflight_ and controller is _fetchParams_'s controller”, and a stale response is revalidated by “run main fetch given a new fetch params whose request is _revalidateRequest_”. Of the items of a fetch params all have a default but the request and the timing info: “timing info: A fetch timing info.”

**The problem.** HTTP-network fetch begins with “Let _timingInfo_ be _fetchParams_'s timing info” and sets its final connection timing info, its final network-request start time and its final network-response start time; main fetch hands it over at its end. Neither of the two fetch params has one, so that no preflight could be sent.

**A program.**

```js
await fetch("https://other.example/", { method: "PUT" });
```

**What browsers do.** Run on Dec 31 2026 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit: `fetch(other, { headers: { "x-a": "1" } })`, with `other` at another origin that allows this header, sends an `OPTIONS` request and then the `GET`, and a second one only the `GET`. Where the header isn't allowed, only the `OPTIONS` request is sent, and the promise is rejected with a `TypeError`. A `PUT`, as in the program above, and a stale response that is revalidated have not been run. What the network writes into a timing info of a preflight no step gives to a page: only what the caller of fetch passes is handed over at the end.

**What the transcription does.** Both get a new fetch timing info (`spec-data/fetch/2026-12/corrections.txt`, `fetch-params-without-timing-info`), which nobody reads afterwards. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
