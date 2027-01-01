# Two examples of JOSE that differ from themselves

**Clauses**: RFC 7515, appendix E; RFC 8037, appendix A.5 beside A.4.

**What the texts say.** RFC 7515 has a signature that nobody may take, for its header names a critical parameter that nobody knows. The header is printed, and below it the whole in base64url:

> "crit":["http://example.invalid/UNDEFINED"],

RFC 8037 signs a text in A.4 and checks the signature in A.5. The text is

> Example of Ed25519 signing

in A.4, and A.5 says that the message, "the base64url decoding of the part between the dots", is

> Example of Ed25519 Signing

**The problem.** What stands in base64url is something else in both places. RFC 7515's header has the name `http://example.com/UNDEFINED`, with `example.com` where the text above it has `example.invalid`. RFC 8037's payload is the text of A.4, with a small letter.

**What the library does.** It reads what stands in base64url, and both examples end as their texts say: the first is refused, also by who takes signatures that nothing secures, and the second verifies. The suite `crypto/printed` has both (`rfc7515/E`, `rfc8037/A.5`).

**Known elsewhere.** The RFC Editor's list of Feb 12 2026 has nothing about either. Not searched further. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
