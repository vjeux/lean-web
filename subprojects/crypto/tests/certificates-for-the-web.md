# Cases of x509-limbo that follow another text

`crypto/x509` asks C2SP's x509-limbo for 9,810 paths, and 21 of them end otherwise than it says. Each rests on a rule that none of this project's texts has, or that one of them contradicts. The sections of the CA/Browser Forum's Baseline Requirements (BR) stand here as x509-limbo's own descriptions name them: that document is none of the project's texts, and nobody here has compared it.

**How the cases are asked.** Each group says what it is about. The cases of `rfc5280`, `rfc9881` and `webpki` are asked with `strict`, by which a certificate has to keep to all that RFC 5280 §4 demands of whoever makes it. Those of `webpki` and `bettertls` are asked with the algorithms and keys that Firefox takes (annex A of spec 063), and those of `webpki` also with the registries of the Public Suffix List, below which no wildcard counts. The others are asked for a path that is valid by RFC 5280 §6, and for nothing more.

| Case | What it expects, and by what | What this library's texts say |
|---|---|---|
| `rfc5280/crl/issuer-no-keyusage-extension` | a path: the certificate of the list's issuer has no key usage, and RFC 5280 §6.3.3 f asks for the bit only “[i]f a key usage extension is present” | none: RFC 10007 §4, of June 2026, changes that step to “verify that the key usage extension is present”; and 4.2.1.3 demands it of the CA |
| `webpki/aki/root-with-aki-all-fields`, `root-with-aki-missing-keyidentifier` | none: the key identifier of a root has the key and nothing else (BR 7.1.2.1.3) | RFC 5280 §4.2.1.1 allows an issuer and a serial number together, and lets a self-signed certificate do without the key |
| `webpki/cn/` with `case-mismatch`, `ipv4-hex-mismatch`, `ipv4-leading-zeros-mismatch`, `ipv6-non-rfc5952-mismatch`, `ipv6-uncompressed-mismatch`, `ipv6-uppercase-mismatch`, `not-in-san`, `punycode-not-in-san`, `utf8-vs-punycode-mismatch` | none: a common name is a copy of a name in the subject alternative name (BR 7.1.4.3) | RFC 9525 looks at no common name at all, and RFC 5280 asks for no such copy |
| `webpki/crl/crl-duplicate-revoked-serial` | none: the list has a serial number twice (the Forum's issue 589) | RFC 5280 §5.1.2.6 doesn't say that an entry stands there once |
| `webpki/ee-basicconstraints-ca` | none: a server's certificate says that it is a CA's (BR 7.1.2.7.8) | RFC 5280 §6.1.5 asks nothing of the kind of the last certificate |
| `webpki/eku/ee-anyeku`, `ee-critical-eku`, `root-has-eku` | none: a server's certificate doesn't name `anyExtendedKeyUsage`, its extension isn't critical, and a root has none (BR 7.1.2.7.10, 7.1.2.7.6, 7.1.2.1.2) | RFC 5280 §4.2.1.12 allows the first beside the purpose that is asked for, and says of the second “either critical or non-critical” |
| `webpki/forbidden-rsa-key-not-divisible-by-8-in-leaf`, `forbidden-rsa-not-divisible-by-8-in-root` | none: an RSA key has whole octets (BR 6.1.5) | no text asks for that, and neither of the two browsers does by what their sources say (annex A) |
| `webpki/nc/permitted-dns-match-noncritical` | a path: name constraints may be not critical, as an exception from RFC 5280 | none with `strict`: “Conforming CAs MUST mark this extension as critical” (RFC 5280 §4.2.1.10) |
| `webpki/san/san-critical-with-nonempty-subject` | none: the subject alternative name isn't critical where there is a subject | RFC 5280 §4.2.1.6 says SHOULD, which `Departure.isDemanded` tells from MUST |

With `strict` or without, a list whose issuer has no key usage says nothing of a certificate (`Crypto.Pkix.Certificate.signsLists`), so the first case stays as it is for every profile.
