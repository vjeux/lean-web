# An alternative with two names

**Clause**: RFC 5652, section 11.3 ("Signing Time") and section 12.1, the module `CryptographicMessageSyntax2004`.

**What the text says.** Section 11.3 defines

```
Time ::= CHOICE {
  utcTime UTCTime,
  generalizedTime GeneralizedTime }
```

and the module has

```
Time ::= CHOICE {
  utcTime UTCTime,
  generalTime GeneralizedTime }
```

**The problem.** The second alternative has two names. In an encoding the names of a CHOICE are not written, so that no message is affected, but whoever takes the module for a compiler and the section for the code that uses its types looks for a name that isn't there. RFC 5280, 4.1 has `generalTime`.

**What the library does.** `Crypto.Cms.signingTimeIn` reads by the module, and so by `generalTime`. Before, it asked for the name of 11.3 and refused every time from 2050 on; `suite crypto/held` (`cms_signatures`) has times on both sides of 1950 and of 2050 in both types.

**What programs do.** Nothing depends on it.

**Known elsewhere.** The RFC Editor's list of errata, in the version that is pinned, has none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
