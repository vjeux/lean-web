# Two functions of messages that the text doesn't define

**Clause**: ITU-T H.264, edition of June 2026: §D.1.1, its syntax.

**What the text says.** Behind the payload of a message whose type can be extended the syntax asks two functions: whether there is more data in the payload, and whether an extension is there. Neither is among the functions of §7.2, and no other place of the text says what they give. The number of bits of the element that they guard isn't said either.

**What is meant.** H.265 has the same structure for its messages and defines both functions in its §7.2 (edition of January 2026): the first one is true until the last byte of the payload is read, the second one unless the next bit is the last 1 of the payload. Its semantics of messages say how long the extension is: as many bits as stand before that last 1. No message of H.264 that is defined today has any: their types are of the kind for which the syntax doesn't ask, but for those of H.274.

**What the transcription does.** The three are defined so in `readings.txt` beside the reader of the text. No message that a browser looks at is of these types, and a message that no browser knows is passed over by its size, so nothing but the examples comes here.

**Known elsewhere.** Not searched yet. We did not report it.
