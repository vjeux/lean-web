# How many bytes of a packet's number go out

**Clause**: RFC 9000, May 2021, §A.2, beside §17.1.

**What the text says.** §17.1 has the rule:

> After an acknowledgment is received for a packet number space, the sender MUST use a packet number size able to represent more than twice as large a range as the difference between the largest acknowledged packet number and the packet number being sent.

§A.2 computes the size in pseudocode, where `num_unacked` is that difference:

```
  min_bits  = log(num_unacked, 2) + 1
  num_bytes = ceil(min_bits / 8)
```

**The problem.** For a difference of 128, 32,768 or 8,388,608 the two say something else. With 128 the pseudocode has 8 bits and so one byte, which stands for 256 numbers: twice as many, and not more. The sentence below the rule is on the side of the pseudocode, “at least one bit more than the base-2 logarithm of the number of contiguous unacknowledged packet numbers”, and so is the example of §A.2, which wants “at least twice this range”.

**What the library does.** `Net.Quic.packetNumberSize` keeps the rule, for that is what binds, and takes a byte more at these three differences. Nothing is lost by either: a receiver finds the number again from one byte, for it looks up to 128 numbers above the one that it expects next (§A.3; the theorem `Net.Quic.decode_truncated`).

**What programs do.** OpenSSL 3.5.10 takes one byte for 128, two for 32,768 and three for 8,388,608, as the pseudocode has it (`ossl_quic_wire_determine_pn_len` in `ssl/quic/quic_wire_pkt.c`, read and not run).

**Known elsewhere.** The RFC Editor has seven errata for RFC 9000 in the pinned list, and none is about this place. We report nothing ourselves (spec 002 FR8).
