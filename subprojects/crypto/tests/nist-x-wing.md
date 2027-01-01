# NIST's vectors of X-Wing: seeds without their first half, and secrets of ciphertexts before they were changed

**Cases**: `X-WING-encapDecap-1.0/1` to `/25` of `crypto/acvp`, which ask for an encapsulation with the file's seed, and the ten cases among `/26` to `/40` whose reason is "modified ctX" or "modified ctM", in `gen-val/json-files/X-WING-encapDecap-1.0/internalProjection.json` of NIST's ACVP server, the version of Dec 28 2026. Only the 25 encapsulations are expected to fail.

**What the text says.** X-Wing is MLKEM768-X25519 (draft-irtf-cfrg-concrete-hybrid-kems, 4.2). An encapsulation takes 64 random octets: the first 32 are the message m of ML-KEM, and the others are the private key that X25519 uses once (see draft-irtf-cfrg-hybrid-kems, A). Decapsulation never says that a ciphertext is wrong: from one that was changed it gets another secret, for ML-KEM rejects implicitly and the hash has X25519's share in it.

**What the file has.**

- All 25 `eseed` begin with 32 octets that are 0. Each ciphertext was made with another m: the private key that stands beside it gives that m (case 1 has `30702b14f1def67f…`), and with that m and the second half of the `eseed` the ciphertext comes out again, octet for octet. So the file doesn't say which m it has used.
- In the ten changed ciphertexts one bit is turned: the lowest one of the first octet of ML-KEM's part ("modified ctM") or of X25519's ("modified ctX"). The `ss` beside it is the secret of the ciphertext before that.

**What this library does.** It computes what the text says. With the file's `eseed` another ciphertext comes out, so these 25 runs are expected to fail. Each of these ciphertexts is decapsulated too (`/back`), and gives the file's secret. For a changed ciphertext the suite asks twice: as it stands it has to give another secret than the file's, and with the bit turned back the file's.

**How it was checked.** With Node 26.15.1 on Jan 1 2027, whose OpenSSL has ML-KEM-768, X25519, SHAKE256 and SHA3-256, put together by the text: for the 30 ciphertexts that weren't changed the file's secret comes out, for the ten others it doesn't, and it does for each of these ten when the bit is turned back. Nobody has reported it to NIST; it is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
