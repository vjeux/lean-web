# Private keys of ML-KEM that are called expanded and are seeds

**Clause**: draft-irtf-cfrg-concrete-hybrid-kems-04, appendix B, "Test Vectors", beside its 3.2.1.

**What the text says.** Each example of the three hybrid mechanisms has the private key of its first part as `decapsulation_key_pq`, and

> The decapsulation_key_pq values are ML-KEM expanded private keys in the format defined by [FIPS203].

**The problem.** An expanded private key has 2,400 bytes for ML-KEM-768 and 3,168 for ML-KEM-1024 (FIPS 203, table 3). All 30 values that are printed have 64. They are the seeds d ‖ z, which is the form that 3.2.1 gives a private key in this text: "Ndk: 64".

**What the library does.** `Crypto.MlKem.kem` has the seed as its private key, as 3.2.1 says, and `suite crypto/printed` (`concrete-hybrid-kems`) compares the printed values with what `Crypto.Hybrid.expand` gives for the first part. All 30 are equal to it.

**What programs do.** Nothing depends on it: a hybrid private key is the seed of 32 bytes alone, and neither form of the part leaves a program.

**Known elsewhere.** The list of issues of the draft was not searched. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
