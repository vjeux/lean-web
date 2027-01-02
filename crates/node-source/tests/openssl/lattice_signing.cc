// Signatures of ML-DSA.
#include "messages.h"

namespace {

void Lattice() {
  for (const char* kind : {"ML-DSA-44", "ML-DSA-65", "ML-DSA-87"}) {
    Begin();
    words[count++] = OSSL_PARAM_construct_octet_string("seed", counted, 32);
    EVP_PKEY* key = Made(kind, pair);
    End();
    for (int n : {-1, 0, 7, 255, 256}) {
      Begin();
      WithInteger("deterministic", 1);
      if (n >= 0) words[count++] = OSSL_PARAM_construct_octet_string("context-string", counted, n);
      Fixed(key, nullptr, 100);
    }
    Begin();
    WithInteger("deterministic", 1);
    Fixed(key, "SHA256", 100);
    WithInteger("message-encoding", 0);
    Fixed(key, nullptr, 100);
    Begin();
    WithInteger("deterministic", 1);
    WithInteger("mu", 1);
    Fixed(key, nullptr, 64);
    Fixed(key, nullptr, 65);
    Begin();
    words[count++] = OSSL_PARAM_construct_octet_string("test-entropy", counted, 32);
    Fixed(key, nullptr, 100);
    EVP_PKEY_free(key);
  }
}

}  // namespace

void calls() {
  Count();
  Lattice();
}
