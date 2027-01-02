// Keys of ML-DSA and ML-KEM.
#include "keys.h"

namespace {

// One from a seed, its halves one by one, a seed that is too short, and a private half that doesn't belong to the public one.
void Of(const char* kind, const char* seedName, int seed) {
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string(seedName, counted, seed);
  EVP_PKEY* own = Made(kind, pair);
  static unsigned char secret[6000];
  static unsigned char shownHalf[6000];
  size_t n = sizeof secret;
  size_t m = sizeof shownHalf;
  N(EVP_PKEY_get_raw_private_key(own, secret, &n));
  N(EVP_PKEY_get_raw_public_key(own, shownHalf, &m));
  N(n);
  N(m);
  Whole(own);
  Whole(EVP_PKEY_new_raw_private_key_ex(nullptr, kind, nullptr, secret, n));
  Whole(EVP_PKEY_new_raw_public_key_ex(nullptr, kind, nullptr, shownHalf, m));
  Whole(EVP_PKEY_new_raw_public_key_ex(nullptr, kind, nullptr, shownHalf, m - 1));
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string(seedName, counted, seed - 1);
  Whole(Made(kind, pair));
  shownHalf[m - 1] ^= 1;
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string("priv", secret, n);
  words[count++] = OSSL_PARAM_construct_octet_string("pub", shownHalf, m);
  Whole(Made(kind, pair));
}

}  // namespace

void calls() {
  Count();
  Of("ML-DSA-44", "seed", 32);
  Of("ML-DSA-65", "seed", 32);
  Of("ML-DSA-87", "seed", 32);
  Of("ML-KEM-512", "seed", 64);
  Of("ML-KEM-768", "seed", 64);
  Of("ML-KEM-1024", "seed", 64);
}
