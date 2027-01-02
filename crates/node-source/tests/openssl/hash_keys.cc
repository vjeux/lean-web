// Keys of SLH-DSA, which takes a seed only when a key is made.
#include "keys.h"

namespace {

void Hashes(const char* kind, int seed) {
  for (int n : {seed, seed - 1}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, kind, nullptr);
    N(EVP_PKEY_keygen_init(context));
    Begin();
    words[count++] = OSSL_PARAM_construct_octet_string("seed", counted, n);
    N(EVP_PKEY_CTX_set_params(context, All()));
    EVP_PKEY* own = nullptr;
    N(EVP_PKEY_keygen(context, &own));
    EVP_PKEY_CTX_free(context);
    End();
    if (own == nullptr) return;
    static unsigned char secret[200];
    static unsigned char shownHalf[100];
    size_t size = sizeof secret;
    size_t m = sizeof shownHalf;
    N(EVP_PKEY_get_raw_private_key(own, secret, &size));
    N(EVP_PKEY_get_raw_public_key(own, shownHalf, &m));
    Octets(secret, size);
    Octets(shownHalf, m);
    Whole(own);
    Whole(EVP_PKEY_new_raw_private_key_ex(nullptr, kind, nullptr, secret, size));
    Whole(EVP_PKEY_new_raw_private_key_ex(nullptr, kind, nullptr, secret, size - 1));
    Whole(EVP_PKEY_new_raw_public_key_ex(nullptr, kind, nullptr, shownHalf, m));
    Whole(EVP_PKEY_new_raw_public_key_ex(nullptr, kind, nullptr, shownHalf, m + 1));
    // A private half that doesn't belong to its public one.
    secret[size - 1] ^= 1;
    Whole(EVP_PKEY_new_raw_private_key_ex(nullptr, kind, nullptr, secret, size));
  }
}

}  // namespace

void calls() {
  Count();
  Hashes("SLH-DSA-SHA2-128f", 48);
  Hashes("SLH-DSA-SHAKE-192f", 72);
}
