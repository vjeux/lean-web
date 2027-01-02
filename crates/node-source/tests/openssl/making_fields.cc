// How keys for DSA and Diffie-Hellman are made, with domains that are made first.
#include "new_keys.h"

namespace {

void Fields() {
  // Groups with names, and a group of somebody else.
  for (const char* group : {"modp_1536", "ffdhe2048", "dh_1024_160", "nothing"}) {
    Begin();
    WithText("group", group);
    MakeOne("DH", true);
    MakeOne("DH", false);
  }
  Begin();
  WithText("group", "modp_2048");
  WithInteger("priv_len", 224);
  MakeOne("DH", true);
  Begin();
  MakeOne("DH", true);
  MakeOne("DSA", true);
  EVP_PKEY* own = FfcKey("DH", common, dh512_p, nullptr, dh512_g, nullptr, nullptr);
  MakeLike(own);
  EVP_PKEY_free(own);
  own = FfcKey("DSA", common, dsa1024_p, dsa1024_q, dsa1024_g, nullptr, nullptr);
  MakeLike(own);
  EVP_PKEY_free(own);
  // New domains: a safe prime, and the two numbers of FIPS 186-4.
  for (int generator : {2, 5}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, "DH", nullptr);
    N(EVP_PKEY_paramgen_init(context));
    N(EVP_PKEY_CTX_set_dh_paramgen_prime_len(context, 512));
    N(EVP_PKEY_CTX_set_dh_paramgen_generator(context, generator));
    EVP_PKEY* key = nullptr;
    N(EVP_PKEY_paramgen(context, &key));
    EVP_PKEY_CTX_free(context);
    New(key);
    EVP_PKEY_free(key);
  }
  for (int length : {1, 511, 1024}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, length == 1024 ? "DSA" : "DH", nullptr);
    N(EVP_PKEY_paramgen_init(context));
    N(EVP_PKEY_CTX_set_dsa_paramgen_bits(context, length));
    N(EVP_PKEY_CTX_set_dsa_paramgen_q_bits(context, 160));
    EVP_PKEY* key = nullptr;
    N(EVP_PKEY_paramgen(context, &key));
    EVP_PKEY_CTX_free(context);
    New(key);
    if (key != nullptr) MakeLike(key);
    EVP_PKEY_free(key);
  }
}

}  // namespace

void calls() {
  Count();
  Fields();
}
