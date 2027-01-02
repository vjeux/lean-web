// How keys are made, and what the contexts for it take. A new key is another one each time, so what stands here is what it says of itself, and that it is right.
#include "new_keys.h"

namespace {

// What a context takes before, for a whole key and for what keys have in common.
void Lists() {
  for (const char* kind : {"RSA", "RSA-PSS", "DH", "DHX", "DSA", "EC", "SM2", "X25519", "X448", "ED25519", "ED448", "ML-DSA-44", "ML-KEM-512", "SLH-DSA-SHA2-128f"}) {
    S(kind);
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, kind, nullptr);
    Settable(context);
    N(EVP_PKEY_keygen_init(context));
    Settable(context);
    End();
    N(EVP_PKEY_paramgen_init(context));
    Settable(context);
    N(EVP_PKEY_keygen(context, nullptr));
    End();
    N(EVP_PKEY_fromdata_init(context));
    Settable(context);
    EVP_PKEY_CTX_free(context);
    End();
  }
  for (const char* name : {"RSA", "RSA-SHA256", "DSA", "DSA-SHA1", "ECDSA", "SM2", "ED25519", "ED25519ph", "ED25519ctx", "ED448", "ML-DSA-65", "SLH-DSA-SHAKE-256s", "HMAC", "EC", "nothing"}) {
    EVP_SIGNATURE* own = EVP_SIGNATURE_fetch(nullptr, name, nullptr);
    N(own != nullptr);
    const OSSL_PARAM* all = EVP_SIGNATURE_settable_ctx_params(own);
    if (all == nullptr) S("nothing");
    for (; all != nullptr && all->key != nullptr; all++) S(all->key);
    EVP_SIGNATURE_free(own);
    End();
  }
}

// What the contexts of a key take that have begun something.
void Operations() {
  EVP_PKEY* keys[6];
  keys[0] = Rsa512("RSA", pair);
  keys[1] = CurveKey("prime256v1", p256_pub, p256_d, pair);
  keys[2] = RawKey("ED25519", ed255191_d, ed255191_x);
  keys[3] = RawKey("X25519", x255191_d, x255191_x);
  keys[4] = FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y);
  keys[5] = FfcKey("DH", pair, dh512_p, nullptr, dh512_g, dh512_x, dh512_y);
  End();
  for (EVP_PKEY* key : keys) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
    Settable(context);
    N(EVP_PKEY_sign_init(context));
    Settable(context);
    End();
    N(EVP_PKEY_encrypt_init(context));
    Settable(context);
    End();
    N(EVP_PKEY_derive_init(context));
    Settable(context);
    End();
    N(EVP_PKEY_encapsulate_init(context, nullptr));
    Settable(context);
    End();
    EVP_PKEY_CTX_free(context);
    EVP_MD_CTX* hashing = EVP_MD_CTX_new();
    const int begun = EVP_DigestSignInit_ex(hashing, &context, nullptr, nullptr, nullptr, key, nullptr);
    N(begun);
    if (begun == 1) {
      Settable(context);
      // The digest is fixed now.
      N(EVP_PKEY_CTX_set_signature_md(context, EVP_sha1()));
    }
    EVP_MD_CTX_free(hashing);
    End();
  }
  // Each function that sets one thing, for each key, before anything has begun and for the making of a key.
  for (EVP_PKEY* key : keys) {
    for (int begun = 0; begun < 4; begun++) {
      EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
      if (begun == 1) N(EVP_PKEY_keygen_init(context));
      if (begun == 2) N(EVP_PKEY_paramgen_init(context));
      if (begun == 3) N(EVP_PKEY_derive_init(context));
      N(EVP_PKEY_CTX_set_rsa_padding(context, 1));
      N(EVP_PKEY_CTX_set_rsa_pss_saltlen(context, 3));
      N(EVP_PKEY_CTX_set_rsa_mgf1_md(context, EVP_sha256()));
      N(EVP_PKEY_CTX_set_rsa_oaep_md(context, EVP_sha256()));
      End();
      N(EVP_PKEY_CTX_set0_rsa_oaep_label(context, nullptr, 0));
      N(EVP_PKEY_CTX_set_signature_md(context, EVP_sha256()));
      N(EVP_PKEY_CTX_set_rsa_keygen_bits(context, 1024));
      N(EVP_PKEY_CTX_set_rsa_pss_keygen_md(context, EVP_sha256()));
      N(EVP_PKEY_CTX_set_rsa_pss_keygen_mgf1_md(context, EVP_sha256()));
      N(EVP_PKEY_CTX_set_rsa_pss_keygen_saltlen(context, 7));
      End();
      N(EVP_PKEY_CTX_set_dh_paramgen_prime_len(context, 512));
      N(EVP_PKEY_CTX_set_dh_paramgen_generator(context, 2));
      N(EVP_PKEY_CTX_set_dsa_paramgen_bits(context, 1024));
      N(EVP_PKEY_CTX_set_dsa_paramgen_q_bits(context, 160));
      N(EVP_PKEY_CTX_set_dh_pad(context, 1));
      End();
      EVP_PKEY_CTX_free(context);
    }
    EVP_PKEY_free(key);
  }
  N(EVP_PKEY_CTX_set_rsa_padding(nullptr, 1));
  N(EVP_PKEY_CTX_set_rsa_keygen_bits(nullptr, 1));
  N(EVP_PKEY_CTX_set_dh_pad(nullptr, 1));
  N(EVP_PKEY_CTX_set_dsa_paramgen_bits(nullptr, 1));
  N(EVP_PKEY_keygen_init(nullptr));
  N(EVP_PKEY_paramgen_init(nullptr));
  N(EVP_PKEY_fromdata_init(nullptr));
  End();
}

void Rsa() {
  Begin();
  WithInteger("bits", 1024);
  MakeOne("RSA", true);
  Begin();
  WithInteger("bits", 513);
  WithNumber("e", "03");
  MakeOne("RSA", true);
  Begin();
  WithInteger("bits", 1024);
  WithInteger("primes", 3);
  MakeOne("RSA", true);
  // Too short, an exponent that is even or 1, and too many primes.
  for (int bits : {0, 511, -5}) {
    Begin();
    WithInteger("bits", bits);
    MakeOne("RSA", true);
  }
  for (const char* e : {"01", "02", "00", "10001f"}) {
    Begin();
    WithInteger("bits", 512);
    WithNumber("e", e);
    MakeOne("RSA", true);
  }
  for (int primes : {0, 1, 3, 9}) {
    Begin();
    WithInteger("bits", 512);
    WithInteger("primes", primes);
    MakeOne("RSA", true);
  }
  Begin();
  WithInteger("bits", 512);
  WithText("digest", "SHA256");
  WithText("mgf1-digest", "SHA1");
  WithInteger("saltlen", 11);
  MakeOne("RSA-PSS", true);
  Begin();
  WithInteger("bits", 512);
  WithInteger("saltlen", 11);
  MakeOne("RSA-PSS", true);
  Begin();
  WithInteger("bits", 512);
  MakeOne("RSA-PSS", true);
  // By the functions that Node asks.
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, "RSA-PSS", nullptr);
  N(EVP_PKEY_keygen_init(context));
  N(EVP_PKEY_CTX_set_rsa_keygen_bits(context, 512));
  BIGNUM* e = BN_new();
  N(BN_set_word(e, 17));
  N(EVP_PKEY_CTX_set1_rsa_keygen_pubexp(context, e));
  BN_free(e);
  N(EVP_PKEY_CTX_set_rsa_pss_keygen_md(context, EVP_sha1()));
  N(EVP_PKEY_CTX_set_rsa_pss_keygen_mgf1_md(context, EVP_sha256()));
  N(EVP_PKEY_CTX_set_rsa_pss_keygen_saltlen(context, 7));
  EVP_PKEY* key = nullptr;
  N(EVP_PKEY_keygen(context, &key));
  EVP_PKEY_CTX_free(context);
  New(key);
  EVP_PKEY_free(key);
}

void Curves() {
  for (const char* group : {"P-256", "secp521r1", "secp256k1", "sect163k1", "nothing"}) {
    Begin();
    WithText("group", group);
    MakeOne("EC", true);
    MakeOne("EC", false);
  }
  for (const char* encoding : {"explicit", "named_curve", "nothing"}) {
    Begin();
    WithText("group", "P-256");
    WithText("encoding", encoding);
    MakeOne("EC", true);
  }
  Begin();
  MakeOne("EC", true);
  for (const char* kind : {"SM2", "X25519", "X448", "ED25519", "ED448", "ML-DSA-44", "ML-DSA-65", "ML-KEM-512", "ML-KEM-768"}) {
    MakeOne(kind, true);
    MakeOne(kind, false);
  }
  EVP_PKEY* own = CurveKey("secp384r1", p384_pub, nullptr, shown);
  MakeLike(own);
  EVP_PKEY_free(own);
  // A key for DHKEM from given material (RFC 9180, 7.1.3), and one of ML-KEM from a seed: each time the same.
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string("seed", counted, 64);
  own = Make("ML-KEM-512", true);
  Halves(own);
  EVP_PKEY_free(own);
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string("seed", counted, 32);
  own = Make("ML-DSA-44", true);
  Halves(own);
  EVP_PKEY_free(own);
  words[0] = OSSL_PARAM_construct_octet_string("seed", counted, 31);
  MakeOne("ML-DSA-44", true);
}

}  // namespace

void calls() {
  Count();
  Lists();
  Operations();
  Rsa();
  Curves();
}
