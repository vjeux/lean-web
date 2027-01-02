// Keys that lack something, or have numbers that no key has, and what the library still says of them. Where it ends with the process, or never ends, nothing stands here: our Lean stops there.
#include "keys.h"

namespace {

unsigned char out[9000];

void Ask(EVP_PKEY* key) {
  End();
  if (key == nullptr) return;
  Checks(key);
  EVP_PKEY_free(key);
}

// Factors of 0 and 1, and orders of 0.
void Zeros() {
  Ask(RsaKey("RSA", pair, rsa512_n, rsa512_d, "01", rsa512_n, rsa512_dp, rsa512_dq, rsa512_qi));
  Ask(RsaKey("RSA", pair, rsa512_n, rsa512_d, rsa512_n, "01", rsa512_dp, rsa512_dq, rsa512_qi));
  Ask(RsaKey("RSA", pair, rsa512_n, rsa512_d, "00", rsa512_q, rsa512_dp, rsa512_dq, rsa512_qi));
  Ask(RsaKey("RSA", pair, rsa512_n, rsa512_d, rsa512_p, "00", rsa512_dp, rsa512_dq, rsa512_qi));
  Ask(RsaKey("RSA", pair, "00", rsa512_d, rsa512_p, rsa512_q, rsa512_dp, rsa512_dq, rsa512_qi));
  Ask(RsaKey("RSA", pair, rsa512_n, "00", rsa512_p, rsa512_q, rsa512_dp, rsa512_dq, rsa512_qi));
  Ask(FfcKey("DHX", pair, dsa1024_p, "00", dsa1024_g, dsa1024_x, dsa1024_y));
  Ask(FfcKey("DSA", pair, dsa1024_p, "00", dsa1024_g, dsa1024_x, dsa1024_y));
  Ask(FfcKey("DSA", pair, "00", dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y));
  Ask(FfcKey("DSA", pair, dsa1024_p, dsa1024_q, "00", dsa1024_x, dsa1024_y));
  Ask(FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, "00"));
  Ask(FfcKey("DH", pair, "00", nullptr, "02", "05", "20"));
  Ask(FfcKey("DH", pair, dh512_p, nullptr, "00", dh512_x, dh512_y));
}

// Keys that lack their numbers.
void Missing() {
  for (const char* kind : {"RSA", "RSA-PSS", "DH", "DHX", "DSA"}) {
    Begin();
    EVP_PKEY* key = Made(kind, common);
    End();
    if (key == nullptr) continue;
    Says(key);
    EVP_PKEY_free(key);
  }
  // A signature by DSA without the public number.
  EVP_PKEY* key = FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, nullptr);
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
  size_t size = sizeof out;
  N(EVP_PKEY_sign_init(context));
  N(EVP_PKEY_sign(context, out, &size, counted, 20));
  EVP_PKEY_CTX_free(context);
  Ask(key);
  // Curves without a point.
  Begin();
  WithText("group", "prime256v1");
  EVP_PKEY* bare = Made("EC", common);
  key = CurveKey("prime256v1", p256_pub, p256_d, pair);
  End();
  context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_derive_init(context));
  N(EVP_PKEY_derive_set_peer(context, bare));
  N(EVP_PKEY_derive(context, out, &size));
  EVP_PKEY_CTX_free(context);
  End();
  context = EVP_PKEY_CTX_new(bare, nullptr);
  N(EVP_PKEY_verify_init(context));
  N(EVP_PKEY_verify(context, out, Read("3006020101020101", out, 9), counted, 20));
  N(EVP_PKEY_sign_init(context));
  size = sizeof out;
  N(EVP_PKEY_sign(context, out, &size, counted, 20));
  End();
  N(EVP_PKEY_derive_init(context));
  N(EVP_PKEY_derive(context, nullptr, &size));
  End();
  N(EVP_PKEY_encapsulate_init(context, nullptr));
  N(EVP_PKEY_decapsulate_init(context, nullptr));
  EVP_PKEY_CTX_free(context);
  Ask(bare);
  EVP_PKEY_free(key);
  Begin();
  WithText("group", "SM2");
  key = Made("SM2", common);
  context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_verify_init(context));
  N(EVP_PKEY_verify(context, out, Read("3006020101020101", out, 9), counted, 32));
  N(EVP_PKEY_sign_init(context));
  size = sizeof out;
  N(EVP_PKEY_sign(context, out, &size, counted, 32));
  EVP_PKEY_CTX_free(context);
  Ask(key);
  // Diffie–Hellman without a prime, and with a length for private keys that is below zero.
  Begin();
  WithNumber("g", "02");
  WithNumber("priv", "05");
  WithNumber("pub", "20");
  key = Made("DH", pair);
  N(EVP_PKEY_get_bits(key));
  N(EVP_PKEY_get_size(key));
  End();
  context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_derive_init(context));
  size = 77;
  N(EVP_PKEY_derive(context, nullptr, &size));
  N(size);
  N(EVP_PKEY_derive_set_peer(context, key));
  N(EVP_PKEY_derive(context, out, &size));
  EVP_PKEY_CTX_free(context);
  Ask(key);
  Begin();
  WithText("group", "ffdhe2048");
  WithInteger("priv_len", -5);
  key = Made("DH", common);
  int length = 0;
  N(EVP_PKEY_get_int_param(key, "priv_len", &length));
  N(length);
  End();
  context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_keygen_init(context));
  EVP_PKEY* other = nullptr;
  N(EVP_PKEY_keygen(context, &other));
  EVP_PKEY_CTX_free(context);
  EVP_PKEY_free(other);
  Ask(key);
}

// Parameters that are no numbers of a key, or have no place.
void Wrong() {
  Begin();
  WithText("field-type", "prime-field");
  WithNumber("p", "17");
  WithNumber("a", "01");
  WithNumber("b", "01");
  WithOctets("generator", "00");
  WithNumber("order", "07");
  Ask(Made("EC", common));
  Begin();
  WithText("group", "prime256v1");
  words[count++] = OSSL_PARAM_construct_octet_string("pub", nullptr, 65);
  Ask(Made("EC", shown));
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string("pub", nullptr, 32);
  Ask(Made("X25519", shown));
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string("seed", nullptr, 32);
  Ask(Made("ML-DSA-44", pair));
  Begin();

  WithText("group", "prime256v1");
  words[count++] = OSSL_PARAM_construct_BN("priv", nullptr, 32);
  WithOctets("pub", p256_pub);
  Ask(Made("EC", pair));
  // Three factors, and not as many exponents.
  Begin();
  WithNumber("n", rsa512_n);
  WithNumber("e", "010001");
  WithNumber("d", rsa512_d);
  WithNumber("rsa-factor1", rsa512_p);
  WithNumber("rsa-factor2", rsa512_q);
  WithNumber("rsa-factor3", "0b");
  WithNumber("rsa-exponent1", rsa512_dp);
  WithNumber("rsa-exponent2", rsa512_dq);
  WithNumber("rsa-coefficient1", rsa512_qi);
  Ask(Made("RSA", pair));
  Begin();
  WithNumber("n", rsa512_n);
  WithNumber("e", "010001");
  WithNumber("d", rsa512_d);
  WithNumber("rsa-factor1", rsa512_p);
  WithNumber("rsa-factor2", rsa512_q);
  WithNumber("rsa-factor3", "0b");
  Ask(Made("RSA", pair));
  // A label of a length below zero.
  EVP_PKEY* key = Rsa512("RSA", pair);
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_encrypt_init(context));
  void* label = OPENSSL_memdup(counted, 9);
  const int done = EVP_PKEY_CTX_set0_rsa_oaep_label(context, label, -1);
  N(done);
  if (done <= 0) OPENSSL_free(label);
  EVP_PKEY_CTX_free(context);
  Ask(key);
}

// A private key whose factors, exponents and modulus don't belong together, and what it signs then: another number each time when nothing in it belongs to the public half.
void Mixed() {
  EVP_PKEY* keys[5];
  keys[0] = RsaKey("RSA", pair, rsa512_n, rsa512_d, rsa512_p, rsa512_q, rsa512_dq, rsa512_dp, rsa512_qi);
  keys[1] = RsaKey("RSA", pair, rsa512_n, rsa512_d, rsa512_q, rsa512_p, rsa512_dp, rsa512_dq, rsa512_qi);
  keys[2] = RsaKey("RSA", pair, rsa512_n, "03", rsa512_p, rsa512_q, rsa512_dp, rsa512_dq, rsa512_qi);
  keys[3] = RsaKey("RSA", pair, rsa512_n, "03", rsa512_p, rsa512_q, rsa512_dq, rsa512_dp, rsa512_qi);
  keys[4] = Rsa512("RSA", pair);
  End();
  for (EVP_PKEY* key : keys) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
    size_t size = 1000;
    size_t again = 1000;
    N(EVP_PKEY_sign_init(context));
    N(EVP_PKEY_sign(context, out, &size, counted, 20));
    N(EVP_PKEY_sign(context, out + 1000, &again, counted, 20));
    const bool isSame = memcmp(out, out + 1000, size) == 0;
    N(size);
    N(isSame);
    if (isSame) Octets(out, size);
    EVP_PKEY_CTX_free(context);
    End();
    EVP_PKEY_free(key);
  }
}

// A signature whose beginning was refused.
void Refused() {
  EVP_PKEY* keys[3];
  keys[0] = CurveKey("prime256v1", p256_pub, p256_d, pair);
  keys[1] = Rsa512("RSA", pair);
  keys[2] = FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y);
  for (EVP_PKEY* key : keys) {
    EVP_MD_CTX* context = EVP_MD_CTX_new();
    size_t size = sizeof out;
    N(EVP_DigestSignInit_ex(context, nullptr, "nothing", nullptr, nullptr, key, nullptr));
    N(EVP_DigestSign(context, nullptr, &size, counted, 9));
    N(EVP_DigestSignUpdate(context, counted, 9));
    N(EVP_DigestSignFinal(context, out, &size));
    EVP_MD_CTX_free(context);
    End();
  }
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  size_t size = sizeof out;
  N(EVP_DigestSignInit_ex(context, nullptr, "SHAKE128", nullptr, nullptr, keys[0], nullptr));
  N(EVP_DigestSign(context, nullptr, &size, counted, 9));
  N(EVP_DigestSignUpdate(context, counted, 9));
  N(EVP_DigestSignFinal(context, out, &size));
  N(EVP_DigestSign(context, out, &size, counted, 9));
  End();
  EVP_MD_CTX_free(context);
  for (EVP_PKEY* key : keys) EVP_PKEY_free(key);
}

}  // namespace

void calls() {
  Count();
  Zeros();
  Missing();
  Wrong();
  Mixed();
  Refused();
}
