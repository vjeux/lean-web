// Signatures with keys on curves and of DSA. One that has a random number in it is only taken back by its key; some are here that the pinned release has made.
#include "messages.h"

namespace {

const char p256_signature[] = "3046022100a47a5051dd83005966f522c95f3bd1d348d48b34924b6ef658935a3cf81f72fc0221008ddd4b86e523bac3c09743f68ace47837583dd8e06063bd8f0c016aacf70b63b";
const char p384_signature[] = "306502307dd2c02a03a3ca91bcccdb2b26cb75c6d55f761ae299235a0455dacd1049c18f04921c93a32c83ed1a29faf4ffa71dcb0231009667cf15c0b20274a4cb4ceb1b0ef28d426ea3fd62f08e27d7f3d19a6d77553d11d397a3c43ed5ed0982d6c807cb2d9d";
const char p521_signature[] = "308187024113771fc47fd0da429ebe6b9a97b7a82b058a3bb7d8f00f068515456bbe6667e58150a44190a70203011c0a1f88497a6a1b389576f40a0a6cab0cfa9ace7aa0438002420176cd45d913b3a9bb04f71182918846878f86a52fa978d1cf160c3e3c71cdc69e25b14feda68bab12ae77615c3b36246f3d91eae5fb1b89b57443f5a24e1fc944bb";
const char k256_signature[] = "3046022100c8654956c157c0fa66b6c9a4a18d0b3a8cb280bb06473cdf05555a43fc5f2525022100c105f3900da66ad93d64150ddb69628b1099ee7ed63c9b44112c4f16d3bb709c";
const char dsa1024_signature[] = "302c0214097bb8c2aadaa597287a5040e13d1ebec7a837ee021459f9f0232c37cb9988c3dad0e2da6b460de57a57";
const char dsa2048_signature[] = "3044022035ea0a898439cc36aad48ba6b904a4e397402f685318602659169dafbbe26bf0022019ea2d609597d2523bb4d4cc7522662c378ebf892a507d357b766ddab68b5131";

// Whether a key takes a signature of the release, for the whole message, for a digest of it, and with a byte changed.
void Taken(EVP_PKEY* key, const char* digest, const char* digits) {
  size_t size = Read(digits, signature, sizeof signature);
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, key, nullptr));
  N(EVP_DigestVerify(context, signature, size, counted, 100));
  End();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, nullptr, nullptr));
  N(EVP_DigestVerify(context, signature, size, counted, 99));
  End();
  EVP_MD_CTX_free(context);
  unsigned char hash[64];
  unsigned int n = 0;
  N(EVP_Digest(counted, 100, hash, &n, EVP_get_digestbyname(digest), nullptr));
  for (int changed : {-1, 0, 1, 3, 5, 9, static_cast<int>(size) - 1}) {
    if (changed >= 0) signature[changed] ^= 1;
    EVP_PKEY_CTX* inner = EVP_PKEY_CTX_new(key, nullptr);
    N(EVP_PKEY_verify_init(inner));
    N(EVP_PKEY_verify(inner, signature, size, hash, n));
    N(EVP_PKEY_verify(inner, signature, size - 1, hash, n));
    N(EVP_PKEY_verify(inner, signature, size + 1, hash, n));
    N(EVP_PKEY_verify(inner, signature, size, hash, n - 1));
    EVP_PKEY_CTX_free(inner);
    End();
    if (changed >= 0) signature[changed] ^= 1;
  }
}

// A signature of a key itself, which the key takes back. The one with a nonce from its message has the same numbers each time (RFC 6979).
void Own(EVP_PKEY* key, const char* digest, bool isFixed) {
  Begin();
  static unsigned int one;
  one = 1;
  if (isFixed) words[count++] = OSSL_PARAM_construct_uint32("nonce-type", &one);
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  EVP_PKEY_CTX* inner = nullptr;
  const int begun = EVP_DigestSignInit_ex(context, &inner, digest, nullptr, nullptr, key, All());
  N(begun);
  const EVP_MD* given = EVP_MD_CTX_get0_md(context);
  S(given == nullptr ? "none" : EVP_MD_get0_name(given));
  End();
  // The release ends with the process when somebody asks more of an algorithm that has refused its digest.
  if (begun != 1) {
    EVP_MD_CTX_free(context);
    return;
  }
  size_t size = 0;
  N(EVP_DigestSign(context, nullptr, &size, counted, 100));
  N(size);
  size = sizeof signature;
  const int signedIt = EVP_DigestSign(context, signature, &size, counted, 100);
  N(signedIt);
  if (isFixed && signedIt == 1) Octets(signature, size);
  End();
  EVP_MD_CTX_free(context);
  if (signedIt != 1) return;
  context = EVP_MD_CTX_new();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, key, nullptr));
  N(EVP_DigestVerify(context, signature, size, counted, 100));
  End();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, nullptr, nullptr));
  N(EVP_DigestVerify(context, signature, size, counted + 1, 100));
  End();
  EVP_MD_CTX_free(context);
}

// SM2, with who signs in front of the message, and a signature of the release (GB/T 32918.2).
const char sm2_d[] = "5cec5dff668b2233ded017a7a655e2a24b61d81dc0daf311219a4c97d8eaade8";
const char sm2_pub[] = "0439699f162ca6260863daf0d5648e6bfb08d45d6ac0324674de11df7fb3f8e0ce7e30c334058eac0396a89f77968aa0ec0a7d179148421f134ccb21de0f29dc52";
const char sm2_signature[] = "3045022100acc062d25aae2f52fdc06776c79279b761d48b6f261df9781945e0e52b802faf02201ac0479f2fb24faf87273bebc2798cf1482c38451d4940bef54ec63420c6b54d";

EVP_PKEY* Sm2Key(const char* d, int selection) {
  Begin();
  WithText("group", "SM2");
  WithOctets("pub", sm2_pub);
  if (selection == pair) WithNumber("priv", d);
  return Made("SM2", selection);
}

void Sm2() {
  for (const char* d : {sm2_d, "00", "fffffffeffffffffffffffffffffffff7203df6b21c6052b53bbf40939d54123"}) {
    EVP_PKEY* key = Sm2Key(d, pair);
    End();
    for (const char* digest : {"SM3", "SHA256", "nothing", static_cast<const char*>(nullptr)}) Own(key, digest, false);
    EVP_PKEY_free(key);
  }
  EVP_PKEY* key = Sm2Key(sm2_d, shown);
  Taken(key, "SM3", sm2_signature);
  Own(key, "SM3", false);
  EVP_PKEY_free(key);
  key = Sm2Key(sm2_d, pair);
  // The name of who signs is part of what is signed, and a null one is none.
  for (int n : {-1, 0, 16, 200}) {
    EVP_MD_CTX* context = EVP_MD_CTX_new();
    EVP_PKEY_CTX* inner = nullptr;
    N(EVP_DigestSignInit_ex(context, &inner, "SM3", nullptr, nullptr, key, nullptr));
    Begin();
    if (n >= 0) words[count++] = OSSL_PARAM_construct_octet_string("distid", counted, n);
    N(EVP_PKEY_CTX_set_params(inner, All()));
    size_t size = sizeof signature;
    N(EVP_DigestSign(context, signature, &size, counted, 100));
    EVP_MD_CTX_free(context);
    for (bool isNamed : {true, false}) {
      context = EVP_MD_CTX_new();
      N(EVP_DigestVerifyInit_ex(context, &inner, "SM3", nullptr, nullptr, key, nullptr));
      if (isNamed) N(EVP_PKEY_CTX_set_params(inner, All()));
      N(EVP_DigestVerify(context, signature, size, counted, 100));
      EVP_MD_CTX_free(context);
    }
    End();
  }
  // What comes after the beginning is too late for the name.
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  EVP_PKEY_CTX* inner = nullptr;
  N(EVP_DigestSignInit_ex(context, &inner, "SM3", nullptr, nullptr, key, nullptr));
  N(EVP_DigestSignUpdate(context, counted, 9));
  Begin();
  words[count++] = OSSL_PARAM_construct_octet_string("distid", counted, 9);
  N(EVP_PKEY_CTX_set_params(inner, All()));
  size_t size = sizeof signature;
  N(EVP_DigestSignFinal(context, signature, &size));
  N(EVP_PKEY_CTX_set_signature_md(inner, EVP_sha256()));
  EVP_MD_CTX_free(context);
  End();
  EVP_PKEY_free(key);
}

// A private key that counts as 0, and other ways to choose a secret number than there are.
void Odd() {
  for (const char* d : {"00", "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551"}) {
    EVP_PKEY* key = CurveKey("prime256v1", p256_pub, d, pair);
    Own(key, "SHA256", true);
    Own(key, "SHA256", false);
    EVP_PKEY_free(key);
  }
  EVP_PKEY* keys[3];
  keys[0] = FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_q, dsa1024_y);
  keys[1] = FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y);
  keys[2] = CurveKey("prime256v1", p256_pub, p256_d, pair);
  Own(keys[0], "SHA1", true);
  Own(keys[0], "SHA1", false);
  for (EVP_PKEY* key : keys) {
    for (int way : {2, 77, -1}) {
      static int value;
      value = way;
      Begin();
      words[count++] = OSSL_PARAM_construct_uint32("nonce-type", reinterpret_cast<unsigned int*>(&value));
      EVP_MD_CTX* context = EVP_MD_CTX_new();
      N(EVP_DigestSignInit_ex(context, nullptr, "SHA1", nullptr, nullptr, key, All()));
      size_t size = sizeof signature;
      N(EVP_DigestSign(context, signature, &size, counted, 100));
      EVP_MD_CTX_free(context);
      context = EVP_MD_CTX_new();
      N(EVP_DigestVerifyInit_ex(context, nullptr, "SHA1", nullptr, nullptr, key, nullptr));
      N(EVP_DigestVerify(context, signature, size, counted, 100));
      EVP_MD_CTX_free(context);
      if (key == keys[0]) ERR_clear_error();
      End();
    }
  }
  // Without a digest there is no number from the message, and with another way neither (RFC 6979, 3.2).
  for (EVP_PKEY* key : keys) {
    for (int way : {1, 2}) {
      static unsigned int value;
      value = way;
      Begin();
      words[count++] = OSSL_PARAM_construct_uint32("nonce-type", &value);
      EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
      N(EVP_PKEY_sign_init(context));
      N(EVP_PKEY_CTX_set_params(context, All()));
      size_t size = sizeof signature;
      N(EVP_PKEY_sign(context, signature, &size, counted, 20));
      EVP_PKEY_CTX_free(context);
      End();
    }
  }
  for (EVP_PKEY* key : keys) EVP_PKEY_free(key);
}

void WithRandom() {
  EVP_PKEY* keys[6];
  keys[0] = CurveKey("prime256v1", p256_pub, p256_d, pair);
  keys[1] = CurveKey("secp384r1", p384_pub, p384_d, pair);
  keys[2] = CurveKey("secp521r1", p521_pub, p521_d, pair);
  keys[3] = CurveKey("secp256k1", k256_pub, k256_d, pair);
  keys[4] = FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y);
  keys[5] = FfcKey("DSA", pair, dsa2048_p, dsa2048_q, dsa2048_g, dsa2048_x, dsa2048_y);
  End();
  Taken(keys[0], "SHA256", p256_signature);
  Taken(keys[1], "SHA384", p384_signature);
  Taken(keys[2], "SHA512", p521_signature);
  Taken(keys[3], "SHA256", k256_signature);
  Taken(keys[4], "SHA1", dsa1024_signature);
  Taken(keys[5], "SHA256", dsa2048_signature);
  Taken(keys[3], "SHA256", p256_signature);
  for (EVP_PKEY* key : keys) {
    for (const char* digest : {"SHA256", "SHA512", "SHA1", "MD5", "SHAKE256", "MD5-SHA1", "nothing"}) {
      Own(key, digest, false);
      Own(key, digest, true);
    }
    Own(key, nullptr, false);
    Own(key, nullptr, true);
    // How long a signature is, too little room for it, and a digest that is longer than the one that is said.
    EVP_PKEY_CTX* inner = EVP_PKEY_CTX_new(key, nullptr);
    N(EVP_PKEY_sign_init(inner));
    size_t size = 0;
    N(EVP_PKEY_sign(inner, nullptr, &size, counted, 20));
    N(size);
    size = 9;
    N(EVP_PKEY_sign(inner, signature, &size, counted, 20));
    End();
    N(EVP_PKEY_CTX_set_signature_md(inner, EVP_sha256()));
    size = sizeof signature;
    N(EVP_PKEY_sign(inner, signature, &size, counted, 20));
    End();
    N(EVP_PKEY_CTX_set_signature_md(inner, nullptr));
    N(EVP_PKEY_CTX_set_rsa_padding(inner, 1));
    End();
    EVP_PKEY_CTX_free(inner);
  }
  for (EVP_PKEY* key : keys) EVP_PKEY_free(key);
  // A public key signs nothing.
  EVP_PKEY* key = CurveKey("prime256v1", p256_pub, nullptr, shown);
  Own(key, "SHA256", true);
  EVP_PKEY_free(key);
  key = FfcKey("DSA", shown, dsa1024_p, dsa1024_q, dsa1024_g, nullptr, dsa1024_y);
  Own(key, "SHA1", true);
  EVP_PKEY_free(key);
}

// Two signatures of the same message each, the second with a point that has a part of order 2, which an equation with the cofactor doesn't see (RFC 8032, 8.9).
const char ed255191_plain[] = "1ff9867b66208550e53e306c8c4e7d412b8bce4d8449edf41e04794ca95ac962862373630fca08ea25b245ed7b0c69f9040583a39feb0bb696f90c87c0f88c09";
const char ed255191_order2[] = "ce06798499df7aaf1ac1cf9373b182bed47431b27bb6120be1fb86b356a5369da253ddf744f02b022924a7747e3d56a9079b239d43b4e59a8a298de0873bb305";
const char ed4481_plain[] = "46ae15da3c0c8c035649c31e116cf1232b6454aff6ba9475e1c2bf1406e3395a845915bc90bfbb427ce8c3dbae6f635be7b3db1ca50ffa5b00d90f5134cf61d06e6a5d64d0debdec2817d5998a9d6c930d1cba2efba3379923a8e52f8042ad878f5c5ea523badfe782b1fe8a6f0f39700e00";
const char ed4481_order2[] = "b951ea25c3f373fca9b63ce1ee930edcd49bab5009456b8a1e3d40ebf81cc6a57ba6ea436f4044bd83173c2451909ca4184c24e35af005a48062a91799fb9fdfadfdd9de9cae91f466c91ba502ff78a182ef01ef4913775719895515e9a2decd872bc38cc387c0339478205c3652a2a73a00";

void Edwards() {
  EVP_PKEY* key = RawKey("ED25519", ed255191_d, ed255191_x);
  EVP_PKEY* larger = RawKey("ED448", ed4481_d, ed4481_x);
  End();
  for (const char* digits : {ed255191_plain, ed255191_order2, ed4481_plain, ed4481_order2}) {
    const size_t size = Read(digits, signature, sizeof signature);
    EVP_MD_CTX* context = EVP_MD_CTX_new();
    N(EVP_DigestVerifyInit_ex(context, nullptr, nullptr, nullptr, nullptr, size == 64 ? key : larger, nullptr));
    N(EVP_DigestVerify(context, signature, size, counted, 100));
    EVP_MD_CTX_free(context);
    End();
  }
  for (const char* digest : {static_cast<const char*>(nullptr), "", "SHA512"}) {
    Begin();
    Fixed(key, digest, 100);
    Fixed(larger, digest, 100);
  }
  Begin();
  Fixed(key, nullptr, 0);
  Fixed(larger, nullptr, 0);
  for (const char* instance : {"Ed25519", "Ed25519ctx", "Ed448", "nothing"}) {
    for (int n : {-1, 0, 7, 255, 256}) {
      Begin();
      WithText("instance", instance);
      if (n >= 0) words[count++] = OSSL_PARAM_construct_octet_string("context-string", counted, n);
      if (instance[2] == '2') Fixed(key, nullptr, 20);
      if (instance[2] != '2') Fixed(larger, nullptr, 20);
    }
  }
  for (int n : {0, 7, 255, 256}) {
    Begin();
    words[count++] = OSSL_PARAM_construct_octet_string("context-string", counted, n);
    Fixed(key, nullptr, 20);
    Fixed(larger, nullptr, 20);
  }
  EVP_PKEY_free(key);
  EVP_PKEY_free(larger);
  key = RawKey("ED25519", nullptr, ed255191_x);
  Begin();
  Fixed(key, nullptr, 20);
  EVP_PKEY_free(key);
}

}  // namespace

void calls() {
  Count();
  WithRandom();
  Odd();
  Sm2();
  Edwards();
}
