// Signatures: of messages and of digests, with each kind of key. A signature that has a random number in it is only taken back by its key; some are here that the pinned release has made.
#include "keys.h"

namespace {

const char rsa1024_sha256_32[] = "a4c107a7ce833c0b30c4ddd3d72df0c4a0cfe02162f9359817ec983bbaeb52ee647c75a2b2c826c9d667eae7e406290f46bbf4e2d536bc9a785461ad30608b9c230857c9de5e51e7f506eb19afd49942b1dc089c32a3992cbe8c91da9780b4915855dae407defcb22b2ade53c83ace65cf5bf50d02932d670375d3d5e68bd49d";
const char rsa1024_sha256_0[] = "ce925213ea70f28058b67a814b77c9dd931c361c8d4b17916a2a8eb8c6fb846c99302dbac501043ea7af7adb24b2530e6464fe685aa2f81051fe5df9eedcdf16ff21b3dad3553256c6c3adf52fdfee4348dd5a4f2102218940e73f7f07620189d942802471cf70201d2659ee3b43649855a646eea6fb04d0de3b489d295124b5";
const char rsa1024_sha1_94[] = "83ec8566b46eefe5e8427ad50b9db55a7ca0bdfd0a32ad0e17f82fdc65935ecc0e65b7ee2a4bea1c4031391b358a4c36b8f8757982fbfca3ab8f720b6b9862d5aef0ea1dcadf915badea8dafe028705b085e9e9bb03a34d5c8191f96e18919b84fd9c2f9fcae0d7d7213e88e5a8c63e2c4498132cf98c094182cb6655a9cdf2a";
const char rsa1031_sha256_20[] = "3f502b17b0f2d26dbe530b9aef928ce2f9494f4fbe1618c0b27afad7071788ef30bb78e7a33dfc251204b3a217008454731e3d1d9536cc7a0b114a90c6fb9065af2815890c1dd43d04a9e17867eaf4e0770f1c507ac2b310046dd5eace17edad3d2a0e8ddf213513fb7f3045e5378f72c56c1dcadf8a8e39aec278500c8a92da57";
const char rsa1024_sha512_61[] = "b158e53406d25589374ecf820b35550a44619396869b458a336b317b81dab37b71a3b990dad9f8ec73bbefe0038b828af15a1b8c23a77f2e7818e0c8a1c4ea6ac7be2c364fea1af235a7a2f95cc52cccdefa88b0276535af2fbb47097519c800b29bf992cf6a63359684bb067e1e9d38018f8e81d113806a534f1dab6d7146e5";

unsigned char signature[60000];

// A signature of a message with the parameters that are collected, and whether the key takes it back.
void Message(EVP_PKEY* key, const char* digest, bool isFixed, int n = 100) {
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  EVP_PKEY_CTX* inner = nullptr;
  const int begun = EVP_DigestSignInit_ex(context, &inner, digest, nullptr, nullptr, key, All());
  N(begun);
  N(inner != nullptr);
  const EVP_MD* given = EVP_MD_CTX_get0_md(context);
  S(given == nullptr ? "none" : EVP_MD_get0_name(given));
  End();
  // An algorithm that has refused its digest may have no key yet, and the release ends with the process when it signs.
  if (begun != 1 && !isFixed) {
    EVP_MD_CTX_free(context);
    return;
  }
  size_t size = 0;
  N(EVP_DigestSign(context, nullptr, &size, counted, n));
  N(size);
  size = 7;
  N(EVP_DigestSign(context, signature, &size, counted, n));
  N(size);
  End();
  EVP_MD_CTX_free(context);
  context = EVP_MD_CTX_new();
  N(EVP_DigestSignInit_ex(context, nullptr, digest, nullptr, nullptr, key, All()));
  size = sizeof signature;
  const int signedIt = EVP_DigestSign(context, signature, &size, counted, n);
  N(signedIt);
  if (isFixed && signedIt == 1) Octets(signature, size);
  End();
  // Once more with the same context.
  size_t again = sizeof signature - 30000;
  N(EVP_DigestSign(context, signature + 30000, &again, counted, n));
  if (isFixed) N(again);
  End();
  EVP_MD_CTX_free(context);
  if (signedIt != 1) return;
  context = EVP_MD_CTX_new();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, key, All()));
  N(EVP_DigestVerify(context, signature, size, counted, n));
  End();
  N(EVP_DigestVerify(context, signature, size, counted, n));
  End();
  EVP_MD_CTX_free(context);
  // Another message, one byte less, and another byte.
  context = EVP_MD_CTX_new();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, key, All()));
  N(EVP_DigestVerify(context, signature, size, counted + 1, n));
  End();
  EVP_MD_CTX_free(context);
  context = EVP_MD_CTX_new();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, key, All()));
  N(EVP_DigestVerify(context, signature, size - 1, counted, n));
  // What is wrong with one that has a random number in it is not always the same.
  if (!isFixed) ERR_clear_error();
  End();
  EVP_MD_CTX_free(context);
  if (!isFixed) return;
  signature[size - 9] ^= 4;
  context = EVP_MD_CTX_new();
  N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, key, All()));
  N(EVP_DigestVerify(context, signature, size, counted, n));
  End();
  EVP_MD_CTX_free(context);
}

// Whether a key takes a signature of the release.
void Taken(EVP_PKEY* key, const char* digest, const char* digits, int saltLength, bool isPss) {
  const size_t size = Read(digits, signature, sizeof signature);
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  EVP_PKEY_CTX* inner = nullptr;
  N(EVP_DigestVerifyInit_ex(context, &inner, digest, nullptr, nullptr, key, nullptr));
  if (isPss) {
    N(EVP_PKEY_CTX_set_rsa_padding(inner, RSA_PKCS1_PSS_PADDING));
    N(EVP_PKEY_CTX_set_rsa_pss_saltlen(inner, saltLength));
  }
  N(EVP_DigestVerify(context, signature, size, counted, 100));
  End();
  EVP_MD_CTX_free(context);
}

// RSA, by the digests that there are.
void RsaMessages() {
  EVP_PKEY* key = Rsa1024("RSA", pair);
  Begin();
  for (const char* digest : {"SHA256", "SHA1", "MD5", "SHA512", "SHA512-256", "SHA3-384", "MD5-SHA1", "RIPEMD160", "SM3", "BLAKE2b512", "SHAKE256", "nothing"}) Message(key, digest, true);
  Message(key, nullptr, true);
  Message(key, "", true);
  Message(key, "UNDEF", true);
  EVP_PKEY_free(key);
  key = Rsa512("RSA", pair);
  Begin();
  for (const char* digest : {"SHA256", "SHA512"}) Message(key, digest, true);
  EVP_PKEY_free(key);
  // A public key signs nothing.
  key = Rsa1024("RSA", shown);
  Begin();
  Message(key, "SHA256", true);
  EVP_PKEY_free(key);
}

// RSASSA-PSS.
void Pss() {
  EVP_PKEY* key = Rsa1024("RSA", pair);
  for (int salt : {0, 20, 94, 95, -1, -2, -3, -4}) {
    Begin();
    WithText("pad-mode", "pss");
    WithInteger("saltlen", salt);
    Message(key, "SHA256", salt == 0);
  }
  for (int salt : {0, 31, 32, 33, 94, 95, -1, -2, -3, -4, -5}) {
    Taken(key, "SHA256", rsa1024_sha256_32, salt, true);
    Taken(key, "SHA256", rsa1024_sha256_0, salt, true);
    Taken(key, "SHA1", rsa1024_sha1_94, salt, true);
    Taken(key, "SHA512", rsa1024_sha512_61, salt, true);
  }
  // Another mask, and another padding.
  Begin();
  WithText("pad-mode", "pss");
  WithText("mgf1-digest", "SHA512");
  WithInteger("saltlen", 0);
  Message(key, "SHA256", true);
  for (const char* padding : {"pkcs1", "x931", "none", "oaep", "nothing", "1", "6"}) {
    Begin();
    WithText("pad-mode", padding);
    Message(key, "SHA256", padding[0] != 'n' && padding[0] != '6');
  }
  EVP_PKEY_free(key);
  key = Rsa1031("RSA", pair);
  for (int salt : {20, -2, -3, 0}) Taken(key, "SHA256", rsa1031_sha256_20, salt, true);
  Begin();
  WithText("pad-mode", "pss");
  WithInteger("saltlen", 0);
  Message(key, "SHA256", true);
  EVP_PKEY_free(key);
}

// Keys that are only for RSASSA-PSS, with what they ask for.
void Restricted() {
  Begin();
  WithNumber("n", rsa1024_n);
  WithNumber("e", "010001");
  WithNumber("d", rsa1024_d);
  WithText("digest", "SHA256");
  WithText("mgf1-digest", "SHA256");
  WithInteger("saltlen", 20);
  EVP_PKEY* key = Made("RSA-PSS", pair);
  End();
  Begin();
  for (const char* digest : {"SHA256", "SHA1", "sha2-256"}) Message(key, digest, false);
  Message(key, nullptr, false);
  for (int salt : {19, 20, 32, -1, -2, -3}) {
    Begin();
    WithInteger("saltlen", salt);
    Message(key, "SHA256", false);
  }
  Begin();
  WithText("mgf1-digest", "SHA1");
  Message(key, "SHA256", false);
  Begin();
  WithText("pad-mode", "pkcs1");
  Message(key, "SHA256", false);
  for (int salt : {19, 20, 32, -1, -2, -3}) Taken(key, "SHA256", rsa1024_sha256_32, salt, true);
  EVP_PKEY_free(key);
  key = Rsa1024("RSA-PSS", pair);
  Begin();
  Message(key, "SHA256", false);
  Message(key, nullptr, false);
  EVP_PKEY_free(key);
}

// Signatures of digests: each padding, and each size.
void Digests() {
  EVP_PKEY* key = Rsa1024("RSA", pair);
  static unsigned char back[300];
  for (int padding : {RSA_PKCS1_PADDING, RSA_NO_PADDING, RSA_PKCS1_OAEP_PADDING, RSA_X931_PADDING, RSA_PKCS1_PSS_PADDING, 9}) {
    for (const char* digest : {"none", "sha256", "sha1", "md5-sha1", "shake256"}) {
      for (int n : {0, 20, 32, 36, 117, 118, 128}) {
        if (n != 32 && digest[0] == 's' && digest[3] != '1') continue;
        if (n != 20 && digest[3] == '1') continue;
        EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
        N(EVP_PKEY_sign_init(context));
        N(EVP_PKEY_CTX_set_rsa_padding(context, padding));
        if (digest[0] != 'n') N(EVP_PKEY_CTX_set_signature_md(context, EVP_get_digestbyname(digest)));
        if (padding == RSA_PKCS1_PSS_PADDING) N(EVP_PKEY_CTX_set_rsa_pss_saltlen(context, 0));
        End();
        size_t size = 0;
        N(EVP_PKEY_sign(context, nullptr, &size, counted, n));
        N(size);
        size = 100;
        N(EVP_PKEY_sign(context, signature, &size, counted, n));
        size = sizeof signature;
        const int signedIt = EVP_PKEY_sign(context, signature, &size, counted, n);
        N(signedIt);
        if (signedIt == 1) Octets(signature, size);
        End();
        N(EVP_PKEY_verify(context, signature, size, counted, n));
        EVP_PKEY_CTX_free(context);
        End();
        if (signedIt != 1) continue;
        context = EVP_PKEY_CTX_new(key, nullptr);
        N(EVP_PKEY_verify_init(context));
        N(EVP_PKEY_CTX_set_rsa_padding(context, padding));
        if (digest[0] != 'n') N(EVP_PKEY_CTX_set_signature_md(context, EVP_get_digestbyname(digest)));
        N(EVP_PKEY_verify(context, signature, size, counted, n));
        N(EVP_PKEY_verify(context, signature, size, counted + 1, n));
        N(EVP_PKEY_verify(context, signature, size - 1, counted, n));
        EVP_PKEY_CTX_free(context);
        End();
        context = EVP_PKEY_CTX_new(key, nullptr);
        N(EVP_PKEY_verify_recover_init(context));
        N(EVP_PKEY_CTX_set_rsa_padding(context, padding));
        if (digest[0] != 'n') N(EVP_PKEY_CTX_set_signature_md(context, EVP_get_digestbyname(digest)));
        size_t found = 0;
        N(EVP_PKEY_verify_recover(context, nullptr, &found, signature, size));
        N(found);
        found = sizeof back;
        const int recovered = EVP_PKEY_verify_recover(context, back, &found, signature, size);
        N(recovered);
        if (recovered == 1) Octets(back, found);
        signature[3] ^= 1;
        found = sizeof back;
        N(EVP_PKEY_verify_recover(context, back, &found, signature, size));
        EVP_PKEY_CTX_free(context);
        End();
      }
    }
  }
  EVP_PKEY_free(key);
}

// A context that isn't ready, one for something else, and no context.
void Wrong() {
  EVP_PKEY* keys[4];
  keys[0] = Rsa512("RSA", pair);
  keys[1] = CurveKey("prime256v1", p256_pub, p256_d, pair);
  keys[2] = RawKey("ED25519", ed255191_d, ed255191_x);
  keys[3] = RawKey("X25519", x255191_d, x255191_x);
  size_t size = sizeof signature;
  for (EVP_PKEY* key : keys) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
    N(EVP_PKEY_sign(context, signature, &size, counted, 32));
    N(EVP_PKEY_verify(context, signature, 64, counted, 32));
    N(EVP_PKEY_verify_recover(context, signature, &size, counted, 32));
    End();
    N(EVP_PKEY_verify_recover_init(context));
    End();
    N(EVP_PKEY_sign_init(context));
    End();
    N(EVP_PKEY_verify(context, signature, 64, counted, 32));
    End();
    N(EVP_PKEY_verify_init(context));
    N(EVP_PKEY_sign(context, signature, &size, counted, 32));
    End();
    EVP_PKEY_CTX_free(context);
    Begin();
    Message(key, "SHA256", false);
    Message(key, nullptr, false);
  }
  for (EVP_PKEY* key : keys) EVP_PKEY_free(key);
  N(EVP_PKEY_sign_init(nullptr));
  End();
  N(EVP_PKEY_sign(nullptr, signature, &size, counted, 32));
  N(EVP_PKEY_verify(nullptr, signature, 64, counted, 32));
  N(EVP_PKEY_verify_recover(nullptr, signature, &size, counted, 32));
  End();
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, "RSA", nullptr);
  N(EVP_PKEY_sign_init(context));
  End();
  EVP_PKEY_CTX_free(context);
  EVP_MD_CTX* hashing = EVP_MD_CTX_new();
  N(EVP_DigestSignInit(hashing, nullptr, EVP_sha256(), nullptr, nullptr));
  End();
  N(EVP_DigestSign(hashing, signature, &size, counted, 32));
  N(EVP_DigestVerify(hashing, signature, 64, counted, 32));
  N(EVP_DigestSignFinal(hashing, signature, &size));
  End();
  EVP_MD_CTX_free(hashing);
}

// A context step by step: more behind the end, a second beginning without a key, and a copy on its way.
void Steps() {
  EVP_PKEY* key = Rsa512("RSA", pair);
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  size_t size = sizeof signature;
  N(EVP_DigestSignInit(context, nullptr, EVP_sha1(), nullptr, key));
  N(EVP_DigestSignUpdate(context, counted, 50));
  EVP_MD_CTX* copy = EVP_MD_CTX_new();
  N(EVP_MD_CTX_copy(copy, context));
  N(EVP_DigestSignUpdate(context, counted + 50, 50));
  N(EVP_DigestSignFinal(context, nullptr, &size));
  N(size);
  N(EVP_DigestSignFinal(context, signature, &size));
  Octets(signature, size);
  End();
  N(EVP_DigestSignUpdate(copy, counted + 50, 20));
  N(EVP_DigestSignFinal(copy, signature, &size));
  Octets(signature, size);
  End();
  N(EVP_DigestSignUpdate(context, counted, 9));
  End();
  size = sizeof signature;
  N(EVP_DigestSignFinal(context, signature, &size));
  if (size == 64) Octets(signature, size);
  End();
  for (const EVP_MD* digest : {EVP_sha1(), static_cast<const EVP_MD*>(nullptr), EVP_sha256()}) {
    N(EVP_DigestSignInit(context, nullptr, digest, nullptr, nullptr));
    N(EVP_DigestSignUpdate(context, counted, 100));
    size = sizeof signature;
    const int signedIt = EVP_DigestSignFinal(context, signature, &size);
    N(signedIt);
    if (signedIt == 1) Octets(signature, size);
    End();
  }
  // The functions for digests go on with the signature.
  N(EVP_DigestInit_ex(context, EVP_sha1(), nullptr));
  N(EVP_DigestUpdate(context, counted, 0));
  N(EVP_DigestUpdate(context, counted, 100));
  size = sizeof signature;
  N(EVP_DigestSignFinal(context, signature, &size));
  Octets(signature, size);
  N(EVP_DigestInit_ex(context, nullptr, nullptr));
  N(EVP_DigestUpdate(context, counted, 9));
  N(EVP_DigestSignFinal(context, signature, &size));
  Octets(signature, size);
  End();
  // The same context for the other half of the work.
  N(EVP_DigestVerifyInit(context, nullptr, EVP_sha256(), nullptr, nullptr));
  N(EVP_DigestVerify(context, signature, 64, counted, 100));
  End();
  N(EVP_DigestInit_ex(context, EVP_sha1(), nullptr));
  N(EVP_DigestUpdate(context, counted, 4));
  N(EVP_DigestVerify(context, signature, 64, counted + 4, 5));
  End();
  N(EVP_DigestVerifyInit(context, nullptr, EVP_sha256(), nullptr, key));
  N(EVP_DigestVerify(context, signature, 64, counted, 99));
  End();
  EVP_MD_CTX_free(copy);
  EVP_MD_CTX_free(context);
  EVP_PKEY_free(key);
}

}  // namespace

void calls() {
  Count();
  RsaMessages();
  Pss();
  Restricted();
  Digests();
  Wrong();
  Steps();
}
