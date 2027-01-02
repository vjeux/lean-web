// Key derivations: HKDF, PBKDF2, scrypt and Argon2, with every setting.
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/params.h>
#include <openssl/thread.h>

#include "said.h"

namespace {

unsigned char text[800];
unsigned char large[40000];

struct Words {
  OSSL_PARAM all[14];
  uint64_t sizes[14];
  uint32_t numbers[14];
  int count = 0;

  void Text(const char* name, const char* own) { all[count++] = OSSL_PARAM_construct_utf8_string(name, const_cast<char*>(own), 0); }
  void Octets(const char* name, const unsigned char* own, size_t n) { all[count++] = OSSL_PARAM_construct_octet_string(name, const_cast<unsigned char*>(own), n); }
  void Large(const char* name, uint64_t n) {
    sizes[count] = n;
    all[count] = OSSL_PARAM_construct_uint64(name, &sizes[count]);
    count++;
  }
  void Number(const char* name, uint32_t n) {
    numbers[count] = n;
    all[count] = OSSL_PARAM_construct_uint32(name, &numbers[count]);
    count++;
  }
  const OSSL_PARAM* End() {
    all[count] = OSSL_PARAM_construct_end();
    return all;
  }
};

struct Derivation {
  EVP_KDF_CTX* own;
  explicit Derivation(const char* name, OSSL_LIB_CTX* library = nullptr) { own = EVP_KDF_CTX_new(EVP_KDF_fetch(library, name, nullptr)); }
  void Derive(Words* words, size_t n, bool hasPlace = true) {
    unsigned char out[300];
    const int done = EVP_KDF_derive(own, hasPlace ? out : nullptr, n, words == nullptr ? nullptr : words->End());
    N(done);
    if (done == 1 && hasPlace) Bytes(out, n);
  }
  ~Derivation() { EVP_KDF_CTX_free(own); }
};

void Hkdf() {
  S("HKDF");
  for (const char* digest : {"sha1", "SHA256", "sha3-512", "blake2s256", "shake128", "null", "nope", "md5-sha1"}) {
    for (const char* mode : {"extract_and_expand", "EXTRACT_ONLY", "EXPAND_ONLY", "other"}) {
      for (size_t n : {20, 32, 64, 100}) {
        Derivation own("HKDF");
        Words words;
        words.Text("digest", digest);
        words.Text("mode", mode);
        words.Octets("key", text, 32);
        words.Octets("salt", text + 50, 7);
        words.Octets("info", text + 60, 9);
        own.Derive(&words, n);
        // All of it stays, and a second one goes on from there.
        own.Derive(nullptr, n);
      }
      End();
    }
  }
  for (int step = 0; step < 16; step++) {
    Derivation own("HKDF");
    Words words;
    if (step != 1) words.Text("digest", "sha256");
    if (step == 2) words.Number("mode", 2);
    if (step == 3) words.Number("mode", 3);
    if (step == 4) words.Octets("mode", text, 4);
    if (step != 5) words.Octets("key", text, step == 6 ? 0 : 20);
    if (step == 7) words.Octets("salt", text, 0);
    if (step == 8) words.Octets("salt", nullptr, 0);
    if (step == 9) words.Text("salt", "abc");
    if (step == 10) {
      words.Octets("info", text, 3);
      words.Octets("info", nullptr, 0);
      words.Octets("info", text + 5, 4);
    }
    if (step == 11) words.Octets("info", large, 32768);
    if (step == 12) words.Octets("info", large, 32769);
    if (step == 13) words.Text("info", "abc");
    if (step == 14) words.Octets("digest", text, 3);
    own.Derive(&words, 33);
    own.Derive(nullptr, 0);
    own.Derive(nullptr, 255 * 32 + 1, false);
    own.Derive(nullptr, 32, false);
    End();
  }
}

void Pbkdf2() {
  S("PBKDF2");
  for (const char* digest : {"sha1", "SHA256", "sha3-256", "sm3", "shake256", "null", "nope"}) {
    for (uint64_t rounds : {1, 2, 5}) {
      Derivation own("PBKDF2");
      Words words;
      words.Text("digest", digest);
      words.Octets("pass", text, 11);
      words.Octets("salt", text + 50, 9);
      words.Large("iter", rounds);
      own.Derive(&words, 50);
      own.Derive(nullptr, 7);
    }
    End();
  }
  for (int step = 0; step < 18; step++) {
    Derivation own("PBKDF2");
    Words words;
    const bool isStrict = step >= 10;
    if (isStrict) words.Number("pkcs5", 0);
    if (step != 1) words.Octets("pass", step == 2 ? nullptr : text, step == 2 || step == 3 ? 0 : 5);
    if (step == 4) words.Text("salt", "abc");
    if (step == 5) words.Octets("salt", nullptr, 0);
    if (step == 6) words.Octets("salt", nullptr, 3);
    if (step > 6) words.Octets("salt", text + 9, step == 11 ? 15 : 16);
    if (step == 8) words.Number("iter", 0);
    if (step == 9) words.Number("pkcs5", 1);
    if (step == 12) words.Number("iter", 999);
    if (step == 13) words.Number("iter", 1000);
    if (step != 8 && step < 12) words.Number("iter", isStrict ? 1001 : 3);
    if (step == 14) words.Number("iter", 1002);
    if (step == 15) words.Text("iter", "5");
    if (step == 16) words.Number("iter", 1003);
    own.Derive(&words, step == 14 ? 13 : step == 16 ? 14 : 16);
    if (step != 17) own.Derive(nullptr, 0);
    End();
  }
}

void Scrypt() {
  S("SCRYPT");
  const uint64_t all[][4] = {{2, 1, 1, 1 << 20}, {16, 1, 1, 1 << 20}, {16, 8, 2, 1 << 20}, {64, 2, 3, 1 << 20}, {1, 1, 1, 1 << 20}, {0, 1, 1, 1 << 20}, {3, 1, 1, 1 << 20}, {2, 0, 1, 1 << 20}, {2, 1, 0, 1 << 20}, {2, 1, 1, 0}, {16, 1, 1, 2431}, {16, 1, 1, 2432},
                             {65536, 1, 1, ~0ULL}, {32768, 1, 1, 1 << 20}, {2, 1 << 30, 1, ~0ULL}, {2, 1, 1 << 30, ~0ULL}, {2, (1 << 30) - 1, 1, ~0ULL}, {2, 1, 16777215, ~0ULL}, {2, 1, 16777216, ~0ULL}, {1ULL << 63, 4, 1, ~0ULL}, {1ULL << 50, 8, 1, ~0ULL},
                             {1ULL << 50, 1 << 20, 1, ~0ULL}};
  for (const auto& one : all) {
    Derivation own("SCRYPT");
    Words words;
    words.Octets("pass", text, 11);
    words.Octets("salt", text + 50, 9);
    words.Large("n", one[0]);
    words.Large("r", one[1]);
    words.Large("p", one[2]);
    words.Large("maxmem_bytes", one[3]);
    own.Derive(&words, 40, false);
    if (one[0] < 100 && one[1] < 10 && one[2] < 10) own.Derive(&words, 40);
    End();
  }
  for (int step = 0; step < 10; step++) {
    Derivation own("SCRYPT");
    Words words;
    if (step != 1) words.Octets("pass", text, step == 2 ? 0 : 5);
    if (step != 3) words.Octets("salt", step == 4 ? nullptr : text, step == 4 ? 0 : 3);
    if (step == 5) words.Text("pass", "abc");
    if (step == 6) words.Text("properties", "provider=other");
    if (step == 7) words.Number("properties", 1);
    if (step == 8) words.Text("properties", "provider=default");
    if (step != 9) words.Number("n", 4);
    words.Number("r", 1);
    own.Derive(&words, 20, step != 9);
    own.Derive(nullptr, 0, step != 9);
    own.Derive(nullptr, 65, step != 9);
    End();
  }
}

void Argon2() {
  for (const char* name : {"ARGON2D", "argon2i", "ARGON2ID"}) {
    S(name);
    const uint32_t all[][4] = {{1, 8, 1, 4}, {3, 32, 1, 64}, {2, 40, 2, 65}, {1, 71, 4, 128}, {3, 33, 4, 12}};
    for (const auto& one : all) {
      Derivation own(name);
      Words words;
      words.Octets("pass", text, 11);
      words.Octets("salt", text + 50, 8);
      words.Number("iter", one[0]);
      words.Number("memcost", one[1]);
      words.Number("lanes", one[2]);
      if (one[3] == 64 || one[3] == 12) {
        words.Octets("secret", text + 3, 8);
        words.Octets("ad", text + 4, 12);
      }
      own.Derive(&words, one[3]);
      own.Derive(nullptr, one[3]);
      End();
    }
  }
  OSSL_LIB_CTX* library = OSSL_LIB_CTX_new();
  N(OSSL_set_max_threads(library, 3));
  for (int step = 0; step < 32; step++) {
    Derivation own("ARGON2ID", step >= 24 ? library : nullptr);
    Words words;
    if (step != 1) words.Octets("pass", text, step == 2 ? 0 : 5);
    if (step == 3) words.Octets("pass", nullptr, 0);
    if (step != 4) words.Octets("salt", text, step == 5 ? 7 : 16);
    if (step == 6) words.Text("salt", "0123456789");
    if (step == 7) words.Number("iter", 0);
    if (step == 8) words.Number("memcost", 7);
    if (step == 9) words.Number("lanes", 0);
    if (step == 10) words.Number("lanes", 0x1000000);
    if (step == 11) words.Number("lanes", 2);
    if (step == 12) words.Number("threads", 0);
    if (step == 13) words.Number("threads", 0x1000000);
    if (step == 14) words.Number("threads", 2);
    if (step == 15) words.Number("size", 3);
    if (step == 16) words.Number("size", 30);
    if (step == 17) words.Number("size", 32);
    if (step == 18) words.Number("version", 0x13);
    if (step == 19) words.Number("version", 0x12);
    if (step == 20) words.Number("early_clean", 1);
    if (step == 20) words.Octets("secret", text + 9, 4);
    if (step == 21) words.Text("properties", "provider=other");
    if (step == 22) words.Number("properties", 1);
    if (step == 23) words.Large("iter", 1ULL << 40);
    if (step >= 24) {
      words.Number("threads", step - 23);
      words.Number("lanes", step < 27 ? 3 : 8);
      words.Number("memcost", 64);
    }
    own.Derive(&words, 32);
    own.Derive(nullptr, 32);
    own.Derive(nullptr, 3);
    End();
  }
  OSSL_LIB_CTX_free(library);
  N(OSSL_set_max_threads(nullptr, 0));
  End();
}

}  // namespace

void calls() {
  for (int i = 0; i < 800; i++) text[i] = static_cast<unsigned char>(i * 7 + i / 256);
  for (const char* name : {"hkdf", "HKDF", "scrypt", "id-scrypt", "PBKDF2", "1.2.840.113549.1.5.12", "argon2id", "nope", "sha256"}) {
    EVP_KDF* own = EVP_KDF_fetch(nullptr, name, nullptr);
    S(name);
    N(own == nullptr);
    EVP_KDF_free(own);
  }
  N(EVP_KDF_CTX_new(nullptr) == nullptr);
  EVP_KDF_CTX_free(nullptr);
  N(EVP_KDF_derive(nullptr, text, 1, nullptr));
  End();
  Hkdf();
  Pbkdf2();
  Scrypt();
  Argon2();
}
