// Message authentication codes: what each says of itself, each with every digest or cipher, in pieces, with every setting, and in any order of calls.
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/params.h>

#include "said.h"

namespace {

// The bytes 0, 7, 14, …
unsigned char text[800];

// An array of parameters under way.
struct Words {
  OSSL_PARAM all[10];
  size_t sizes[10];
  int numbers[10];
  int count = 0;

  void Text(const char* name, const char* own) { all[count++] = OSSL_PARAM_construct_utf8_string(name, const_cast<char*>(own), 0); }
  void Octets(const char* name, const unsigned char* own, size_t n) { all[count++] = OSSL_PARAM_construct_octet_string(name, const_cast<unsigned char*>(own), n); }
  void Size(const char* name, size_t n) {
    sizes[count] = n;
    all[count] = OSSL_PARAM_construct_size_t(name, &sizes[count]);
    count++;
  }
  void Number(const char* name, int n) {
    numbers[count] = n;
    all[count] = OSSL_PARAM_construct_int(name, &numbers[count]);
    count++;
  }
  const OSSL_PARAM* End() {
    all[count] = OSSL_PARAM_construct_end();
    return all;
  }
};

void AddName(const char* name, void*) { printf("|%s", name); }

void Lists() {
  EVP_MAC_do_all_provided(
      nullptr,
      [](EVP_MAC* own, void*) {
        S(EVP_MAC_get0_name(own));
        N(EVP_MAC_get0_provider(own) == nullptr);
        N(EVP_MAC_names_do_all(own, AddName, nullptr));
        EVP_MAC_CTX* context = EVP_MAC_CTX_new(own);
        N(EVP_MAC_CTX_get_mac_size(context));
        for (const OSSL_PARAM* p = EVP_MAC_CTX_settable_params(context); p->key != nullptr; p++) {
          S(p->key);
          N(p->data_type);
          N(p->data_size);
        }
        N(EVP_MAC_CTX_settable_params(context) == EVP_MAC_CTX_settable_params(context));
        EVP_MAC_CTX_free(context);
        End();
      },
      nullptr);
  for (const char* name : {"hmac", "HMAC", "cmac", "gmac", "1.0.9797.3.4", "blake2bmac", "KMAC128", "kmac-256", "2.16.840.1.101.3.4.2.19", "siphash", "Poly1305", "sha256", "nope", ""}) {
    EVP_MAC* own = EVP_MAC_fetch(nullptr, name, nullptr);
    S(name);
    S(own == nullptr ? nullptr : EVP_MAC_get0_name(own));
    for (const char* other : {"HMAC", "cmac", "kmac-128", "SHA256", "nobody"}) N(EVP_MAC_is_a(own, other));
    EVP_MAC_free(own);
    End();
  }
  N(EVP_MAC_fetch(nullptr, "HMAC", "provider=default") == EVP_MAC_fetch(nullptr, "hmac", nullptr));
  N(EVP_MAC_fetch(nullptr, "HMAC", "provider=other") == nullptr);
  EVP_MAC_CTX_free(nullptr);
  EVP_MAC_free(nullptr);
  End();
}

struct Code {
  EVP_MAC_CTX* own;
  explicit Code(const char* name) { own = EVP_MAC_CTX_new(EVP_MAC_fetch(nullptr, name, nullptr)); }
  explicit Code(EVP_MAC_CTX* other) { own = other; }
  int Begin(const unsigned char* key, size_t n, Words* words) {
    const int done = EVP_MAC_init(own, key, n, words == nullptr ? nullptr : words->End());
    N(done);
    return done;
  }
  void Update(int from, size_t n) { N(EVP_MAC_update(own, text + from, n)); }
  void Final(size_t room = 200) {
    // BLAKE2 writes nothing when nobody has begun, and says that it has.
    unsigned char out[200];
    memset(out, 0, sizeof out);
    size_t n = 77;
    const size_t size = EVP_MAC_CTX_get_mac_size(own);
    N(size);
    const int done = EVP_MAC_final(own, out, &n, room);
    N(done);
    if (done == 1) {
      N(n);
      Bytes(out, n);
    }
  }
  ~Code() { EVP_MAC_CTX_free(own); }
};

// The same message at once, in pieces, and in a copy.
void Message(Code* code, const unsigned char* key, size_t n, Words* words, size_t length) {
  if (code->Begin(key, n, words) == 1) {
    code->Update(3, length);
    code->Final();
    code->Begin(key, n, nullptr);
    code->Update(3, length / 3);
    EVP_MAC_CTX* other = EVP_MAC_CTX_dup(code->own);
    N(other == nullptr);
    if (other != nullptr) {
      Code copy(other);
      copy.Update(3 + length / 3, length - length / 3);
      copy.Final();
    }
  }
  End();
}

void WithDigests() {
  EVP_MD_do_all_provided(
      nullptr,
      [](EVP_MD* own, void*) {
        const char* name = EVP_MD_get0_name(own);
        S(name);
        for (size_t n : {0, 3, 64, 65, 136, 200}) {
          Code code("HMAC");
          Words words;
          words.Text("digest", name);
          Message(&code, text, n, &words, 90 + n);
        }
      },
      nullptr);
  S("digests by other names");
  for (const char* name : {"sha256", "RSA-SHA256", "dss1", "2.16.840.1.101.3.4.2.1", "nope", ""}) {
    Code code("HMAC");
    Words words;
    words.Text("digest", name);
    S(name);
    Message(&code, text, 5, &words, 40);
  }
}

void WithCiphers() {
  EVP_CIPHER_do_all_provided(
      nullptr,
      [](EVP_CIPHER* own, void*) {
        const char* name = EVP_CIPHER_get0_name(own);
        if ((EVP_CIPHER_get_flags(own) & EVP_CIPH_FLAG_TLS1_1_MULTIBLOCK) != 0) return;
        S(name);
        const size_t n = EVP_CIPHER_get_key_length(own);
        const int mode = EVP_CIPHER_get_mode(own);
        for (const char* code : {"CMAC", "GMAC"}) {
          for (size_t length : {0, 5, 16, 24, 32, 100}) {
            if (length > 5 && mode != EVP_CIPH_CBC_MODE && mode != EVP_CIPH_GCM_MODE) continue;
            Code own(code);
            Words words;
            words.Text("cipher", name);
            if (strcmp(code, "GMAC") == 0) words.Octets("iv", text + 9, 12);
            Message(&own, text, n, &words, length);
          }
        }
      },
      nullptr);
}

// The settings of each, one by one, and what a wrong one does.
void Settings() {
  S("HMAC");
  for (int step = 0; step < 9; step++) {
    Code code("HMAC");
    Words words;
    if (step == 1) words.Octets("key", text, 7);
    if (step == 2) words.Text("digest", "SHAKE128");
    if (step == 3) words.Number("digest", 1);
    if (step == 4) words.Text("key", "abc");
    if (step == 5) words.Text("properties", "provider=other");
    if (step == 6) words.Number("properties", 1);
    if (step == 7) words.Size("tls-data-size", 0);
    if (step >= 5) words.Text("digest", "sha1");
    if (step == 8) words.Octets("key", nullptr, 0);
    N(EVP_MAC_CTX_set_params(code.own, words.End()));
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 3);
    code.Final();
    code.Begin(text, 4, nullptr);
    code.Update(0, 3);
    code.Final();
    End();
  }
  {
    // A digest that somebody changes, with and without a key, and the end twice.
    Code code("HMAC");
    Words first;
    Words second;
    Words third;
    first.Text("digest", "md5");
    second.Text("digest", "sha1");
    third.Text("digest", "shake256");
    code.Begin(text, 9, &first);
    code.Begin(nullptr, 0, &second);
    code.Update(0, 30);
    code.Final();
    code.Final();
    code.Update(0, 1);
    code.Update(0, 0);
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 30);
    code.Final();
    code.Final(3);
    End();
    code.Begin(text, 9, &third);
    code.Update(0, 30);
    size_t size = 0;
    N(EVP_MAC_final(code.own, nullptr, &size, 0));
    N(size);
    N(EVP_MAC_final(code.own, nullptr, nullptr, 0));
    code.Begin(text, 9, &first);
    N(EVP_MAC_final(code.own, nullptr, &size, 0));
    N(size);
    code.Final(15);
    code.Final(16);
    End();
  }
  S("CMAC");
  for (int step = 0; step < 8; step++) {
    Code code("CMAC");
    Words words;
    if (step != 1) words.Text("cipher", step == 2 ? "aes-128-ecb" : step == 3 ? "nope" : step == 4 ? "aes-256-cbc" : step == 7 ? "aes-128-cbc-cts" : "AES-128-CBC");
    if (step == 5) words.Octets("key", text, 16);
    if (step == 6) words.Text("key", "0123456789abcdef");
    N(EVP_MAC_CTX_get_mac_size(code.own));
    N(EVP_MAC_CTX_dup(code.own) == nullptr);
    N(EVP_MAC_CTX_set_params(code.own, words.End()));
    N(EVP_MAC_CTX_get_mac_size(code.own));
    code.Update(0, 3);
    code.Final();
    code.Begin(nullptr, 0, nullptr);
    // A cipher that isn't CBC is refused, and a key would take it all the same.
    if (step == 2) {
      End();
      continue;
    }
    code.Begin(text, 16, nullptr);
    code.Update(0, 20);
    code.Final();
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 21);
    code.Final();
    code.Begin(text + 1, 16, nullptr);
    code.Begin(text + 1, 15, nullptr);
    code.Update(0, 21);
    End();
  }
  S("GMAC");
  for (int step = 0; step < 9; step++) {
    Code code("GMAC");
    Words words;
    if (step != 1) words.Text("cipher", step == 2 ? "aes-128-cbc" : step == 3 ? "nope" : step == 4 ? "aes-256-gcm" : "AES-128-GCM");
    if (step == 5) words.Octets("key", text, 16);
    if (step == 6) words.Octets("key", text, 15);
    if (step == 7) words.Octets("iv", text, 0);
    if (step == 8) words.Octets("iv", text, 128);
    N(EVP_MAC_CTX_dup(code.own) == nullptr);
    N(EVP_MAC_CTX_set_params(code.own, words.End()));
    code.Update(0, 0);
    code.Update(0, 3);
    code.Begin(nullptr, 0, nullptr);
    code.Begin(text, 16, nullptr);
    Words vector;
    vector.Octets("iv", text + 40, 13);
    code.Begin(nullptr, 0, &vector);
    code.Update(0, 20);
    code.Final();
    code.Final();
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 20);
    code.Begin(nullptr, 0, &vector);
    code.Update(0, 20);
    code.Final();
    End();
  }
  for (const char* name : {"KMAC-128", "KMAC-256"}) {
    S(name);
    for (size_t key : {0, 3, 4, 5, 200, 512, 513}) {
      for (int step = 0; step < 9; step++) {
        Code code(name);
        Words words;
        if (step == 1) words.Size("size", 0);
        if (step == 2) words.Size("size", 7);
        if (step == 3) words.Size("size", 200);
        if (step == 4) words.Size("size", 2097152);
        if (step == 5) words.Number("xof", 1);
        if (step == 6) words.Octets("custom", text, 0);
        if (step == 7) words.Octets("custom", text, 512);
        if (step == 8) words.Octets("custom", text, 513);
        if (step > 0 && key != 4) continue;
        Message(&code, text, key, &words, 300);
      }
    }
    Code code(name);
    code.Update(0, 3);
    code.Update(0, 0);
    code.Final();
    code.Begin(nullptr, 0, nullptr);
    Words words;
    words.Octets("key", text, 40);
    words.Number("xof", -5);
    words.Octets("custom", nullptr, 3);
    code.Begin(nullptr, 0, &words);
    code.Update(0, 5);
    Words later;
    later.Size("size", 9);
    later.Number("xof", 0);
    N(EVP_MAC_CTX_set_params(code.own, later.End()));
    code.Final();
    code.Final();
    code.Update(0, 5);
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 5);
    code.Final();
    Words wrong;
    wrong.Text("xof", "1");
    N(EVP_MAC_CTX_set_params(code.own, wrong.End()));
    Words large;
    large.Size("xof", 1ULL << 40);
    N(EVP_MAC_CTX_set_params(code.own, large.End()));
    End();
  }
  for (const char* name : {"BLAKE2BMAC", "BLAKE2SMAC"}) {
    S(name);
    for (size_t key : {0, 1, 32, 33, 64, 65}) {
      for (int step = 0; step < 12; step++) {
        Code code(name);
        Words words;
        if (step == 1) words.Size("size", 0);
        if (step == 2) words.Size("size", 1);
        if (step == 3) words.Size("size", 20);
        if (step == 4) words.Size("size", 32);
        if (step == 5) words.Size("size", 65);
        if (step == 6) words.Octets("custom", text, 8);
        if (step == 7) words.Octets("salt", text, 5);
        if (step == 8) words.Octets("salt", text, 16);
        if (step == 9) words.Octets("salt", text, 17);
        if (step == 10) words.Octets("custom", text, 17);
        if (step == 11) words.Text("size", "1");
        if (step > 0 && key != 1) continue;
        Message(&code, text, key, &words, 300);
      }
    }
    Code code(name);
    code.Update(0, 3);
    code.Begin(nullptr, 0, nullptr);
    Words words;
    words.Octets("key", text, 20);
    words.Octets("custom", text, 3);
    words.Octets("salt", text, 2);
    code.Begin(nullptr, 0, &words);
    code.Update(0, 5);
    Words later;
    later.Octets("key", text, 21);
    later.Octets("custom", text, 0);
    N(EVP_MAC_CTX_set_params(code.own, later.End()));
    code.Update(5, 140);
    code.Final();
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 140);
    code.Final();
    End();
  }
  S("POLY1305");
  for (size_t key : {0, 31, 32, 33}) {
    for (size_t length : {0, 1, 15, 16, 17, 64, 200}) {
      Code code("POLY1305");
      Message(&code, text, key, nullptr, length);
    }
  }
  {
    Code code("POLY1305");
    code.Update(0, 0);
    code.Begin(nullptr, 0, nullptr);
    code.Final();
    Words words;
    words.Octets("key", text, 32);
    code.Begin(nullptr, 0, &words);
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 10);
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 10);
    code.Final();
    code.Begin(nullptr, 0, nullptr);
    End();
  }
  S("SIPHASH");
  for (size_t key : {0, 15, 16, 17}) {
    for (int step = 0; step < 8; step++) {
      Code code("SIPHASH");
      Words words;
      if (step == 1) words.Size("size", 8);
      if (step == 2) words.Size("size", 16);
      if (step == 3) words.Size("size", 0);
      if (step == 4) words.Size("size", 12);
      if (step == 5) words.Number("c-rounds", 4);
      if (step == 6) words.Number("d-rounds", 1);
      if (step == 7) words.Number("c-rounds", -4);
      Message(&code, text, key, &words, 7 * step);
    }
  }
  {
    Code code("SIPHASH");
    code.Update(0, 3);
    code.Final();
    code.Begin(nullptr, 0, nullptr);
    code.Update(0, 3);
    code.Final();
    Words size;
    size.Size("size", 8);
    N(EVP_MAC_CTX_set_params(code.own, size.End()));
    code.Final();
    Words words;
    words.Octets("key", text, 16);
    code.Begin(nullptr, 0, &words);
    code.Update(0, 11);
    code.Final();
    code.Final();
    code.Update(11, 4);
    code.Final();
    Words longer;
    longer.Size("size", 16);
    code.Begin(nullptr, 0, &longer);
    code.Update(0, 15);
    code.Final();
    End();
  }
}

unsigned long long state = 1;
int Random(int n) {
  state = state * 6364136223846793005ULL + 1442695040888963407ULL;
  return static_cast<int>((state >> 33) % n);
}

// Any order of calls, but for a message that goes on behind its end, where the library doesn't look.
void AnyOrder(const char* name, const char* parameter, const char* algorithm, int rounds) {
  const bool needsBeginning = strcmp(name, "CMAC") == 0 || strcmp(name, "POLY1305") == 0;
  for (int round = 0; round < rounds; round++) {
    S(name);
    Code code(name);
    bool hasEnded = false;
    for (int i = 0; i < 14; i++) {
      const int what = Random(8);
      printf(" /%d", what);
      switch (what) {
        case 0:
        case 1: {
          Words words;
          if (parameter != nullptr) words.Text(parameter, algorithm);
          // Without a vector GMAC makes a random one.
          if (Random(2) == 0 || strcmp(name, "GMAC") == 0) words.Octets("iv", text + Random(50), 12);
          if (code.Begin(text + Random(50), Random(5) == 0 ? 31 : strcmp(name, "POLY1305") == 0 ? 32 : 16, &words) == 1) hasEnded = false;
          break;
        }
        case 2:
          if (code.Begin(nullptr, 0, nullptr) == 1) hasEnded = false;
          break;
        case 3:
          if (!needsBeginning || !hasEnded) code.Final();
          hasEnded = true;
          break;
        case 4: {
          EVP_MAC_CTX* other = EVP_MAC_CTX_dup(code.own);
          N(other == nullptr);
          EVP_MAC_CTX_free(other);
          break;
        }
        default:
          if (!needsBeginning || !hasEnded) code.Update(Random(40), Random(40));
      }
      End();
    }
  }
}

}  // namespace

void calls() {
  for (int i = 0; i < 800; i++) text[i] = static_cast<unsigned char>(i * 7 + i / 256);
  Lists();
  WithDigests();
  WithCiphers();
  Settings();
  AnyOrder("HMAC", "digest", "sha256", 12);
  AnyOrder("CMAC", "cipher", "des-ede3-cbc", 2);
  AnyOrder("CMAC", "cipher", "aes-128-cbc", 12);
  AnyOrder("GMAC", "cipher", "aes-128-gcm", 12);
  AnyOrder("KMAC-256", nullptr, nullptr, 8);
  AnyOrder("BLAKE2SMAC", nullptr, nullptr, 8);
  AnyOrder("POLY1305", nullptr, nullptr, 8);
  AnyOrder("SIPHASH", nullptr, nullptr, 8);
}
