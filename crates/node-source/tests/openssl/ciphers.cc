// Ciphers: what each says of itself, a text in pieces there and back, what a context does in the orders that the page has and in any other, and which settings it takes.
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>
#include <openssl/rand.h>

#include "said.h"

namespace {

// The bytes 0, 1, 2, …
unsigned char text[600];

void AddName(const char* name, void*) { printf("|%s", name); }

void About(const EVP_CIPHER* own) {
  S(EVP_CIPHER_get0_name(own));
  N(EVP_CIPHER_get_nid(own));
  N(EVP_CIPHER_get_block_size(own));
  N(EVP_CIPHER_get_key_length(own));
  N(EVP_CIPHER_get_iv_length(own));
  N(EVP_CIPHER_get_flags(own));
  N(EVP_CIPHER_get_mode(own));
  N(EVP_CIPHER_get0_provider(own) == nullptr);
  N(EVP_CIPHER_names_do_all(own, AddName, nullptr));
}

// What goes over all ciphers, and which a name leads to.
void Lists() {
  S("sorted");
  EVP_CIPHER_do_all_sorted(
      [](const EVP_CIPHER* own, const char* from, const char* to, void*) {
        S(from);
        S(to);
        S(own == nullptr ? nullptr : EVP_CIPHER_get0_name(own));
      },
      nullptr);
  End();
  EVP_CIPHER_do_all_provided(
      nullptr,
      [](EVP_CIPHER* own, void*) {
        About(own);
        End();
      },
      nullptr);
  for (const char* name : {"aes-128-cbc", "AES128", "aes-256-gcm", "id-aes256-GCM", "2.16.840.1.101.3.4.1.46", "AES-128-SIV", "des3", "DES-EDE3", "desx", "rc4", "RC2-40-CBC", "bf", "chacha20", "NULL", "nope", "", "aes-128-cbc-cts", "aes128-wrap",
                           "sm4", "SM4-CFB128", "camellia128", "aes-192-xts", "aes-128-cbc-hmac-sha1", "1.2.840.113549.3.7"}) {
    S("name");
    S(name);
    const EVP_CIPHER* own = EVP_get_cipherbyname(name);
    N(own == nullptr);
    if (own != nullptr) About(own);
    EVP_CIPHER* fetched = EVP_CIPHER_fetch(nullptr, name, nullptr);
    S(fetched == nullptr ? nullptr : EVP_CIPHER_get0_name(fetched));
    for (const char* other : {"AES-128-CBC", "aes128", "DES-EDE3-CBC", "nope", "NULL"}) {
      N(EVP_CIPHER_is_a(own, other));
      N(EVP_CIPHER_is_a(fetched, other));
    }
    N(EVP_CIPHER_up_ref(EVP_CIPHER_fetch(nullptr, "aes-128-ctr", nullptr)));
    EVP_CIPHER_free(fetched);
    End();
  }
  S("none");
  About(EVP_enc_null());
  N(EVP_CIPHER_get_block_size(nullptr));
  N(EVP_CIPHER_get_iv_length(nullptr));
  N(EVP_CIPHER_get_flags(nullptr));
  N(EVP_CIPHER_get_mode(nullptr));
  N(EVP_CIPHER_get_nid(nullptr));
  N(EVP_CIPHER_is_a(nullptr, "NULL"));
  End();
}

// A context, and what it gives.
struct Context {
  EVP_CIPHER_CTX* own = EVP_CIPHER_CTX_new();
  unsigned char out[700];
  int size = 0;

  Context() { memset(out, 0, sizeof out); }
  void Begin(const EVP_CIPHER* cipher, const unsigned char* key, const unsigned char* iv, int encrypts) {
    N(EVP_CipherInit_ex(own, cipher, nullptr, key, iv, encrypts));
  }
  // What comes out of a text, or what becomes of one that is only authenticated.
  bool Update(const unsigned char* from, int n, bool hasPlace = true) {
    size = 77;
    const int done = EVP_CipherUpdate(own, hasPlace ? out : nullptr, &size, from, n);
    N(done);
    N(size);
    if (done == 1 && hasPlace) Bytes(out, size);
    return done == 1;
  }
  bool Final() {
    size = 77;
    const int done = EVP_CipherFinal_ex(own, out, &size);
    N(done);
    N(size);
    if (done == 1) Bytes(out, size);
    return done == 1;
  }
  int Control(int command, int number, void* place = nullptr) {
    const int done = EVP_CIPHER_CTX_ctrl(own, command, number, place);
    N(done);
    return done;
  }
  void Tag(int n) {
    unsigned char tag[32];
    memset(tag, 0xEE, sizeof tag);
    Control(EVP_CTRL_AEAD_GET_TAG, n, tag);
    Bytes(tag, 20);
  }
  ~Context() { EVP_CIPHER_CTX_free(own); }
};

bool IsAead(const EVP_CIPHER* own) { return (EVP_CIPHER_get_flags(own) & EVP_CIPH_FLAG_AEAD_CIPHER) != 0; }
bool IsForRecords(const EVP_CIPHER* own) { return (EVP_CIPHER_get_flags(own) & EVP_CIPH_FLAG_TLS1_1_MULTIBLOCK) != 0; }
// SIV and GCM-SIV copy a tag without a look at whether it is there, when it has the right length.
bool NeedsTag(int mode) { return mode == EVP_CIPH_SIV_MODE || mode == EVP_CIPH_GCM_SIV_MODE; }

// A text there and back, in as many pieces as there are sizes, with other data and a tag where the cipher has them.
void ThereAndBack(const EVP_CIPHER* cipher, const int* sizes, int count) {
  const int mode = EVP_CIPHER_get_mode(cipher);
  const bool isAead = IsAead(cipher);
  unsigned char sealed[700];
  unsigned char tag[16];
  int all = 0;
  int total = 0;
  for (int i = 0; i < count; i++) total += sizes[i];
  Context there;
  there.Begin(cipher, nullptr, nullptr, 1);
  there.Begin(nullptr, text + 100, text + 50, -1);
  if (mode == EVP_CIPH_CCM_MODE) there.Update(nullptr, total, false);
  if (isAead) there.Update(text + 7, 21, false);
  int at = 0;
  for (int i = 0; i < count; i++) {
    if (there.Update(text + at, sizes[i])) {
      memcpy(sealed + all, there.out, there.size);
      all += there.size;
    }
    at += sizes[i];
  }
  if (there.Final()) {
    memcpy(sealed + all, there.out, there.size);
    all += there.size;
  }
  if (isAead) {
    there.Tag(16);
    there.Tag(12);
  }
  memset(tag, 0, 16);
  if (isAead) N(EVP_CIPHER_CTX_ctrl(there.own, EVP_CTRL_AEAD_GET_TAG, mode == EVP_CIPH_CCM_MODE ? 12 : 16, tag));
  End();
  for (int wrong = 0; wrong < (isAead ? 2 : 1); wrong++) {
    Context back;
    back.Begin(cipher, nullptr, nullptr, 0);
    if (isAead) back.Control(EVP_CTRL_AEAD_SET_TAG, mode == EVP_CIPH_CCM_MODE ? 12 : 16, tag);
    back.Begin(nullptr, text + 100, text + 50, 0);
    if (mode == EVP_CIPH_CCM_MODE) back.Update(nullptr, all, false);
    if (isAead) back.Update(text + 7 + wrong, 21, false);
    const bool isOneText = mode == EVP_CIPH_WRAP_MODE || mode == EVP_CIPH_XTS_MODE || (EVP_CIPHER_get_flags(cipher) & EVP_CIPH_FLAG_CTS) != 0;
    const int first = isOneText || isAead ? all : all / 3;
    back.Update(sealed, first);
    if (first < all) back.Update(sealed + first, all - first);
    back.Final();
    End();
  }
}

void All() {
  EVP_CIPHER_do_all_provided(
      nullptr,
      [](EVP_CIPHER* own, void*) {
        if (IsForRecords(own) || EVP_CIPHER_is_a(own, "DES3-WRAP")) return;
        S(EVP_CIPHER_get0_name(own));
        const int pieces[] = {5, 16, 0, 30, 1};
        const int one[] = {40};
        const int mode = EVP_CIPHER_get_mode(own);
        ThereAndBack(own, one, 1);
        if (mode != EVP_CIPH_CCM_MODE && mode != EVP_CIPH_WRAP_MODE) ThereAndBack(own, pieces, 5);
      },
      nullptr);
}

// The key wrap of Triple DES has a random vector, so that only what comes back says something.
void TripleWrap() {
  S("DES3-WRAP");
  EVP_CIPHER* cipher = EVP_CIPHER_fetch(nullptr, "DES3-WRAP", nullptr);
  for (int n : {24, 8, 40, 7, 0}) {
    Context there;
    there.Begin(cipher, text + 100, nullptr, 1);
    size_t written = 0;
    N(EVP_CipherUpdate(there.own, nullptr, &there.size, text, n));
    N(there.size);
    N(EVP_CipherUpdate(there.own, there.out, &there.size, text, n));
    N(there.size);
    written = there.size;
    Context back;
    back.Begin(cipher, text + 100, text + 3, 0);
    back.Update(there.out, static_cast<int>(written));
    there.out[3] ^= 1;
    back.Update(there.out, static_cast<int>(written));
    back.Final();
    End();
  }
  Context back;
  back.Begin(cipher, text + 100, nullptr, 0);
  for (int n : {16, 24, 25}) back.Update(text, n, false);
  End();
}

// Padding, which a cipher of blocks has until somebody says otherwise.
void Padding() {
  for (const char* name : {"aes-128-cbc", "aes-256-ecb", "des-ede3-cbc", "des-ede", "camellia-192-cbc"}) {
    const EVP_CIPHER* cipher = EVP_get_cipherbyname(name);
    S("padding");
    S(name);
    Context own;
    N(EVP_CIPHER_CTX_set_padding(own.own, 0));
    own.Begin(cipher, text, text, 1);
    own.Update(text, 33);
    own.Final();
    own.Final();
    End();
    N(EVP_CIPHER_CTX_set_padding(own.own, 1));
    own.Final();
    own.Final();
    End();
    // Each block of these begins with the bytes before it, and one with a wrong end.
    for (int pads : {0, 1}) {
      own.Begin(cipher, text, text, 0);
      N(EVP_CIPHER_CTX_set_padding(own.own, pads));
      own.Update(text, 16);
      own.Update(text, 0);
      own.Update(text, 1);
      own.Update(text, 15);
      own.Final();
      own.Final();
      End();
    }
  }
}

// Which lengths, tags and words each kind takes.
void Settings() {
  const EVP_CIPHER* cipher = nullptr;
  for (const char* name : {"AES-128-CBC", "AES-128-GCM", "AES-128-CCM", "AES-128-OCB", "AES-128-SIV", "AES-128-GCM-SIV", "ChaCha20-Poly1305", "ChaCha20", "AES-128-XTS", "SM4-XTS", "AES-128-WRAP", "AES-128-CBC-CTS", "NULL", "DES-EDE3-CBC"}) {
    cipher = EVP_CIPHER_fetch(nullptr, name, nullptr);
    for (int encrypts : {1, 0}) {
      S("settings");
      S(name);
      Context own;
      own.Begin(cipher, nullptr, nullptr, encrypts);
      for (const OSSL_PARAM* p = EVP_CIPHER_CTX_settable_params(own.own); p->key != nullptr; p++) {
        S(p->key);
        N(p->data_type);
        N(p->data_size);
      }
      N(EVP_CIPHER_CTX_settable_params(own.own) == EVP_CIPHER_CTX_settable_params(own.own));
      N(EVP_CIPHER_CTX_get0_cipher(own.own) == cipher);
      N(EVP_CIPHER_CTX_get_block_size(own.own));
      N(EVP_CIPHER_CTX_get_nid(own.own));
      End();
      for (int n : {16, 0, 24, 32}) {
        N(EVP_CIPHER_CTX_set_key_length(own.own, n));
        End();
      }
      for (int n : {0, 1, 7, 8, 12, 13, 14, 15, 16, 17, 128, 129, -1}) own.Control(EVP_CTRL_AEAD_SET_IVLEN, n);
      End();
      for (int n : {1, 2, 5, 8, 9}) own.Control(EVP_CTRL_CCM_SET_L, n);
      End();
      for (int n : {0, 1, 3, 4, 5, 12, 15, 16, 17, 32}) own.Control(EVP_CTRL_AEAD_SET_TAG, n, text);
      End();
      for (int n : {0, 1, 3, 4, 5, 12, 15, 16, 17, 32}) {
        if (n != 16 || !NeedsTag(EVP_CIPHER_get_mode(cipher))) own.Control(EVP_CTRL_AEAD_SET_TAG, n);
      }
      End();
      for (int n : {0, 4, 12, 16, 17}) own.Tag(n);
      End();
      for (const char* key : {"cts_mode", "xts_standard"}) {
        for (const char* word : {"CS2", "cs3", "CS4", "GB", "ieee", ""}) {
          char copy[8];
          strcpy(copy, word);
          OSSL_PARAM params[2];
          params[0] = OSSL_PARAM_construct_utf8_string(key, copy, 0);
          params[1] = OSSL_PARAM_construct_end();
          N(EVP_CIPHER_CTX_set_params(own.own, params));
        }
      }
      End();
      for (int command : {EVP_CTRL_INIT, EVP_CTRL_PBE_PRF_NID, EVP_CTRL_GET_IVLEN, EVP_CTRL_SET_SPEED, 1000}) own.Control(command, 1, text);
      End();
      own.Begin(nullptr, text + 100, EVP_CIPHER_get_iv_length(cipher) == 0 ? nullptr : text + 50, encrypts);
      if (encrypts == 1) own.Update(text, 32);
      End();
    }
  }
  S("nothing set");
  Context own;
  own.Begin(nullptr, text, text, 1);
  own.Update(text, 3);
  own.Final();
  own.Control(EVP_CTRL_AEAD_SET_IVLEN, 12);
  N(EVP_CIPHER_CTX_ctrl(nullptr, EVP_CTRL_AEAD_SET_IVLEN, 12, nullptr));
  N(EVP_CIPHER_CTX_set_padding(own.own, 0));
  N(EVP_CIPHER_CTX_get0_cipher(own.own) == nullptr);
  N(EVP_CIPHER_CTX_get0_cipher(nullptr) == nullptr);
  N(EVP_CIPHER_CTX_get_block_size(own.own));
  N(EVP_CIPHER_CTX_get_block_size(nullptr));
  N(EVP_CIPHER_CTX_get_nid(own.own));
  End();
  own.Begin(EVP_enc_null(), nullptr, nullptr, 1);
  own.Update(text, 3);
  own.Update(text, 3, false);
  N(EVP_CipherUpdate(own.own, own.out, nullptr, text, 3));
  own.Update(text, -1);
  N(EVP_CipherFinal_ex(own.own, own.out, nullptr));
  End();
  // One that nobody has, and another one behind it.
  own.Begin(EVP_get_cipherbyname("bf-cbc"), text, text, 1);
  N(EVP_CIPHER_CTX_get0_cipher(own.own) == nullptr);
  own.Update(text, 3);
  own.Begin(EVP_get_cipherbyname("aes-128-ctr"), text, text, -1);
  own.Update(text, 3);
  EVP_CIPHER_CTX_set_flags(own.own, EVP_CIPHER_CTX_FLAG_WRAP_ALLOW);
  N(EVP_EncryptInit_ex(own.own, EVP_get_cipherbyname("aes128-wrap"), nullptr, text, nullptr));
  own.Update(text, 16);
  N(EVP_DecryptInit_ex(own.own, EVP_get_cipherbyname("aes128-wrap-pad"), nullptr, text, nullptr));
  own.Update(text, 24);
  N(EVP_CIPHER_CTX_reset(own.own));
  N(EVP_CIPHER_CTX_reset(nullptr));
  N(EVP_CIPHER_CTX_get0_cipher(own.own) == nullptr);
  End();
  // The same key twice, and a text that is no unit.
  S("XTS");
  unsigned char twice[64];
  for (int i = 0; i < 64; i++) twice[i] = static_cast<unsigned char>(i % 16);
  for (const char* name : {"aes-128-xts", "SM4-XTS"}) {
    cipher = EVP_CIPHER_fetch(nullptr, name, nullptr);
    for (int encrypts : {1, 0}) {
      own.Begin(cipher, twice, text, encrypts);
      for (int n : {16, 15, 0, 31, 48}) own.Update(text, n);
      own.Update(text, 16, false);
      own.Final();
      End();
    }
  }
}

// ChaCha20 with a counter that comes to the end of its first and of its second word.
void Counters() {
  const EVP_CIPHER* cipher = EVP_CIPHER_fetch(nullptr, "ChaCha20", nullptr);
  for (int words : {1, 2}) {
    unsigned char iv[16];
    memset(iv, 0xFF, 4 * words);
    memcpy(iv + 4 * words, text, 16 - 4 * words);
    iv[0] = 0xFE;
    Context own;
    S("counter");
    own.Begin(cipher, text, iv, 1);
    for (int n : {60, 4, 1, 63, 64, 200, 100}) own.Update(text, n);
    own.Begin(nullptr, text + 1, nullptr, 1);
    own.Update(text, 10);
    own.Begin(nullptr, nullptr, iv, 1);
    own.Update(text, 64);
    own.Begin(nullptr, text + 1, nullptr, 1);
    own.Update(text, 10);
    own.Begin(nullptr, nullptr, nullptr, 1);
    own.Update(text, 10);
    End();
  }
  cipher = EVP_get_cipherbyname("aes-128-ctr");
  unsigned char iv[16];
  memset(iv, 0xFF, 16);
  Context own;
  S("counter");
  own.Begin(cipher, text, iv, 1);
  for (int n : {5, 11, 20, 1}) own.Update(text, n);
  own.Begin(nullptr, nullptr, nullptr, 1);
  own.Update(text, 20);
  End();
}

// A text whose length is in bits, numbers of every type for a setting, and random keys.
void Corners() {
  unsigned char back[8];
  for (const char* name : {"aes-128-cfb1", "des-ede3-cfb1", "aes-128-cfb8"}) {
    Context own;
    S("bits");
    S(name);
    own.Begin(EVP_get_cipherbyname(name), text, text, 1);
    EVP_CIPHER_CTX_set_flags(own.own, EVP_CIPH_FLAG_LENGTH_BITS);
    for (int n : {3, 8, 13, 0, 1}) {
      memset(own.out, 0xA5, 20);
      N(EVP_CipherUpdate(own.own, own.out, &own.size, text + 3, n));
      N(own.size);
      Bytes(own.out, 4);
    }
    own.Begin(nullptr, nullptr, text, 0);
    memset(own.out, 0xFF, 20);
    N(EVP_CipherUpdate(own.own, own.out, &own.size, text + 3, 20));
    Bytes(own.out, 4);
    End();
  }
  S("numbers");
  Context own;
  own.Begin(EVP_get_cipherbyname("aes-128-cbc"), text, text, 1);
  const double reals[] = {0.0, 1.0, 1.5, -1.0, 4294967295.0, 4294967296.0, 1e-320, 1e300, -0.0};
  for (double one : reals) {
    OSSL_PARAM params[] = {{"padding", OSSL_PARAM_REAL, &one, sizeof one, 0}, OSSL_PARAM_END};
    N(EVP_CIPHER_CTX_set_params(own.own, params));
  }
  End();
  const long long wholes[] = {0, 1, -1, 4294967296LL, -4294967296LL};
  for (long long one : wholes) {
    for (unsigned int type : {OSSL_PARAM_INTEGER, OSSL_PARAM_UNSIGNED_INTEGER, OSSL_PARAM_UTF8_STRING}) {
      for (size_t size : {4, 8}) {
        long long copy = one;
        OSSL_PARAM params[] = {{"padding", type, &copy, size, 0}, OSSL_PARAM_END};
        N(EVP_CIPHER_CTX_set_params(own.own, params));
      }
    }
  }
  End();
  float small = 1;
  OSSL_PARAM params[] = {{"padding", OSSL_PARAM_REAL, &small, sizeof small, 0}, {"nobody", OSSL_PARAM_REAL, &small, sizeof small, 0}, OSSL_PARAM_END};
  N(EVP_CIPHER_CTX_set_params(own.own, params));
  N(EVP_CIPHER_CTX_set_params(own.own, params + 1));
  params[0].data = nullptr;
  N(EVP_CIPHER_CTX_set_params(own.own, params));
  End();
  for (unsigned int n : {0u, 15u, 16u}) {
    OSSL_PARAM place[] = {{"num", OSSL_PARAM_UNSIGNED_INTEGER, &n, sizeof n, 0}, OSSL_PARAM_END};
    if (n != 15) N(EVP_CIPHER_CTX_set_params(own.own, place));
  }
  End();
  S("random keys");
  for (const char* name : {"des-ede3-cbc", "des-ede", "aes-128-cbc"}) {
    own.Begin(EVP_get_cipherbyname(name), nullptr, nullptr, 1);
    unsigned char key[32];
    memset(key, 1, sizeof key);
    N(EVP_CIPHER_CTX_ctrl(own.own, EVP_CTRL_RAND_KEY, 0, key));
    int odd = 0;
    for (int i = 0; i < 32; i++) {
      int bits = 0;
      for (int k = 0; k < 8; k++) bits += key[i] >> k & 1;
      odd += bits % 2;
    }
    N(odd);
    Bytes(key + 24, 8);
  }
  End();
  // Another library context, which has names and a wish of its own.
  S("contexts");
  OSSL_LIB_CTX* context = OSSL_LIB_CTX_new();
  N(EVP_CIPHER_fetch(context, "nope", nullptr) == nullptr);
  N(EVP_CIPHER_fetch(context, "SHA2-256", nullptr) == nullptr);
  N(EVP_MD_fetch(context, "aes-128-gcm", nullptr) == nullptr);
  N(EVP_MD_fetch(context, "sha256", nullptr) == nullptr);
  N(EVP_default_properties_enable_fips(context, 1));
  N(EVP_default_properties_is_fips_enabled(context));
  N(EVP_default_properties_is_fips_enabled(nullptr));
  N(EVP_CIPHER_fetch(context, "aes-128-gcm", nullptr) == nullptr);
  N(EVP_CIPHER_fetch(nullptr, "aes-128-gcm", nullptr) == nullptr);
  OSSL_LIB_CTX_free(context);
  OSSL_LIB_CTX_free(nullptr);
  End();
  memset(back, 0, sizeof back);
}

unsigned long long state = 1;
int Random(int n) {
  state = state * 6364136223846793005ULL + 1442695040888963407ULL;
  return static_cast<int>((state >> 33) % n);
}

// Any order of calls, but for those that leave a cipher without a key or a message under another one, which the library doesn't look for.
void AnyOrder(const char* name, int rounds) {
  const EVP_CIPHER* cipher = EVP_CIPHER_fetch(nullptr, name, nullptr);
  const int mode = EVP_CIPHER_get_mode(cipher);
  // The others write their text at a null pointer.
  const bool takesNoPlace = IsAead(cipher) || mode == EVP_CIPH_XTS_MODE || mode == EVP_CIPH_WRAP_MODE || (EVP_CIPHER_get_flags(cipher) & EVP_CIPH_FLAG_CTS) != 0;
  for (int round = 0; round < rounds; round++) {
    S(name);
    Context own;
    int encrypts = Random(2);
    // The length that CCM was told last: half of its texts have it.
    int length = 0;
    unsigned char tag[16];
    memset(tag, 0, 16);
    own.Begin(cipher, nullptr, nullptr, encrypts);
    own.Begin(nullptr, text + Random(50), text + Random(50), encrypts);
    for (int i = 0; i < 14; i++) {
      const int what = Random(12);
      printf(" /%d", what);
      switch (what) {
        case 0:
          encrypts = Random(2);
          own.Begin(cipher, text + Random(50), text + Random(50), encrypts);
          break;
        case 1:
          own.Begin(nullptr, text + Random(50), text + Random(50), encrypts);
          break;
        case 2:
          own.Begin(nullptr, nullptr, Random(3) == 0 ? nullptr : text + Random(50), -1);
          break;
        case 3: {
          // The pages have this for what is authenticated, and a null pointer and a length for CCM.
          const int n = Random(40);
          if (mode == EVP_CIPH_CCM_MODE && Random(2) == 0) {
            length = n;
            own.Update(nullptr, n, false);
          } else {
            own.Update(text + Random(20), n, !takesNoPlace);
          }
          break;
        }
        case 4:
          own.Final();
          break;
        case 5:
          if (Random(3) != 0) own.Control(EVP_CTRL_AEAD_SET_TAG, 16, tag);
          else own.Control(EVP_CTRL_AEAD_SET_TAG, 4 + 2 * Random(7), Random(2) == 0 && !NeedsTag(mode) ? nullptr : tag);
          break;
        case 6:
          memset(tag, 0xEE, 16);
          own.Control(EVP_CTRL_AEAD_GET_TAG, Random(3) == 0 ? 12 : 16, tag);
          Bytes(tag, 16);
          break;
        case 7:
          if (Random(4) == 0) own.Control(EVP_CTRL_AEAD_SET_IVLEN, 7 + Random(7));
          else N(EVP_CIPHER_CTX_set_padding(own.own, Random(2)));
          break;
        default:
          if (mode == EVP_CIPH_CCM_MODE && Random(2) == 0) own.Update(text + Random(20), Random(4) == 0 ? 0 : length);
          else own.Update(text + Random(20), Random(3) == 0 ? 16 * Random(4) : Random(50));
      }
      End();
    }
  }
}

}  // namespace

void calls() {
  for (int i = 0; i < 600; i++) text[i] = static_cast<unsigned char>(i * 7 + i / 256);
  RAND_status();
  Lists();
  All();
  TripleWrap();
  Padding();
  Settings();
  Counters();
  Corners();
  for (const char* name : {"AES-128-CBC", "AES-192-ECB", "AES-128-CFB", "AES-128-CFB8", "AES-128-CFB1", "AES-128-OFB", "AES-128-CTR", "DES-EDE3-CBC", "DES-EDE3-CFB", "DES-EDE-OFB", "DES-EDE3-CFB1", "AES-128-CBC-CTS", "SM4-XTS", "ChaCha20", "AES-128-WRAP"}) AnyOrder(name, 3);
  for (const char* name : {"AES-256-GCM", "AES-128-OCB", "AES-128-SIV", "AES-128-GCM-SIV", "ChaCha20-Poly1305"}) AnyOrder(name, 16);
  for (const char* name : {"AES-128-CCM", "ARIA-128-CCM"}) AnyOrder(name, 30);
}
