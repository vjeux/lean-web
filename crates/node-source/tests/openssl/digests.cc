// Digests: what a context does in an order that no page has, what each digest makes of a length that is not its own, and which names lead to which digest.
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/rand.h>

#include "said.h"

namespace {

// The bytes 0, 1, 2, …
unsigned char text[200];

// What a digest gives for a length that somebody asks for, and how its context is then.
void Xof(const EVP_MD_CTX* from, size_t n) {
  EVP_MD_CTX* own = EVP_MD_CTX_new();
  EVP_MD_CTX_copy(own, from);
  unsigned char out[200];
  memset(out, 0xEE, sizeof out);
  S("  xof");
  N(n);
  N(EVP_DigestFinalXOF(own, out, n));
  size_t written = sizeof out;
  while (written > 0 && out[written - 1] == 0xEE) written--;
  Bytes(out, written);
  End();
  unsigned int size = 77;
  S("   then");
  N(EVP_MD_CTX_get_size_ex(own));
  N(EVP_DigestUpdate(own, text, 1));
  N(EVP_DigestFinal_ex(own, out, &size));
  N(size);
  N(EVP_DigestInit_ex(own, nullptr, nullptr));
  N(EVP_MD_CTX_get_size_ex(own));
  N(EVP_DigestInit_ex(own, EVP_MD_CTX_get0_md(own), nullptr));
  N(EVP_MD_CTX_get_size_ex(own));
  End();
  EVP_MD_CTX_free(own);
}

void Digest(const EVP_MD* own) {
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  unsigned char out[200];
  unsigned int size = 77;
  S(" init");
  N(EVP_MD_CTX_get0_md(context) == nullptr);
  N(EVP_MD_CTX_get_size_ex(context));
  const int began = EVP_DigestInit_ex(context, own, nullptr);
  N(began);
  N(EVP_MD_CTX_get0_md(context) == own);
  End();
  if (began == 1) {
    S("  update");
    N(EVP_MD_CTX_get_size_ex(context));
    N(EVP_DigestUpdate(context, text, 150));
    EVP_MD_CTX* copy = EVP_MD_CTX_new();
    N(EVP_MD_CTX_copy(copy, context));
    N(EVP_DigestUpdate(context, text, 0));
    End();
    S("  final");
    const int ended = EVP_DigestFinal_ex(context, out, &size);
    N(ended);
    N(size);
    Bytes(out, ended == 1 ? size : 0);
    End();
    S("  again");
    N(EVP_DigestFinal_ex(context, out, &size));
    N(EVP_DigestUpdate(context, text, 3));
    N(EVP_DigestUpdate(context, text, 0));
    N(EVP_DigestFinalXOF(context, out, 16));
    N(EVP_DigestInit_ex(context, nullptr, nullptr));
    N(EVP_MD_CTX_get_size_ex(context));
    End();
    for (size_t n : {0, 1, 32, 33, 63, 64, 200}) Xof(copy, n);
    EVP_MD_CTX_free(copy);
  }
  EVP_MD_CTX_free(context);
  size = 77;
  S("  at once");
  const int once = EVP_Digest(text, 3, out, &size, own, nullptr);
  N(once);
  N(size);
  Bytes(out, once == 1 ? size : 0);
  End();
}

void AddName(const char* name, void*) { printf("|%s", name); }

// Which digests a name leads to, and whether two names are of one: in this order, since a kind of algorithm brings its names with the first question for one of it.
void Names() {
  for (const char* name : {"SHA2-256", "sha256"}) {
    S("is");
    N(EVP_MD_is_a(EVP_sha256(), name));
    N(EVP_MD_is_a(EVP_md_null(), name));
    S(EVP_MD_get0_name(EVP_get_digestbyname(name)));
    N(EVP_MD_is_a(EVP_sha256(), "SHA2-256"));
    End();
  }
  for (const char* name : {"SHA2-256/192", "1.2.840.113549.2.4", "ssl3-md5", "SSL3-MD5", "SHA1-2", "whirlpool", "1.0.10118.3.0.55", "UNDEF", "Md5-Sha1", "RSA-SHA512/256", "RSA-SHA2-256", "RSA-SHA1-2"}) {
    S("name");
    S(name);
    const EVP_MD* own = EVP_get_digestbyname(name);
    N(own == nullptr ? -1 : EVP_MD_get_type(own));
    N(EVP_MD_is_a(own, name));
    N(own == EVP_md5());
    End();
  }
}

void calls_by_name(const char* name) {
  S("digest");
  S(name);
  const EVP_MD* own = EVP_get_digestbyname(name);
  S(own == nullptr ? nullptr : EVP_MD_get0_name(own));
  End();
  S("fetched");
  EVP_MD* fetched = EVP_MD_fetch(nullptr, name, nullptr);
  S(fetched == nullptr ? nullptr : EVP_MD_get0_name(fetched));
  End();
  for (int i = 0; i < 2; i++) {
    const EVP_MD* one = i == 0 ? own : fetched;
    if (one == nullptr) continue;
    N(EVP_MD_get_type(one));
    N(EVP_MD_get_size(one));
    N(EVP_MD_get_flags(one));
    N(EVP_MD_get0_provider(one) == nullptr);
    for (const char* other : {"sha256", "SHA2-256", "2.16.840.1.101.3.4.2.1", "RSA-SHA256", "md4", "MD4", "1.2.840.113549.2.4", "RSA-MD4", "md4WithRSAEncryption", "SHAKE-128", "NULL", "nope", ""}) N(EVP_MD_is_a(one, other));
    N(EVP_MD_names_do_all(one, AddName, nullptr));
    End();
  }
  if (own != nullptr) Digest(own);
  if (fetched != nullptr && own == nullptr) Digest(fetched);
  EVP_MD_free(fetched);
}

// What each digest writes for a length that isn't its own, and its own digest.
void Lengths(EVP_MD* own, void*) {
  S(EVP_MD_get0_name(own));
  const size_t size = EVP_MD_get_size(own);
  for (size_t n : {size_t{0}, size_t{1}, size - 1, size, size + 1}) {
    if (n > 200) continue;
    EVP_MD_CTX* context = EVP_MD_CTX_new();
    unsigned char out[200];
    memset(out, 0xEE, sizeof out);
    EVP_DigestInit_ex(context, own, nullptr);
    EVP_DigestUpdate(context, text, 3);
    N(EVP_DigestFinalXOF(context, out, n));
    size_t written = sizeof out;
    while (written > 0 && out[written - 1] == 0xEE) written--;
    N(written);
    if (n == size) Bytes(out, written);
    EVP_MD_CTX_free(context);
  }
  End();
}

void Contexts() {
  S("one object");
  EVP_MD* one = EVP_MD_fetch(nullptr, "sha256", nullptr);
  N(one == EVP_MD_fetch(nullptr, "SHA2-256", nullptr));
  N(EVP_MD_up_ref(one));
  N(EVP_get_digestbyname("sha256") == EVP_sha256());
  N(EVP_get_digestbyname("RSA-SHA1") == EVP_sha1());
  N(EVP_sha1() == one);
  End();
  S("sizes");
  N(EVP_MD_get_size(nullptr));
  N(EVP_MD_get_size(EVP_md_null()));
  N(EVP_MD_is_a(EVP_md_null(), "NULL"));
  N(EVP_MD_is_a(nullptr, "NULL"));
  S(EVP_MD_get0_name(nullptr));
  End();
  S("nothing");
  End();
  Digest(EVP_md_null());
  EVP_MD_CTX* empty = EVP_MD_CTX_new();
  EVP_MD_CTX* other = EVP_MD_CTX_new();
  unsigned char out[64];
  S("no digest");
  N(EVP_DigestInit_ex(empty, nullptr, nullptr));
  End();
  N(EVP_DigestUpdate(empty, "a", 1));
  N(EVP_DigestUpdate(empty, "a", 0));
  N(EVP_DigestFinal_ex(empty, out, nullptr));
  End();
  N(EVP_DigestFinalXOF(empty, out, 3));
  End();
  N(EVP_MD_CTX_copy(other, empty));
  N(EVP_MD_CTX_get0_md(other) == nullptr);
  End();
  // One that is used for another digest, and one that had a digest when a copy comes.
  S("another");
  N(EVP_DigestInit_ex(other, EVP_sha256(), nullptr));
  N(EVP_DigestUpdate(other, "abc", 3));
  N(EVP_DigestInit_ex(other, EVP_sha1(), nullptr));
  N(EVP_MD_CTX_get_size_ex(other));
  N(EVP_DigestUpdate(other, "abc", 3));
  N(EVP_DigestFinal_ex(other, out, nullptr));
  Bytes(out, 20);
  N(EVP_MD_CTX_copy(other, empty));
  N(EVP_MD_CTX_get0_md(other) == nullptr);
  End();
  // One that gets a digest which nobody has. To give bytes to it then ends the process.
  const EVP_MD* md4 = EVP_get_digestbyname("md4");
  S("a failed beginning");
  N(EVP_DigestInit_ex(other, EVP_sha256(), nullptr));
  N(EVP_DigestInit_ex(other, md4, nullptr));
  N(EVP_MD_CTX_get0_md(other) == md4);
  N(EVP_MD_CTX_get_size_ex(other));
  N(EVP_DigestInit_ex(other, EVP_sha256(), nullptr));
  N(EVP_DigestUpdate(other, "abc", 3));
  N(EVP_DigestFinal_ex(other, out, nullptr));
  Bytes(out, 32);
  End();
  // The same algorithm by its older name and from the provider, where a length was set.
  S("lengths again");
  EVP_MD* shake = EVP_MD_fetch(nullptr, "SHAKE128", nullptr);
  const EVP_MD* older = EVP_get_digestbyname("shake128");
  for (int i = 0; i < 4; i++) {
    const EVP_MD* then = i % 2 == 0 ? older : shake;
    N(EVP_DigestInit_ex(other, i < 2 ? older : shake, nullptr));
    N(EVP_DigestFinalXOF(other, out, 3));
    N(EVP_DigestInit_ex(other, then, nullptr));
    N(EVP_MD_CTX_get_size_ex(other));
    unsigned int size = 77;
    N(EVP_DigestFinal_ex(other, out, &size));
    N(size);
    N(EVP_MD_CTX_get0_md(other) == then);
  }
  End();
  EVP_MD_CTX_free(empty);
  EVP_MD_CTX_free(other);
  EVP_MD_CTX_free(nullptr);
}

void Codes() {
  unsigned char out[64];
  unsigned int size = 9;
  S("HMAC");
  const unsigned char* code = HMAC(EVP_sha256(), "key", 3, text, 100, out, &size);
  N(size);
  Bytes(code, size);
  N(code == out);
  End();
  code = HMAC(EVP_sha256(), text, 200, text, 0, nullptr, nullptr);
  Bytes(code, 32);
  N(code == HMAC(EVP_sha1(), text, 64, text, 65, nullptr, nullptr));
  Bytes(code, 20);
  End();
  for (const char* name : {"shake128", "md4", "null", "sha3-256", "blake2b512", "sm3", "KECCAK-KMAC-128"}) {
    S(name);
    for (int i = 0; i < 2; i++) {
      size = 9;
      const EVP_MD* own = i == 0 ? EVP_get_digestbyname(name) : EVP_MD_fetch(nullptr, name, nullptr);
      N(HMAC(own, "key", 3, text, 100, out, &size) == nullptr);
      N(size);
      if (size > 9) Bytes(out, size);
    }
    End();
  }
}

// What no beginning, no key and no other context give.
void Corners() {
  unsigned char out[64];
  unsigned int size = 9;
  EVP_MD_CTX* own = EVP_MD_CTX_new();
  const EVP_MD* md4 = EVP_get_digestbyname("md4");
  S("another beginning behind a failed one");
  N(EVP_DigestInit_ex(own, md4, nullptr));
  N(EVP_DigestUpdate(own, "abc", 3));
  N(EVP_DigestFinal_ex(own, out, nullptr));
  N(EVP_DigestInit_ex(own, nullptr, nullptr));
  End();
  N(EVP_DigestInit_ex(own, EVP_sha256(), nullptr));
  N(EVP_DigestUpdate(own, "a", 1));
  N(EVP_DigestInit_ex(own, md4, nullptr));
  N(EVP_DigestUpdate(own, "a", 0));
  N(EVP_MD_CTX_get_size_ex(own));
  N(EVP_DigestInit_ex(own, nullptr, nullptr));
  N(EVP_MD_CTX_get0_md(own) == md4);
  N(EVP_MD_CTX_get_size_ex(own));
  N(EVP_DigestUpdate(own, "abc", 3));
  // The place is as large as the digest that was given last, and too small for the one that goes on.
  N(EVP_DigestFinal_ex(own, out, &size));
  N(size);
  End();
  // One that says its length by its context, which there is none of.
  N(EVP_DigestInit_ex(own, EVP_get_digestbyname("shake256"), nullptr));
  N(EVP_DigestFinalXOF(own, out, 5));
  N(EVP_MD_CTX_get_size_ex(own));
  N(EVP_DigestInit_ex(own, md4, nullptr));
  N(EVP_MD_CTX_get_size_ex(own));
  N(EVP_DigestFinal_ex(own, out, &size));
  N(EVP_DigestInit_ex(own, nullptr, nullptr));
  N(EVP_MD_CTX_get_size_ex(own));
  N(EVP_DigestFinal_ex(own, out, &size));
  N(EVP_DigestFinalXOF(own, out, size_t{0} - 1));
  N(EVP_MD_CTX_get_size_ex(own));
  End();
  S("copies");
  N(EVP_DigestInit_ex(own, EVP_sha1(), nullptr));
  N(EVP_MD_CTX_copy(own, own));
  N(EVP_MD_CTX_get0_md(own) == nullptr);
  N(EVP_DigestInit_ex(own, EVP_sha1(), nullptr));
  N(EVP_MD_CTX_copy(own, nullptr));
  N(EVP_MD_CTX_get0_md(own) == nullptr);
  N(EVP_MD_CTX_get0_md(nullptr) == nullptr);
  End();
  EVP_MD_CTX_free(own);
  S("names that nobody knows");
  for (const char* name : {"nope", "NULL", "UNDEF", "undefined", "MD4", ""}) N(EVP_MD_is_a(EVP_md_null(), name));
  End();
  S("HMAC without a key");
  const unsigned char* code = HMAC(EVP_md5(), nullptr, 0, text, 3, out, &size);
  N(size);
  Bytes(code, size);
  N(HMAC(EVP_md5(), nullptr, 0, nullptr, 0, out, &size) == nullptr);
  N(size);
  End();
  for (int n : {5, -1}) {
    size = 9;
    N(HMAC(EVP_md5(), nullptr, n, text, 3, out, &size) == nullptr);
    N(size);
    End();
  }
  size = 9;
  N(HMAC(EVP_md5(), "key", -1, text, 3, out, &size) == nullptr);
  N(size);
  End();
  N(HMAC(nullptr, "key", 3, text, 3, out, &size) == nullptr);
  End();
  // The text of an error has room for so many bytes.
  for (size_t n : {953, 954, 955, 2000}) {
    char name[2001];
    memset(name, 'n', n);
    name[n] = 0;
    N(EVP_MD_fetch(nullptr, name, nullptr) == nullptr);
    End();
  }
}

// Which properties somebody asks for, in the words of property(7) and in others. Who asks for the same twice gets what is there already.
void Ask(const char* query) {
  S("query");
  S(query);
  for (int i = 0; i < 2; i++) {
    N(EVP_MD_fetch(nullptr, "sha256", query) == nullptr);
    End();
  }
}

void Queries() {
  for (const char* query :
       {"provider=default", "provider=legacy", "provider!=default", "provider!=legacy", "?provider=legacy", "?provider!=default,fips=no", "fips=no", "fips=yes", "fips!=no", "fips!=yes", "fips", "?fips", "-fips", "-provider",
        "nope=3", "nope!=3", "nope=no", "nope!=no", "my.name", "my.name=no", "my.name!=yes", "my.name!=no", " PROVIDER =  Default ", "\tprovider\n=\v'default'\f", "provider='Default'", "provider=\"default\"", "provider=\"d'f\"",
        "provider=\xC3\xA4", "provider=d\xC3\xA4", "version=1", "version!=1", "version=no", "version!=no", "version=0", "provider=", "provider=,fips=no", "provider!=", "provider!=,", "provider=0x1F", "provider=017", "provider=+5,fips=no",
        "provider!=-5", "provider!=0", "provider!=00", "provider=default,version=no,fips=no", "provider=default fips=no", "provider=default,", ",provider=default", "=", ",", "-", "?", "?-fips", "-?fips", "- fips", "? fips", "-fips=no",
        "provider = = default", "provider!default", "provider=08", "provider=18", "provider=0x", "provider=0xG", "provider=0xAG", "provider=12a", "provider=+", "provider=-", "provider='default", "provider=\"default'", "provider=''",
        "fips=no,fips=no", "fips,provider,fips,provider", "foo=1,bar=2", "foo=1,provider=default,bar=2,fips,fips", "my.a,my.b,my.b,my.a", "a..b", "a.", ".a", "a.1", "1a", "_a", "a_1", "a_1.b_2=3", "provider=9223372036854775807",
        "provider=9223372036854775808", "provider=0x7FFFFFFFFFFFFFFF", "provider=0x8000000000000000", "provider=0777777777777777777777", "provider=01000000000000000000000", "provider=de\x01" "f", "provider=\x7F"}) {
    Ask(query);
  }
  char query[1100] = "";
  for (size_t n : {99, 100}) {
    memset(query, 'a', n);
    query[n] = 0;
    Ask(query);
    query[1] = '.';
    Ask(query);
  }
  for (size_t n : {999, 1000}) {
    for (char mark : {'\'', 'x'}) {
      strcpy(query, "fips!=");
      memset(query + 6, mark == 'x' ? 'x' : '-', n + 2);
      query[6] = mark;
      query[6 + n + 1] = mark == 'x' ? 0 : mark;
      query[6 + n + (mark == 'x' ? 0 : 2)] = 0;
      Ask(query);
    }
  }
  // A name that only another kind brings has no number before.
  S("numbers");
  N(EVP_MD_fetch(nullptr, "sha256", "provider=nobody") == nullptr);
  N(EVP_MD_fetch(nullptr, "HKDF", nullptr) == nullptr);
  N(EVP_MD_fetch(nullptr, "HMAC", "a..b") == nullptr);
  End();
}

// What goes over all digests.
void Lists() {
  EVP_MD_do_all_sorted(
      [](const EVP_MD* own, const char* from, const char* to, void*) {
        S(from);
        S(to);
        S(own == nullptr ? nullptr : EVP_MD_get0_name(own));
      },
      nullptr);
  End();
  EVP_MD_do_all_provided(nullptr, [](EVP_MD* own, void* data) { S(EVP_MD_get0_name(own)); N(data == text); }, text);
  End();
}

// When only implementations are asked for that FIPS allows, there are none.
void Fips() {
  S("FIPS");
  N(EVP_default_properties_is_fips_enabled(nullptr));
  N(EVP_default_properties_enable_fips(nullptr, 1));
  N(EVP_default_properties_is_fips_enabled(nullptr));
  N(EVP_MD_fetch(nullptr, "sha256", nullptr) == nullptr);
  EVP_MD_CTX* own = EVP_MD_CTX_new();
  N(EVP_DigestInit_ex(own, EVP_sha256(), nullptr));
  N(HMAC(EVP_sha256(), "key", 3, text, 100, nullptr, nullptr) == nullptr);
  End();
  for (const char* query : {"", "-fips", "fips=no", "provider=default", "?fips", "fips!=yes", "a..b", "-provider"}) Ask(query);
  N(EVP_default_properties_enable_fips(nullptr, 7));
  N(EVP_default_properties_enable_fips(nullptr, 0));
  N(EVP_default_properties_is_fips_enabled(nullptr));
  N(EVP_DigestInit_ex(own, EVP_sha256(), nullptr));
  EVP_MD_CTX_free(own);
  End();
  for (const char* query : {"", "fips=yes", "fips"}) Ask(query);
}

}  // namespace

void calls() {
  for (int i = 0; i < 200; i++) text[i] = static_cast<unsigned char>(i);
  // A generator of random numbers has brought the names of its kind and of ciphers when a script begins, so that they stand before those of the others.
  RAND_status();
  Names();
  for (const char* name : {"sha256", "shake128", "SHA2-512/256", "nope", "keccak-kmac-128", "BLAKE2B-512", "blake2s-256", "null", "", "md4", "RSA-SHA256", "sha-256", "2.16.840.1.101.3.4.2.1"}) calls_by_name(name);
  S("lengths");
  End();
  EVP_MD_do_all_provided(nullptr, Lengths, nullptr);
  Contexts();
  Codes();
  Corners();
  Queries();
  Lists();
  Fips();
}
