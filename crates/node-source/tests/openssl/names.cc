// What the OpenSSL in the pinned Node says of itself by its public functions: each object, each algorithm with its names and numbers, each text of an error, each curve and each cipher suite. A line has its parts with
// a tab between them, and a list its elements with `|`. `cargo run -p node-source -- openssl` writes what comes out to `spec-data/openssl/`, and `the_release_says_this_of_openssl` of this crate holds the file to it.

#include <openssl/decoder.h>
#include <openssl/ec.h>
#include <openssl/encoder.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/objects.h>
#include <openssl/params.h>
#include <openssl/ssl.h>
#include <openssl/store.h>
#include <openssl/x509_vfy.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <strings.h>

namespace {

const char* Text(const char* text) { return text == nullptr ? "" : text; }

// How many elements of a list are printed.
int printed;
void Add(const char* text, void* = nullptr) { printf("%s%s", printed++ == 0 ? "" : "|", text); }

// The parameters that somebody takes: each with its name, the number of its type and how many bytes it has.
void Parameters(const OSSL_PARAM* p) {
  printf("\t");
  for (const OSSL_PARAM* own = p; own != nullptr && own->key != nullptr; own++) printf("%s%s:%u:%zu", own == p ? "" : "|", own->key, own->data_type, own->data_size);
}

// The number that the library has for a name in the context of the program, and 0 for a name that it doesn't know. The text of an error has it when there is no code for messages by that name.
int NumberOf(const char* name) {
  const char* text = "";
  // No name is one of both kinds.
  if (EVP_MAC_fetch(nullptr, name, nullptr) != nullptr) EVP_KDF_fetch(nullptr, name, nullptr);
  ERR_peek_last_error_all(nullptr, nullptr, nullptr, &text, nullptr);
  const char* end = text + strlen(text);
  while (end > text && strncmp(end, "), Properties (", 15) != 0) end--;
  while (end > text && *end != ' ') end--;
  const int n = atoi(end + 1);
  ERR_clear_error();
  return n;
}

// The names that are asked for, each once, with their numbers.
struct Known {
  char name[128];
  int number;
};
Known known[8192];
int count;

void Keep(const char* name, void*) {
  if (name == nullptr || *name == 0) return;
  for (int i = 0; i < count; i++) {
    if (strcasecmp(known[i].name, name) == 0) return;
  }
  const int n = NumberOf(name);
  snprintf(known[count].name, sizeof known[count].name, "%s", name);
  known[count++].number = n;
}

// The names that the library knows when a script begins: a line for each number, and all names of one algorithm have one number. A kind of algorithm brings its own names when somebody asks for one of that kind first, so this
// comes first here, and what the two kinds bring that `NumberOf` asks for has larger numbers.
void AtFirst() {
  int first = 1 << 30;
  EVP_MAC_do_all_provided(
      nullptr,
      [](EVP_MAC* own, void* data) {
        int* first = static_cast<int*>(data);
        // A key derivation has no code's name.
        const char* text = "";
        EVP_KDF_fetch(nullptr, EVP_MAC_get0_name(own), nullptr);
        ERR_peek_last_error_all(nullptr, nullptr, nullptr, &text, nullptr);
        const int n = atoi(strstr(text, " : ") + 3);
        ERR_clear_error();
        if (n < *first) *first = n;
      },
      &first);
  for (int n = 0; n < 4096; n++) {
    ASN1_OBJECT* object = OBJ_nid2obj(n);
    if (object == nullptr) continue;
    char arcs[128] = "";
    OBJ_obj2txt(arcs, sizeof arcs, object, 1);
    for (const char* name : {OBJ_nid2sn(n), OBJ_nid2ln(n), static_cast<const char*>(arcs)}) Keep(name, nullptr);
  }
  EVP_MD_do_all_sorted([](const EVP_MD*, const char* from, const char*, void*) { Keep(from, nullptr); }, nullptr);
  EVP_CIPHER_do_all_sorted([](const EVP_CIPHER*, const char* from, const char*, void*) { Keep(from, nullptr); }, nullptr);
  // A program has used these two before its first script: the one makes its random numbers by the other.
  EVP_RAND_do_all_provided(nullptr, [](EVP_RAND* own, void*) { EVP_RAND_names_do_all(own, Keep, nullptr); }, nullptr);
  EVP_CIPHER_do_all_provided(nullptr, [](EVP_CIPHER* own, void*) { EVP_CIPHER_names_do_all(own, Keep, nullptr); }, nullptr);
  for (int n = 1; n < first; n++) {
    printf("known\t%d\t", n);
    printed = 0;
    for (int i = 0; i < count; i++) {
      if (known[i].number == n) Add(known[i].name);
    }
    printf("\n");
  }
}

void OfDigest(const EVP_MD* own) {
  printf("\t%d\t%d\t%d\t%lx\t%s", EVP_MD_get_type(own), EVP_MD_get_size(own), EVP_MD_get_block_size(own), EVP_MD_get_flags(own), Text(EVP_MD_get0_name(own)));
}

void OfCipher(const EVP_CIPHER* own) {
  printf("\t%d\t%d\t%d\t%d\t%lx\t%s", EVP_CIPHER_get_nid(own), EVP_CIPHER_get_block_size(own), EVP_CIPHER_get_key_length(own), EVP_CIPHER_get_iv_length(own), EVP_CIPHER_get_flags(own), Text(EVP_CIPHER_get0_name(own)));
}

void Objects() {
  for (int n = 0; n < 4096; n++) {
    ASN1_OBJECT* object = OBJ_nid2obj(n);
    if (object == nullptr) continue;
    char arcs[128] = "";
    OBJ_obj2txt(arcs, sizeof arcs, object, 1);
    printf("object\t%d\t%s\t%s\t%s\n", n, Text(OBJ_nid2sn(n)), Text(OBJ_nid2ln(n)), arcs);
  }
}

// The names that the older functions know, in the order in which they come.
void ByName() {
  EVP_MD_do_all_sorted(
      [](const EVP_MD* own, const char* from, const char* to, void*) {
        printf("digest%s\t%s", own == nullptr ? "-alias" : "", from);
        if (own == nullptr) printf("\t%s\t%d", Text(to), EVP_MD_get_type(EVP_get_digestbyname(from))); else OfDigest(own);
        printf("\n");
      },
      nullptr);
  printf("digest\t");
  OfDigest(EVP_md_null());
  printf("\n");
  EVP_CIPHER_do_all_sorted(
      [](const EVP_CIPHER* own, const char* from, const char* to, void*) {
        printf("cipher%s\t%s", own == nullptr ? "-alias" : "", from);
        if (own == nullptr) printf("\t%s\t%d", Text(to), EVP_CIPHER_get_nid(EVP_get_cipherbyname(from))); else OfCipher(own);
        printf("\n");
      },
      nullptr);
  printf("cipher\t");
  OfCipher(EVP_enc_null());
  printf("\n");
}

// The algorithms of a kind, each with its names, the first one first, and what is said of it. They come by the numbers of their names, so each kind has a library of its own here, where no other kind has brought any.
template <typename T, typename F>
void Kind(const char* what, void (*all)(OSSL_LIB_CTX*, void (*)(T*, void*), void*), int (*names)(const T*, void (*)(const char*, void*), void*), F say) {
  struct Own {
    const char* what;
    int (*names)(const T*, void (*)(const char*, void*), void*);
    F say;
  } own = {what, names, say};
  OSSL_LIB_CTX* library = OSSL_LIB_CTX_new();
  all(
      library,
      [](T* one, void* data) {
        const Own* own = static_cast<Own*>(data);
        printf("%s\t", own->what);
        printed = 0;
        own->names(one, Add, nullptr);
        own->say(one);
        printf("\n");
      },
      &own);
  OSSL_LIB_CTX_free(library);
}

void Provided() {
  Kind<EVP_MD>("provided-digest", EVP_MD_do_all_provided, EVP_MD_names_do_all, [](EVP_MD* own) {
    OfDigest(own);
    Parameters(EVP_MD_settable_ctx_params(own));
  });
  Kind<EVP_CIPHER>("provided-cipher", EVP_CIPHER_do_all_provided, EVP_CIPHER_names_do_all, [](EVP_CIPHER* own) {
    OfCipher(own);
    Parameters(EVP_CIPHER_settable_ctx_params(own));
  });
  Kind<EVP_MAC>("provided-mac", EVP_MAC_do_all_provided, EVP_MAC_names_do_all, [](EVP_MAC* own) {
    EVP_MAC_CTX* context = EVP_MAC_CTX_new(own);
    printf("\t%s\t%zu", Text(EVP_MAC_get0_name(own)), EVP_MAC_CTX_get_mac_size(context));
    EVP_MAC_CTX_free(context);
    Parameters(EVP_MAC_settable_ctx_params(own));
  });
  Kind<EVP_KDF>("provided-kdf", EVP_KDF_do_all_provided, EVP_KDF_names_do_all, [](EVP_KDF* own) {
    printf("\t%s", Text(EVP_KDF_get0_name(own)));
    Parameters(EVP_KDF_settable_ctx_params(own));
  });
  Kind<EVP_RAND>("provided-random", EVP_RAND_do_all_provided, EVP_RAND_names_do_all, [](EVP_RAND* own) {
    printf("\t%s", Text(EVP_RAND_get0_name(own)));
    Parameters(EVP_RAND_settable_ctx_params(own));
  });
  Kind<EVP_KEYMGMT>("provided-key", EVP_KEYMGMT_do_all_provided, EVP_KEYMGMT_names_do_all, [](EVP_KEYMGMT* own) {
    printf("\t%s", Text(EVP_KEYMGMT_get0_name(own)));
    Parameters(EVP_KEYMGMT_settable_params(own));
    Parameters(EVP_KEYMGMT_gen_settable_params(own));
  });
  Kind<EVP_KEYEXCH>("provided-exchange", EVP_KEYEXCH_do_all_provided, EVP_KEYEXCH_names_do_all, [](EVP_KEYEXCH* own) {
    printf("\t%s", Text(EVP_KEYEXCH_get0_name(own)));
    Parameters(EVP_KEYEXCH_settable_ctx_params(own));
  });
  Kind<EVP_SIGNATURE>("provided-signature", EVP_SIGNATURE_do_all_provided, EVP_SIGNATURE_names_do_all, [](EVP_SIGNATURE* own) {
    printf("\t%s", Text(EVP_SIGNATURE_get0_name(own)));
    Parameters(EVP_SIGNATURE_settable_ctx_params(own));
  });
  Kind<EVP_ASYM_CIPHER>("provided-encryption", EVP_ASYM_CIPHER_do_all_provided, EVP_ASYM_CIPHER_names_do_all, [](EVP_ASYM_CIPHER* own) {
    printf("\t%s", Text(EVP_ASYM_CIPHER_get0_name(own)));
    Parameters(EVP_ASYM_CIPHER_settable_ctx_params(own));
  });
  Kind<EVP_KEM>("provided-encapsulation", EVP_KEM_do_all_provided, EVP_KEM_names_do_all, [](EVP_KEM* own) {
    printf("\t%s", Text(EVP_KEM_get0_name(own)));
    Parameters(EVP_KEM_settable_ctx_params(own));
  });
  // What reads and writes keys has properties that say from what and to what.
  Kind<OSSL_DECODER>("provided-decoder", OSSL_DECODER_do_all_provided, OSSL_DECODER_names_do_all, [](OSSL_DECODER* own) {
    printf("\t%s", Text(OSSL_DECODER_get0_properties(own)));
    Parameters(OSSL_DECODER_settable_ctx_params(own));
  });
  Kind<OSSL_ENCODER>("provided-encoder", OSSL_ENCODER_do_all_provided, OSSL_ENCODER_names_do_all, [](OSSL_ENCODER* own) {
    printf("\t%s", Text(OSSL_ENCODER_get0_properties(own)));
    Parameters(OSSL_ENCODER_settable_ctx_params(own));
  });
  Kind<OSSL_STORE_LOADER>("provided-store", OSSL_STORE_LOADER_do_all_provided, OSSL_STORE_LOADER_names_do_all, [](OSSL_STORE_LOADER* own) { printf("\t%s\t", Text(OSSL_STORE_LOADER_get0_properties(own))); });
}

// A reason that every part knows comes with the same text from each: it stands here once, for the part 0.
void Errors() {
  for (int part = 0; part < 256; part++) {
    const char* name = ERR_lib_error_string(ERR_PACK(part, 0, 0));
    if (name != nullptr) printf("part\t%d\t%s\n", part, name);
  }
  for (unsigned long n = 1; n < 1ul << 20; n++) {
    const char* text = ERR_reason_error_string(ERR_PACK(0, 0, n));
    if (text != nullptr) printf("reason\t0\t%lu\t%s\n", n, text);
  }
  for (int part = 1; part < 256; part++) {
    for (unsigned long n = 1; n < 4096; n++) {
      const char* text = ERR_reason_error_string(ERR_PACK(part, 0, n));
      const char* common = ERR_reason_error_string(ERR_PACK(0, 0, n));
      if (text != nullptr && text != common) printf("reason\t%d\t%lu\t%s\n", part, n, text);
    }
  }
  // One that nobody knows comes with a text that has its number.
  for (int n = 0; n < 1000; n++) {
    const char* text = X509_verify_cert_error_string(n);
    if (strstr(text, "unknown certificate verification error") == nullptr) printf("verification\t%d\t%s\n", n, text);
  }
}

void Curves() {
  const size_t all = EC_get_builtin_curves(nullptr, 0);
  EC_builtin_curve* curves = static_cast<EC_builtin_curve*>(malloc(all * sizeof(EC_builtin_curve)));
  EC_get_builtin_curves(curves, all);
  for (size_t i = 0; i < all; i++) {
    EC_GROUP* group = EC_GROUP_new_by_curve_name(curves[i].nid);
    printf("curve\t%d\t", curves[i].nid);
    // A comment can have more than a line, and begin one with a tab: both stand here in words.
    for (const char* c = Text(curves[i].comment); *c != 0; c++) {
      const char own[] = {*c, 0};
      printf("%s", *c == '\n' ? "\\n" : *c == '\t' ? "\\t" : own);
    }
    printf("\t%s\t%d\t%d\t%d\n", Text(EC_curve_nid2nist(curves[i].nid)), EC_GROUP_get_degree(group), EC_GROUP_order_bits(group), EC_GROUP_get_asn1_flag(group));
    EC_GROUP_free(group);
  }
  free(curves);
}

// The cipher suites of TLS: first those that a context has by itself, in its order, and then all.
void Suites() {
  SSL_CTX* context = SSL_CTX_new(TLS_method());
  for (const char* what : {"suite-by-itself", "suite"}) {
    STACK_OF(SSL_CIPHER)* all = SSL_CTX_get_ciphers(context);
    for (int i = 0; i < sk_SSL_CIPHER_num(all); i++) {
      const SSL_CIPHER* own = sk_SSL_CIPHER_value(all, i);
      int room = 0;
      const int bits = SSL_CIPHER_get_bits(own, &room);
      printf("%s\t%x\t%s\t%s\t%s\t%d\t%d\t%d\t%d\t%d\t%d\n", what, SSL_CIPHER_get_protocol_id(own), SSL_CIPHER_get_name(own), SSL_CIPHER_standard_name(own), SSL_CIPHER_get_version(own), bits, room,
             SSL_CIPHER_get_kx_nid(own), SSL_CIPHER_get_auth_nid(own), SSL_CIPHER_get_cipher_nid(own), SSL_CIPHER_get_digest_nid(own));
    }
    SSL_CTX_set_security_level(context, 0);
    SSL_CTX_set_ciphersuites(context, "TLS_AES_256_GCM_SHA384:TLS_CHACHA20_POLY1305_SHA256:TLS_AES_128_GCM_SHA256:TLS_AES_128_CCM_SHA256:TLS_AES_128_CCM_8_SHA256");
    SSL_CTX_set_cipher_list(context, "ALL:COMPLEMENTOFALL:@SECLEVEL=0");
  }
  SSL_CTX_free(context);
}

}  // namespace

void calls() {
  AtFirst();
  Objects();
  ByName();
  Provided();
  Errors();
  Curves();
  Suites();
  ERR_clear_error();
}
