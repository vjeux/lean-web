// Errors, objects, parameters and memory: what the pages leave open.
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/objects.h>
#include <openssl/params.h>

#include <cstring>
#include <pthread.h>

#include "said.h"

namespace {

// A line that an error is printed in begins with the number of the thread, which is another one in each run.
int Print(const char* line, size_t size, void* data) {
  const char* colon = strchr(line, ':');
  printf("[%d]%.*s|", static_cast<int>(colon - line), static_cast<int>(size - (colon - line) - 1), colon);
  return data == nullptr ? 1 : 0;
}

void Texts() {
  for (unsigned long e : {0ul, 0x3080FFFul, 0x80000000ul, 0x308010Cul, 0x6000064ul, 0x1C80006Bul, 0x80000002ul, 0x80001234ul, 0x3000FFFul, 0x7F000001ul, 0x1E08010Cul, 0x0B080003ul}) {
    printf("error %lx", e);
    N(ERR_GET_LIB(e));
    N(ERR_GET_REASON(e));
    S(ERR_lib_error_string(e));
    S(ERR_reason_error_string(e));
    End();
    char out[256];
    ERR_error_string_n(e, out, sizeof out);
    const size_t whole = strlen(out);
    for (size_t room : {whole + 2, whole + 1, whole, size_t{30}, size_t{8}, size_t{2}, size_t{1}, size_t{0}}) {
      char less[256] = "?";
      ERR_error_string_n(e, less, room);
      S(less);
      printf("|");
    }
    End();
  }
}

// Lines of more than there is room for, the number of the thread at their beginning, and an error without a number, which ends them.
int Measure(const char* line, size_t size, void*) {
  const unsigned long own = pthread_self();
  unsigned char bytes[8];
  memcpy(bytes, &own, 8);
  char number[17];
  for (int i = 0; i < 8; i++) snprintf(number + 2 * i, 3, "%02X", bytes[i]);
  N(strncmp(line, number, 16) == 0);
  N(size);
  N(line[size - 1] == '\n');
  printf("%.20s", line + 16);
  return 1;
}

void Long() {
  char name[5000];
  for (size_t n : {3000, 3900, 4000, 4090, 4900}) {
    memset(name, 'n', n);
    name[n] = 0;
    S("long");
    for (int i = 0; i < 2; i++) {
      ERR_new();
      ERR_set_debug(i == 0 ? name : "a", 3, i == 1 ? name : "b");
      ERR_set_error(ERR_LIB_EVP, 100, "%s", "text");
    }
    ERR_print_errors_cb(Measure, nullptr);
    End();
  }
  for (size_t n : {1023, 1024}) {
    memset(name, 'n', n);
    name[n] = 0;
    ERR_new();
    ERR_set_error(ERR_LIB_EVP, 100, "%s", name);
    ERR_print_errors_cb(Measure, nullptr);
    End();
  }
  S("no number");
  ERR_raise(ERR_LIB_EVP, 100);
  ERR_new();
  ERR_raise(ERR_LIB_EVP, 101);
  ERR_print_errors_cb(Measure, nullptr);
  N(ERR_peek_error());
  End();
  ERR_new();
  ERR_raise(ERR_LIB_EVP, 102);
  N(ERR_get_error());
  N(ERR_get_error());
  N(ERR_get_error());
  End();
  S("bits");
  for (int n : {0x12345678, 0x7FFFFFFF, 0x800000, 0x40000, -5}) {
    for (int part : {ERR_LIB_SYS, ERR_LIB_EVP, 0, 300, -1}) {
      ERR_raise(part, n);
      char out[256];
      const unsigned long own = ERR_get_error();
      ERR_error_string_n(own, out, sizeof out);
      S(out);
    }
  }
  End();
}

// The errors of the system, whose texts are those of C's library.
void OfSystem() {
  for (int n = -1; n < 140; n++) {
    printf("system %d", n);
    S(strerror(n));
    ERR_raise(ERR_LIB_SYS, n);
    End();
  }
}

void Marks() {
  S("marks");
  N(ERR_set_mark());
  N(ERR_pop_to_mark());
  ERR_raise(ERR_LIB_EVP, 100);
  N(ERR_set_mark());
  N(ERR_peek_error());
  N(ERR_peek_last_error());
  N(ERR_set_mark());
  ERR_raise(ERR_LIB_PROV, 101);
  ERR_raise(ERR_LIB_PROV, 102);
  N(ERR_pop_to_mark());
  N(ERR_peek_last_error());
  ERR_raise(ERR_LIB_PROV, 102);
  N(ERR_peek_last_error());
  N(ERR_pop_to_mark());
  N(ERR_peek_last_error());
  N(ERR_pop_to_mark());
  N(ERR_peek_last_error());
  End();
}

void Printed() {
  S("printed");
  for (int i = 0; i < 2; i++) {
    int data = 0;
    ERR_new();
    ERR_set_debug("file.c", 12, "a_function");
    ERR_set_error(ERR_LIB_EVP, 100, "%s and %d", "a text", 7);
    ERR_new();
    ERR_set_debug("other.c", 3, nullptr);
    ERR_set_error(ERR_LIB_SYS, 2, nullptr);
    ERR_new();
    ERR_set_error(ERR_LIB_EVP, ERR_R_UNSUPPORTED, nullptr);
    ERR_print_errors_cb(Print, i == 0 ? nullptr : &data);
    End();
  }
}

// How many there is room for: the earliest ones go, and a mark with them.
void Room() {
  S("room");
  ERR_raise(ERR_LIB_EVP, 1);
  ERR_set_mark();
  for (int i = 2; i <= 20; i++) ERR_raise(ERR_LIB_EVP, i);
  End();
  ERR_raise(ERR_LIB_EVP, 1);
  ERR_set_mark();
  for (int i = 2; i <= 20; i++) ERR_raise(ERR_LIB_EVP, i);
  N(ERR_pop_to_mark());
  End();
  for (int i = 1; i <= 3; i++) ERR_raise(ERR_LIB_EVP, i);
  N(ERR_get_error());
  N(ERR_get_error());
  ERR_clear_error();
  N(ERR_get_error());
  End();
}

void Objects() {
  for (const char* name : {"SHA256", "sha256", "RSA-SHA256", "prime256v1", "nope", "", "UNDEF", "CN"}) {
    S(name);
    N(OBJ_sn2nid(name));
    End();
  }
  for (int n : {-1, 0, 1, 6, 13, 672, 714, 1019, 5000}) {
    S("object");
    N(n);
    ASN1_OBJECT* own = OBJ_nid2obj(n);
    N(own == OBJ_nid2obj(n));
    N(own == nullptr);
    S(OBJ_nid2sn(n));
    S(OBJ_nid2ln(n));
    End();
    if (own == nullptr) continue;
    N(OBJ_obj2nid(own));
    N(OBJ_length(own));
    for (int room : {80, 10, 1}) {
      for (int numbers = 0; numbers < 2; numbers++) {
        char out[80] = "?";
        N(OBJ_obj2txt(out, room, own, numbers));
        S(out);
      }
    }
    N(OBJ_obj2txt(nullptr, 0, own, 1));
    End();
  }
}

void Parameters() {
  int n = 3;
  size_t size = 4;
  uint32_t small = 5;
  uint64_t large = 6;
  char word[] = "word";
  S("parameters");
  const OSSL_PARAM all[] = {
      OSSL_PARAM_construct_int("int", &n),
      OSSL_PARAM_construct_size_t("size", &size),
      OSSL_PARAM_construct_uint32("small", &small),
      OSSL_PARAM_construct_uint64("large", &large),
      OSSL_PARAM_construct_utf8_string("text", word, 0),
      OSSL_PARAM_construct_utf8_string("part", word, 2),
      OSSL_PARAM_construct_octet_string("bytes", word, 3),
      OSSL_PARAM_construct_octet_string("none", nullptr, 0),
      OSSL_PARAM_construct_utf8_string("no text", nullptr, 0),
      OSSL_PARAM_construct_end(),
  };
  for (const OSSL_PARAM& own : all) {
    S(own.key);
    N(own.data_type);
    N(own.data_size);
    N(own.return_size);
    N(own.data == nullptr);
  }
  N(OSSL_PARAM_modified(all));
  for (const char* name : {"int", "text", "INT", "nope", ""}) {
    const OSSL_PARAM* own = OSSL_PARAM_locate_const(all, name);
    N(own == nullptr ? -1 : own - all);
  }
  N(OSSL_PARAM_locate_const(nullptr, "int") == nullptr);
  End();
}

void Memory() {
  S("memory");
  N(OPENSSL_malloc(0) == nullptr);
  N(OPENSSL_zalloc(0) == nullptr);
  N(OPENSSL_memdup("ab", 0) == nullptr);
  N(OPENSSL_memdup(nullptr, 3) == nullptr);
  N(OPENSSL_realloc(nullptr, 0) == nullptr);
  N(OPENSSL_realloc(OPENSSL_malloc(4), 0) == nullptr);
  N(OPENSSL_secure_zalloc(0) == nullptr);
  N(CRYPTO_memcmp("ab", "ab", 2));
  N(CRYPTO_memcmp("ab", "ac", 2) != 0);
  N(CRYPTO_memcmp("ab", "ac", 1));
  N(CRYPTO_memcmp("ab", "ac", 0));
  N(CRYPTO_secure_malloc_initialized());
  void* p = OPENSSL_secure_zalloc(10);
  N(CRYPTO_secure_allocated(p));
  OPENSSL_secure_clear_free(p, 10);
  OPENSSL_clear_free(OPENSSL_malloc(3), 3);
  OPENSSL_clear_free(nullptr, 0);
  char* copy = static_cast<char*>(OPENSSL_memdup("abc", 4));
  copy = static_cast<char*>(OPENSSL_realloc(copy, 8));
  S(copy);
  OPENSSL_cleanse(copy, 2);
  N(copy[0]);
  N(copy[2]);
  OPENSSL_free(copy);
  End();
}

}  // namespace

void calls() {
  Texts();
  Long();
  OfSystem();
  Marks();
  Printed();
  Room();
  Objects();
  Parameters();
  Memory();
}
