// Memory: none for no bytes and when there is no more, the heap for secrets with its chunks that are halved and joined again, and the stacks.
#include <openssl/bio.h>
#include <openssl/buffer.h>
#include <openssl/crypto.h>
#include <openssl/err.h>
#include <openssl/objects.h>
#include <openssl/stack.h>

#include "said.h"

namespace {

void Plain() {
  S("plain");
  N(OPENSSL_malloc(0) == nullptr);
  N(OPENSSL_zalloc(0) == nullptr);
  End();
  N(OPENSSL_malloc(size_t{1} << 60) == nullptr);
  End();
  N(OPENSSL_zalloc(size_t{1} << 60) == nullptr);
  End();
  N(OPENSSL_memdup(nullptr, 3) == nullptr);
  N(OPENSSL_memdup("abc", 0) == nullptr);
  N(OPENSSL_memdup("abc", 0x7FFFFFFF) == nullptr);
  End();
  char* own = static_cast<char*>(OPENSSL_memdup("abcdef", 6));
  Bytes(reinterpret_cast<unsigned char*>(own), 6);
  own = static_cast<char*>(OPENSSL_realloc(own, 4));
  Bytes(reinterpret_cast<unsigned char*>(own), 4);
  own = static_cast<char*>(OPENSSL_realloc(own, 100));
  Bytes(reinterpret_cast<unsigned char*>(own), 4);
  N(OPENSSL_realloc(own, size_t{1} << 60) == nullptr);
  End();
  N(OPENSSL_realloc(own, 0) == nullptr);
  OPENSSL_free(nullptr);
  OPENSSL_clear_free(nullptr, 3);
  OPENSSL_clear_free(OPENSSL_zalloc(5), 5);
  char text[] = "abcdef";
  OPENSSL_cleanse(text + 1, 3);
  Bytes(reinterpret_cast<unsigned char*>(text), 7);
  End();
  S("compare");
  for (size_t n : {0, 1, 2, 3, 15, 16, 17, 20}) N(CRYPTO_memcmp("aBcdefghijklmnopqrstuvwxyz", "aXcdefghijklmnopqrstuvwxyz", n));
  for (size_t n : {0, 1, 2, 3, 15, 16, 17, 20}) N(CRYPTO_memcmp("abcdefghijklmnopqrstuvwxyz", "abcdefghijklmnopqrstuvwxyz", n));
  End();
}

// What is in use behind each step, and whether there was room. Without that heap nobody may ask what is in use: the process ends.
void* Take(size_t n) {
  void* own = OPENSSL_secure_zalloc(n);
  N(own != nullptr);
  N(CRYPTO_secure_used());
  return own;
}
void Give(void* own, size_t n) {
  OPENSSL_secure_clear_free(own, n);
  N(CRYPTO_secure_used());
}

void Secrets() {
  S("no heap");
  N(CRYPTO_secure_malloc_initialized());
  void* before = OPENSSL_secure_zalloc(5);
  N(CRYPTO_secure_allocated(before));
  N(OPENSSL_secure_zalloc(0) == nullptr);
  End();
  S("heap");
  N(CRYPTO_secure_malloc_init(64, 32));
  N(CRYPTO_secure_malloc_initialized());
  N(CRYPTO_secure_malloc_init(1024, 0) > 0);
  N(CRYPTO_secure_malloc_init(2048, 0));
  N(CRYPTO_secure_malloc_initialized());
  N(CRYPTO_secure_used());
  N(CRYPTO_secure_allocated(before));
  N(CRYPTO_secure_allocated(nullptr));
  Give(before, 5);
  Give(nullptr, 5);
  End();
  void* all[20] = {};
  S("sizes");
  int i = 0;
  for (size_t n : {0, 1, 16, 17, 33, 100, 128, 129}) {
    all[i] = Take(n);
    N(CRYPTO_secure_allocated(all[i]));
    N(CRYPTO_secure_allocated(static_cast<char*>(all[i]) + 15));
    i++;
  }
  End();
  N(Take(200) == nullptr);
  End();
  N(Take(1025) == nullptr);
  End();
  for (int k : {3, 0, 2, 1, 6, 4, 5, 7}) Give(all[k], 7);
  N(Take(1024) == nullptr);
  End();
  // Halves that lie beside each other but were not cut from one chunk stay apart.
  S("halves");
  void* whole = Take(1);
  End();
  for (i = 0; i < 9; i++) all[i] = Take(64);
  End();
  for (int k : {1, 2, 4}) Give(all[k], 64);
  all[1] = Take(128);
  End();
  for (int k : {3, 5, 0}) Give(all[k], 64);
  for (size_t n : {256, 128, 128, 256}) {
    void* own = Take(n);
    N(own != nullptr);
    if (own != nullptr && n == 256) Give(own, n);
  }
  End();
  OPENSSL_secure_clear_free(whole, 1);
  N(CRYPTO_secure_used());
  End();
}

// A BIO on that heap: what it has grows with what is written, and there is an end.
void InBio() {
  S("BIO");
  const size_t before = CRYPTO_secure_used();
  BIO* bio = BIO_new(BIO_s_secmem());
  N(CRYPTO_secure_used() - before);
  char text[40];
  memset(text, 't', sizeof text);
  for (int n : {1, 20, 3, 40, 40, 40, 40, 40, 40, 40}) {
    N(BIO_write(bio, text, n));
    N(CRYPTO_secure_used() - before);
    N(BIO_pending(bio));
  }
  End();
  BUF_MEM* memory = nullptr;
  N(BIO_get_mem_ptr(bio, &memory));
  N(CRYPTO_secure_allocated(memory->data));
  N(memory->flags);
  BIO_free_all(bio);
  N(CRYPTO_secure_used() - before);
  End();
}

int ended = 0;
void Finish(void* own) {
  ended++;
  printf("|%s", static_cast<char*>(own));
}

void Stacks() {
  S("stacks");
  OPENSSL_STACK* stack = OPENSSL_sk_new_null();
  char a[] = "a", b[] = "b", c[] = "c", d[] = "d";
  N(OPENSSL_sk_num(stack));
  N(OPENSSL_sk_num(nullptr));
  N(OPENSSL_sk_push(nullptr, a));
  N(OPENSSL_sk_pop(stack) == nullptr);
  N(OPENSSL_sk_pop(nullptr) == nullptr);
  N(OPENSSL_sk_value(nullptr, 0) == nullptr);
  N(OPENSSL_sk_delete(nullptr, 0) == nullptr);
  for (char* p : {a, static_cast<char*>(nullptr), b, c, d, a, b, c, d}) N(OPENSSL_sk_push(stack, p));
  End();
  for (int i : {0, 1, 8, 9, -1}) {
    char* own = static_cast<char*>(OPENSSL_sk_value(stack, i));
    S(own);
  }
  for (int i : {3, 0, 6, 6, -1, 2}) {
    char* own = static_cast<char*>(OPENSSL_sk_delete(stack, i));
    S(own);
    N(OPENSSL_sk_num(stack));
  }
  S(static_cast<char*>(OPENSSL_sk_pop(stack)));
  End();
  OPENSSL_sk_pop_free(stack, Finish);
  OPENSSL_sk_pop_free(nullptr, Finish);
  N(ended);
  End();
}

// Three objects have the short name NULL.
void Objects() {
  S("objects");
  for (const char* name : {"NULL", "null", "UNDEF", "", "sha256", "SHA256", "AES-128-GCM", "id-aes128-GCM", "sha256 "}) N(OBJ_sn2nid(name));
  for (int n : {0, -1, 1323, 404, 100000}) {
    N(OBJ_nid2obj(n) != nullptr);
    S(OBJ_nid2sn(n));
  }
  End();
  N(OBJ_obj2nid(nullptr));
  End();
  char out[20];
  for (int size : {20, 4, 1, 0}) {
    for (int onlyNumbers : {0, 1}) {
      memset(out, 'x', sizeof out);
      N(OBJ_obj2txt(out, size, OBJ_nid2obj(NID_sha256), onlyNumbers));
      Bytes(reinterpret_cast<unsigned char*>(out), 20);
    }
  }
  N(OBJ_obj2txt(nullptr, 20, OBJ_nid2obj(NID_sha256), 1));
  N(OBJ_obj2txt(out, 20, nullptr, 1));
  N(OBJ_obj2txt(out, 20, OBJ_nid2obj(0), 0));
  End();
}

}  // namespace

void calls() {
  Plain();
  Secrets();
  InBio();
  Stacks();
  Objects();
}
