// What a new key says that is the same each time, for the files beside this one.
#pragma once

#include "keys.h"

namespace {

// The settings of a context, in the library's order.
void Settable(EVP_PKEY_CTX* context) {
  const OSSL_PARAM* all = EVP_PKEY_CTX_settable_params(context);
  if (all == nullptr) {
    S("nothing");
    return;
  }
  for (; all->key != nullptr; all++) {
    S(all->key);
    N(all->data_type);
  }
}

// What a new key says that is not its own number.
void New(EVP_PKEY* key) {
  N(key != nullptr);
  End();
  if (key == nullptr) return;
  N(EVP_PKEY_get_bits(key));
  N(EVP_PKEY_get_size(key));
  S(EVP_PKEY_get0_type_name(key));
  for (const char* name : {"n", "e", "d", "rsa-factor1", "rsa-factor2", "rsa-factor3", "rsa-factor4", "p", "q", "g", "priv", "pub", "qx", "order"}) {
    BIGNUM* own = nullptr;
    if (EVP_PKEY_get_bn_param(key, name, &own) != 1) continue;
    S(name);
    // A private number has fewer bits now and then, and a point's coordinate too.
    const bool isItsOwn = name[0] == 'q' && name[1] == 'x';
    if (name[0] != 'd' && name[0] != 'p' && !isItsOwn && name[0] != 'g') N(BN_num_bits(own));
    if (name[0] == 'p' && name[1] == 0) N(BN_num_bits(own));
    if (name[0] == 'e') N(static_cast<long>(BN_get_word(own)));
    BN_free(own);
  }
  for (const char* name : {"security-bits", "saltlen", "gindex", "priv_len", "validate-legacy"}) {
    int own = 0;
    if (EVP_PKEY_get_int_param(key, name, &own) != 1) continue;
    S(name);
    N(own);
  }
  for (const char* name : {"group", "encoding", "point-format", "digest", "mgf1-digest"}) {
    char own[40];
    size_t size = 0;
    if (EVP_PKEY_get_utf8_string_param(key, name, own, sizeof own, &size) != 1) continue;
    S(name);
    S(own);
  }
  ERR_clear_error();
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_check(context));
  N(EVP_PKEY_public_check(context));
  N(EVP_PKEY_private_check(context));
  EVP_PKEY_CTX_free(context);
  End();
}

// A key, or its domain, by a name and the parameters that are collected.
EVP_PKEY* Make(const char* kind, bool isWhole) {
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, kind, nullptr);
  const int begun = isWhole ? EVP_PKEY_keygen_init(context) : EVP_PKEY_paramgen_init(context);
  N(begun);
  if (count > 0) N(EVP_PKEY_CTX_set_params(context, All()));
  End();
  EVP_PKEY* key = nullptr;
  const int done = isWhole ? EVP_PKEY_keygen(context, &key) : EVP_PKEY_paramgen(context, &key);
  N(done);
  EVP_PKEY_CTX_free(context);
  return key;
}
void MakeOne(const char* kind, bool isWhole) {
  EVP_PKEY* key = Make(kind, isWhole);
  New(key);
  EVP_PKEY_free(key);
}

// A key whose domain or curve is that of another one.
void MakeLike(EVP_PKEY* other) {
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(other, nullptr);
  N(EVP_PKEY_keygen_init(context));
  EVP_PKEY* key = nullptr;
  N(EVP_PKEY_keygen(context, &key));
  EVP_PKEY_CTX_free(context);
  if (key != nullptr) N(EVP_PKEY_eq(key, other));
  New(key);
  EVP_PKEY_free(key);
}

}  // namespace
