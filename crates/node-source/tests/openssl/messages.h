// How a key signs a whole message, for the files beside this one.
#pragma once

#include "keys.h"

namespace {

unsigned char signature[60000];

// A signature of a whole message with some parameters, the same each time, and who takes it.
void Fixed(EVP_PKEY* key, const char* digest, int n) {
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  EVP_PKEY_CTX* inner = nullptr;
  const int begun = EVP_DigestSignInit_ex(context, &inner, digest, nullptr, nullptr, key, All());
  N(begun);
  End();
  if (begun != 1) {
    EVP_MD_CTX_free(context);
    return;
  }
  size_t size = 0;
  N(EVP_DigestSign(context, nullptr, &size, counted, n));
  N(size);
  N(EVP_DigestSignUpdate(context, counted, n));
  End();
  size = sizeof signature;
  const int signedIt = EVP_DigestSign(context, signature, &size, counted, n);
  N(signedIt);
  if (signedIt == 1) Octets(signature, size);
  End();
  N(EVP_DigestSign(context, signature, &size, counted, n));
  End();
  EVP_MD_CTX_free(context);
  if (signedIt != 1) return;
  for (int i = 0; i < 4; i++) {
    context = EVP_MD_CTX_new();
    N(EVP_DigestVerifyInit_ex(context, nullptr, digest, nullptr, nullptr, key, All()));
    if (i == 3) signature[size / 2] ^= 1;
    N(EVP_DigestVerify(context, signature, i == 2 ? size - 1 : size, counted + (i == 1), n));
    End();
    EVP_MD_CTX_free(context);
  }
}

}  // namespace
