// Certificates for the calls in the files beside this one, made from their fields (RFC 5280, 4.1), each of which is octets by two digits each. Nobody has signed them.
#pragma once

#include <openssl/objects.h>
#include <openssl/x509.h>
#include <openssl/x509v3.h>

#include <ctime>

#include "said.h"

namespace {

unsigned char der[3000];
int at = 0;

int Digit(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

// Octets, each by two digits.
void Put(const char* digits) {
  for (int i = 0; digits[i] != 0; i += 2) der[at++] = static_cast<unsigned char>(Digit(digits[i]) * 16 + Digit(digits[i + 1]));
}

// A tag, and its length in front of all that comes until `Close`.
int Open(int tag) {
  der[at++] = static_cast<unsigned char>(tag);
  return at;
}
void Close(int from) {
  const int n = at - from;
  const int more = n < 128 ? 1 : n < 256 ? 2 : 3;
  for (int i = at - 1; i >= from; i--) der[i + more] = der[i];
  at += more;
  if (more == 1) der[from] = static_cast<unsigned char>(n);
  if (more == 2) der[from] = 0x81;
  if (more == 2) der[from + 1] = static_cast<unsigned char>(n);
  if (more == 3) der[from] = 0x82;
  if (more == 3) der[from + 1] = static_cast<unsigned char>(n >> 8);
  if (more == 3) der[from + 2] = static_cast<unsigned char>(n & 255);
}

// The fields of a certificate (4.1), each with its tag and its length, but for `name`, `validity` and `extensions`, which are what is inside of these.
struct Fields {
  const char* version = "a003020102";
  const char* serial = "020101";
  const char* inner = "300d06092a864886f70d01010b0500";
  // C=SE, O=Orgé, CN=a name
  const char* issuer = "310b3009060355040613025345310e300c060355040a0c054f7267c3a9310f300d0603550403130661206e616d65";
  const char* validity = "170d3236303130323033303430355a170d3336303130323033303430355a";
  const char* subject = "310b3009060355040613025345";
  // The base point of P-256.
  const char* key = "3059301306072a8648ce3d020106082a8648ce3d030107034200046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5";
  const char* identifiers = "";
  // It is one of a CA.
  const char* extensions = "300f0603551d130101ff040530030101ff";
  const char* inside = "";
  const char* outer = "300d06092a864886f70d01010b0500";
  const char* signature = "03050000112233";
  const char* more = "";
};

void Make(const Fields& own) {
  at = 0;
  const int whole = Open(0x30);
  const int inside = Open(0x30);
  Put(own.version);
  Put(own.serial);
  Put(own.inner);
  for (const char* name : {own.issuer, own.validity, own.subject}) {
    const int from = Open(0x30);
    Put(name);
    Close(from);
  }
  Put(own.key);
  Put(own.identifiers);
  if (own.extensions != nullptr) {
    const int outside = Open(0xa3);
    const int from = Open(0x30);
    Put(own.extensions);
    Close(from);
    Close(outside);
  }
  Put(own.inside);
  Close(inside);
  Put(own.outer);
  Put(own.signature);
  Put(own.more);
  Close(whole);
}

// A value: its tag, its length, and what is inside.
void Wrap(char* to, size_t size, const char* tag, const char* inside) {
  const int n = static_cast<int>(strlen(inside)) / 2;
  if (n < 128) snprintf(to, size, "%s%02x%s", tag, n, inside);
  if (n >= 128 && n < 256) snprintf(to, size, "%s81%02x%s", tag, n, inside);
  if (n >= 256) snprintf(to, size, "%s82%04x%s", tag, n, inside);
}

// A text of ASCII behind a tag.
void Word(char* to, size_t size, const char* tag, const char* text) {
  char digits[1000];
  digits[0] = 0;
  for (int i = 0; text[i] != 0; i++) snprintf(digits + 2 * i, 3, "%02x", static_cast<unsigned char>(text[i]));
  Wrap(to, size, tag, digits);
}

// The extensions of a certificate one after the other (4.2).
char extensions[6000];
void Extend(const char* id, const char* critical, const char* value) {
  char wrapped[3000];
  char both[3000];
  Wrap(wrapped, sizeof wrapped, "04", value);
  snprintf(both, sizeof both, "%s%s%s", id, critical, wrapped);
  const size_t at_ = strlen(extensions);
  Wrap(extensions + at_, sizeof extensions - at_, "30", both);
}

// The identifiers of extensions, as values.
const char* const kSubjectKey = "0603551d0e";
const char* const kKeyUsage = "0603551d0f";
const char* const kSubjectNames = "0603551d11";
const char* const kIssuerNames = "0603551d12";
const char* const kConstraints = "0603551d13";
const char* const kNameConstraints = "0603551d1e";
const char* const kIssuerKey = "0603551d23";
const char* const kExtendedUsage = "0603551d25";
const char* const kInformation = "06082b06010505070101";
const char* const kCritical = "0101ff";

// The certificate of some fields with the extensions that are there, or null.
X509* Certificate(const Fields& own) {
  Fields with = own;
  with.extensions = extensions[0] == 0 ? nullptr : extensions;
  Make(with);
  const unsigned char* p = der;
  return d2i_X509(nullptr, &p, at);
}

}  // namespace
