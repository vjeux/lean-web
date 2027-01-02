// Keys of each kind: how they come of parameters, what they say, when two are the same, their copies, their halves as octets, and whether they are right.
#include "keys.h"

namespace {

void WithoutKind() {
  EVP_PKEY* none = EVP_PKEY_new();
  N(none != nullptr);
  Says(none);
  Halves(none);
  for (const char* name : {"RSA", "rsaEncryption", "ML-DSA-44", "nothing", "UNDEF"}) N(EVP_PKEY_is_a(none, name));
  EVP_PKEY* copy = EVP_PKEY_dup(none);
  N(copy != nullptr);
  N(EVP_PKEY_eq(none, none));
  N(EVP_PKEY_eq(none, nullptr));
  N(EVP_PKEY_dup(nullptr) == nullptr);
  End();
  N(EVP_PKEY_CTX_new(none, nullptr) == nullptr);
  End();
  N(EVP_PKEY_CTX_new(nullptr, nullptr) == nullptr);
  N(EVP_PKEY_CTX_new_from_name(nullptr, "nothing", nullptr) == nullptr);
  N(EVP_PKEY_CTX_new_from_name(nullptr, "RSA", "fips=yes") == nullptr);
  End();
  EVP_PKEY_free(copy);
  EVP_PKEY_free(none);
  EVP_PKEY_free(nullptr);
}

void Rsa() {
  Whole(Rsa1024("RSA", pair));
  Whole(Rsa1024("RSA", shown));
  Whole(Rsa1031("rsaEncryption", pair));
  Whole(Rsa512("RSA-PSS", pair));
  // What is missing, or too much.
  Begin();
  WithNumber("n", rsa512_n);
  Whole(Made("RSA", pair));
  Begin();
  WithNumber("n", rsa512_n);
  WithNumber("e", "03");
  WithNumber("d", rsa512_d);
  Whole(Made("RSA", pair));
  Begin();
  WithNumber("n", rsa512_n);
  WithNumber("e", "010001");
  WithNumber("d", rsa512_d);
  WithNumber("rsa-factor1", rsa512_p);
  Whole(Made("RSA", pair));
  // The factors without the rest, and the rest without one.
  Begin();
  WithNumber("n", rsa512_n);
  WithNumber("e", "010001");
  WithNumber("d", rsa512_d);
  WithNumber("rsa-factor1", rsa512_p);
  WithNumber("rsa-factor2", rsa512_q);
  Whole(Made("RSA", pair));
  Begin();
  WithNumber("n", rsa512_n);
  WithNumber("e", "010001");
  WithNumber("d", rsa512_d);
  WithNumber("rsa-factor1", rsa512_p);
  WithNumber("rsa-factor2", rsa512_q);
  WithNumber("rsa-exponent1", rsa512_dp);
  Whole(Made("RSA", pair));
  // A text where a number belongs.
  Begin();
  WithText("n", "12");
  WithNumber("e", "010001");
  Whole(Made("RSA", shown));
  // A modulus that is even, one that is a prime, and a pair that isn't one.
  Begin();
  WithNumber("n", "f0");
  WithNumber("e", "03");
  Whole(Made("RSA", shown));
  Begin();
  WithNumber("n", rsa512_p);
  WithNumber("e", "02");
  Whole(Made("RSA", shown));
  Whole(RsaKey("RSA", pair, rsa512_n, rsa512_d, rsa512_p, rsa512_q, rsa512_dq, rsa512_dp, rsa512_qi));
  Whole(RsaKey("RSA", pair, rsa512_n, rsa512_d, rsa512_q, rsa512_p, rsa512_dp, rsa512_dq, rsa512_qi));
}

// A key of five primes, whose numbers come back in another order than they went in.
const char five_n[] = "940518ad1fc9b4ebfb184dd550465e682961601418ebfef2ba306d4478371dcd2a8d16e152e58796964f2f5a6ffe3e85c0680e9d70115d47e50ad0513a348f6ad7";
const char five_d[] = "8cb7cb9dca7a97e53ff0fb0dad113346b54c5030c43bdda444b151b62fa209e72831223847c28993cde96ed03d3514d37aacbcc309ea484b4933beca001f570001";
const char five_p1[] = "da3251bce6f3dc56ad1fd48c61";
const char five_d1[] = "084527fbf4f50140f7c6e11381";
const char five_p2[] = "f08340193d541b8bfb46882e4d";
const char five_d2[] = "a31f51bd0c945bee8fe92179cd";
const char five_p3[] = "d6411d5bea92b149fc38555e91";
const char five_d3[] = "47b4210c3af3ff0b60b2c5b751";
const char five_p4[] = "ed2387c9a47703283e8ba1507d";
const char five_d4[] = "cc9a2851793e5a12020cf54cfd";
const char five_p5[] = "ee6e35d88ce1ee4204c6ff7edf";
const char five_d5[] = "22c318c0a8d1abde1e3a3137fb";
const char five_c1[] = "8e4186c1ddd800c5c404b4cfdb";
const char five_c2[] = "a8125dbd8bef5ef74846fc1a66";
const char five_c3[] = "232dcbfbc838aa215e78ecf205";
const char five_c4[] = "65e61ef00266b1a5d35d425370";

void FivePrimes() {
  for (bool isWhole : {true, false}) {
    Begin();
    WithNumber("n", five_n);
    WithNumber("e", "010001");
    WithNumber("d", five_d);
    WithNumber("rsa-factor1", five_p1);
    WithNumber("rsa-factor2", five_p2);
    WithNumber("rsa-factor3", five_p3);
    WithNumber("rsa-factor4", five_p4);
    WithNumber("rsa-factor5", five_p5);
    WithNumber("rsa-exponent1", five_d1);
    WithNumber("rsa-exponent2", five_d2);
    WithNumber("rsa-exponent3", five_d3);
    WithNumber("rsa-exponent4", five_d4);
    WithNumber("rsa-exponent5", five_d5);
    WithNumber("rsa-coefficient1", five_c1);
    WithNumber("rsa-coefficient2", five_c2);
    WithNumber("rsa-coefficient3", five_c3);
    WithNumber("rsa-coefficient4", isWhole ? five_c4 : five_c3);
    EVP_PKEY* key = Made("RSA", pair);
    End();
    for (const char* name : {"rsa-factor3", "rsa-factor4", "rsa-factor5", "rsa-exponent3", "rsa-exponent4", "rsa-exponent5", "rsa-coefficient2", "rsa-coefficient3", "rsa-coefficient4"}) {
      BIGNUM* own = nullptr;
      if (EVP_PKEY_get_bn_param(key, name, &own) != 1) continue;
      S(name);
      Number(own);
      BN_free(own);
    }
    End();
    // What it says is what another key can be made of.
    EVP_PKEY* copy = EVP_PKEY_dup(key);
    N(EVP_PKEY_eq(key, copy));
    EVP_PKEY_free(copy);
    Checks(key);
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
    N(EVP_PKEY_sign_init(context));
    unsigned char signature[80];
    size_t size = sizeof signature;
    N(EVP_PKEY_sign(context, signature, &size, counted, 20));
    Octets(signature, size);
    EVP_PKEY_CTX_free(context);
    End();
    EVP_PKEY_free(key);
  }
}

// The restrictions of a key for RSASSA-PSS.
void Restrictions() {
  for (const char* digest : {"SHA2-256", "SHA1", "MD5", "nothing"}) {
    Begin();
    WithNumber("n", rsa1024_n);
    WithNumber("e", "010001");
    WithText("digest", digest);
    WithText("mgf1-digest", "SHA512");
    WithInteger("saltlen", 17);
    Whole(Made("RSA-PSS", shown));
  }
  Begin();
  WithNumber("n", rsa1024_n);
  WithNumber("e", "010001");
  WithInteger("saltlen", 17);
  Whole(Made("RSA", shown));
}

}  // namespace

void calls() {
  Count();
  WithoutKind();
  Rsa();
  FivePrimes();
  Restrictions();
}
