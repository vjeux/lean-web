// Keys of each kind for the files beside this one, made once with the pinned release, and how a key comes of parameters.
#pragma once

#include <openssl/bn.h>
#include <openssl/dh.h>
#include <openssl/dsa.h>
#include <openssl/evp.h>
#include <openssl/params.h>
#include <openssl/rsa.h>

#include "said.h"

namespace {

const char rsa1024_n[] = "dc4fd5e4bd61b0c53bcad9d23b9394f44d11e032ea446d03fe93408b9dc60fb2d82f442df826bb1446059b60713a1661eb2146e137b5e4f9093c43c58bcb0f2d9aea81e05c169f4e00c0331a9be8c356ad4d23b70910853dc0abddc023ba414443ff823db1f91eea3d739b1b5f40a539fb1d2011f16bd6aacd9ce96a1c85ff67";
const char rsa1024_e[] = "010001";
const char rsa1024_d[] = "94232e7cbf06c818e70a900a77bad586aba7e06bfbf004a991ed2b9275852f1b1f9830ad0455eea7442a12fef7438ab74ea63285cfb304029c3e2487d966b18dc63e13f71cd8c0720433a8ec2dfedf19136baf1f7b998d8a8b1eff5f037cd0315b87900d8254139dd838f21209700ab43ca4bfe382fca328a7be08b1ce5c3001";
const char rsa1024_p[] = "f4cc665c187b5b10ea29845e6b3ec4ccc81749f455c739f2647ff9a9766153926825d2a3b58ed19e364ec8465678967d2378ec7dce25a02832d7b20c8b279767";
const char rsa1024_q[] = "e66498c5488424c9c95df2a72aa5307e51f4eaa1407571ba772e850db84f836f69c8d465bd8c8c5d144928c50fbd981908d4424f4355caefdf792fdc5b355801";
const char rsa1024_dp[] = "9a63d366e015e4905d6ec3ca1ccf60a55ac8bd5eb93ec64026bc43c46a21e5e85f81034136bf955ab81ba5da1ead3d143d6c05932e91b259c7ff1b8f27b0579f";
const char rsa1024_dq[] = "978e1f2ccfca158523d08839cd04c344a5570e2d2b00d6e2495a31ae57cafe7400cb5a64deeea0baee083e287b7545a35a3a7eb03364314ddfdc914e4c356801";
const char rsa1024_qi[] = "c849850d5314569da5c30d24b62aa7f40290affc74736f84094a02d927415f8eabce6e898efbf30f911a59e0e63cf664c0a1f0b480e5178ae096dd2d226b7ab8";
const char rsa1031_n[] = "513d828d1c60a9d9df5561e3fc351eacd48f63939eab4572e45614afc9f91e6796b01fa316e8dbddb9e15d659524911154c27f8e920693e5882d1bd8337c4186285584291e9c421358c0598d6edf81b5ead7f5006d91e4d952de167641b968df88b302a3cf50b4aa577794663dc6660f5c81c3eebb06f25c8c1778c6b8e2694d71";
const char rsa1031_e[] = "010001";
const char rsa1031_d[] = "1cd647a40d41a6a8e6a4a925c31d9bf0df56b292f0cc7ccf668bc3b60e6c764570f0bd9a2784aa9ecedf5746baa50b356aafcb9570f212c7740a070b3c634be2eb4ac01ec2127424ce8ccc4fa32e93e6b82da08dfc38966cfd272b7ed885c4c441862094914f17d184a7179bd6303071ee69a3316a85ca26402d65f6efe3134ddd";
const char rsa1031_p[] = "0d2ca353b3fcba5b0b11471587016e0560e2f66e0dfa86e4f7fe11347f2f989e46706bb2186d8f1bcf82de9bd2c3f2f5f0bd19ba6b32659c14d08cda59e60aa677";
const char rsa1031_q[] = "062aa26bc52d7cb3932906d21ae1e7d53fd653d9c612209083cf7936509f7a76794fd9596c47a3a9a9c9cfb2410f4bc74e64040b99131a833b94b8f7e4fd1add57";
const char rsa1031_dp[] = "022a581e25f3605e1e8f9473816146c833889aa0b4437d709d227189836e3b53a89849db581089f9343e7a807a4022eb31caa333f4f2afa8dbf2fb73d85aeb5d39";
const char rsa1031_dq[] = "04b0565febc5f293f8c9b14e00f2d4fce95566dca827106bd24de7b4cd08f66d2f40efdb76e1e22817da43fb1e4d2b299909a3a9cdf320adb898152d2908eb6c71";
const char rsa1031_qi[] = "052dd471a27612fdae867f3d6175b000e7daafd7242ee530027e1647ac8669baab271ec8b505838041afabf661b5f8fa0a5cbf184806e09d89e897226a63329fd5";
const char rsa512_n[] = "9db60b016ef877551bb3ab1e9efb0f67fa8dccfc35debc5d443e9e92cb83cec4746d58581f25ef4cdc0b7cd0fe1d50896609b6bcf4740907cd1d0a55d3caa357";
const char rsa512_e[] = "010001";
const char rsa512_d[] = "89167f748c886ffa4bed1e36accce0f46a27ae6221556e78c7e482a46941368dd2a9e60ade7abaf4d2f495323283b78f97e83880e0b1444c301db34e2fb3f131";
const char rsa512_p[] = "cb57c00ae88dacf7c0bf95645c29b7a5d37726f00cd7545fdfef30c8928c956f";
const char rsa512_q[] = "c68d38d4cc7ab13717bd7412be6cc27000ac136a4e032b67434dc91ad8adec99";
const char rsa512_dp[] = "afcb3319bb27108c3834e9209494f4520659926e218bdf43ebc34bf77acad33d";
const char rsa512_dq[] = "8a2be6dbb7bcbe2c8fb9c8d7ee6ab358cc2ef387ebe82ac13ec617e835d7bb29";
const char rsa512_qi[] = "5b8513c2f854719457a89befdb7ab91a91aa75ba453b60b4ff404b025b68933e";
const char p256_d[] = "fc0c542562fa63c814bc88dc6fa68ee2815cc3432c5f94009b61ef1bc0258384";
const char p256_pub[] = "04ea09238cd87b976ce683121bbff728b62c1a21b2799dad281c7ed52d7bbc65475d3922b7ba8a4b11e977e2e532ec5e323409f2363e98cdc890c0d7180e890560";
const char p384_d[] = "48c43f3ba9446babe83858313cd4577c4928eecca1afc82c633e641e76ffed2d80abe14b5a073190ae9a9a79fc40025a";
const char p384_pub[] = "0419bc011a9113ec16a9f45b1072ae39444feb2e1f81c18b9477a9f2860a5ec22816e02867a23578cc3891e50b9fad399e3f9f91d4398d5cc3470e11780e4179c9350855f02e4e545911a941cceed06f034c47b3d77adfb9b71a1efec3c6746f86";
const char p521_d[] = "008011c7db457f77244dce3008035e3e6c8fb2728030d07b3ace77716088c72a9b1c43a14fb20d406cb0f01461c97d53a04267361501e6fa2eddbe065f42ff9907a0";
const char p521_pub[] = "040072914c9d1f083e13525664b48fedee5e6f98a4f56bc872cd298e518732d547d3eb71e7df1790aacba164c88389116956dbbf9cedc1635d49c9351d23989e8ef5440057edf39897f8b1bb541ac7d4ae1bdc3d668890ea43724d05f10390d3fe8b249fc524a7e6c3d9ac29c70d04e5ed1bb15abcf076884f6f524ced1ea7b292a418df90";
const char k256_d[] = "d46fa96669f14ae417296f11179d31f4ba60312b099693731f8693b22fa7c9a6";
const char k256_pub[] = "043f519cb712614f5fbec8ebd7b60eb7ab857747400f63e2885281ac92f5a4ef5b404875fe4bb8b037e4b37fb9ef532fab5584a05d4e698ea99d6b183465b2de1c";
const char x255191_d[] = "f84c1d4b3ea4a24aa7453ed4ffa470b74f3c7542a2df94fb7a8a2192c5cccf45";
const char x255191_x[] = "67e91c8a4ba4c6d42aca16926724ec18428607d65fa4b89bb1c17fba17f1892f";
const char x255192_d[] = "20a9800a538f915edde28bc344ab3d2d008939bd87ecdd54f3fe39033c27c151";
const char x255192_x[] = "56ee1c69ea451b1b234b7bac81b5abbb0a88b725a3a514b192012c0e3802416c";
const char x4481_d[] = "5095add536e797c287f18a92e2feba13d9b94876a96e1ed0af6d439db899f1425bbd91370dd0367e7a30f8751b568baca79514ed6123e9dc";
const char x4481_x[] = "58dee9ae7e63c1fcb34e7bd95ff98e7746fad6e5bc73b4388b7c918fe9844953ffae1625b49846622046b90f5e8489b8c973225daf4f3041";
const char x4482_d[] = "4cf4e0c13dc306ae15470dd950a66dc501cf0a34263c916951389136b6d46bda214bd7ec40b32f49a15a3ef720dadc5adb97be02f9e78bb5";
const char x4482_x[] = "ecb5ab9e840ccff9bf4395f58a76b7c2112df6264c9c75b10758d445e79e00d0985ae9b41c9c356e77ffcb793c7b8c3238a5325fe8bcde5e";
const char ed255191_d[] = "270681c879781f56f18c7360e5b7ae64aad3c8ffdfb467274ca9c01fc2975b34";
const char ed255191_x[] = "be853846459842a2635fe13d8a73843d042207f511f98fd092075281250f22f9";
const char ed255192_d[] = "c1755d03efea1b9c0b4450d4d43878f5cca8e1a403e889d05bdd5b7955810a11";
const char ed255192_x[] = "8ccb8aefa1cf5f6c008ebb4cc47988bb4467a0d8d85a489b9491cabcc8999737";
const char ed4481_d[] = "488b000eb412bda135ded0f23fe45eb1abdae9ddbb8628301ab786d0c789fe743288ab54328d99bb2b8dbb5b995e928d1c6e7c1144179c9268";
const char ed4481_x[] = "8597fd1976692b914c251fe23c4ce3d649bbcdbf0d7b49d9b5ef5b00d1a7ef319bf3d05eeb0275909624ae2c107ed0eb33d9a091fa00d3ef80";
const char ed4482_d[] = "b6bb7ed1553b36c7c4a8e4d252c520fd0a461881e8228c785bb2787b58d917d056461f89d05f17f85982eb245e3e82ad407e15a0dc5d3fb677";
const char ed4482_x[] = "4519d2fd21ef454cc69e253302dce44ecc463c6401957df4d196cf396c1284748327d47b05c91793000ae917b6d4f699a2f82dc1ec0ccece00";
const char dsa1024_p[] = "ec6184c3060c23744a6966a313c2db0b581c9408bc34294782c72b7f759087919b14bd830a06d4d0e2b3b35c1d1545674e5f8c68d1f8425c2f4f821313eeb36101820088968bcb18d1ce2d8f172f8e9f7e04893cb6e78a1f831abc85acb94ed3344e1b180ea972ee556c670492de2207a991b804b83d20e61b83241db36b1b13";
const char dsa1024_q[] = "ab34859c5468443ed418c26eda80c4fa6b1aca55";
const char dsa1024_g[] = "e75d75309e73d5962490cd19330aea17ac2a55d6478d67523945920bf94280013701b39fd0bffec9a2bfa7a2a9080c7814e4e4515c5df7fe176921f3b4de6b259fe23c0851457c35528659ce21c7d52db7ff084962b9413f66459dcfbb5a1beb5a4aae186231df6ff3f0cb5fe2bf7ff46e3bf7011a3bc3815c6db3f848fb03ee";
const char dsa1024_x[] = "9cfe9325d01f17781e492a5f95bddb28b07b5b06";
const char dsa1024_y[] = "7bf13592746f2e316e2f99d1c97dccb22f2b5c617bab0af94593098644c556917c5f5d6a7d03e627ae6b636e265fcce12b260abb4b376f6cad6457cfecf4676f43645ed76775770e455248276b763ebd5851cff442e7253784a4a632bb47c13b8aadc073ab29bfc943b3bd507e80e3af194b9f2523d48a26156ce5c9ba6c6fce";
const char dsa2048_p[] = "dd89a328c099c60631788a519687cdf772dba6176dd2f1e378fca06e920212e443d15f0e8988b9254ed572f204de77ec88dffd92a9d0f9846c0a51c9807423f5c9214a6693a5867058e9763d713e6802bf2f1a503eab411e0a8606b4ab6c2c7e6bf2b3eb56a77e27eed1a4398c01cd6b14ba84159fe4491e4eaf979653a8d87f292441624fe83af550744e7389e44878076f5df532cab72bf227e0ba0ad8cf8a8275b5ec35048d6870475c60a6ae01afee54a65308717382020b3ab5763c7b952c6597635631d467ba2b3d9f917d47ecb86fb9637917583948d4fce86dd33909cdcc3eba34ffef494ffa902736899063789b698026ba5f767577931d54bb78ab";
const char dsa2048_q[] = "c76d2c3483669c7e1ad91c4a1457f083c8610182f701adbd84ad552bce1d84e5";
const char dsa2048_g[] = "b66bbc7fb1e32a00a0afbfe4ec4368cc2562d55e51a85ad8d578de91c4ac03a3cef97e6fa9872b26d6c3da5b5d5a6a74e71d2b3c8432bd2b047d1156e6308fc3098c125afe874528858524e469deba02227e8c7fc279958ff68240f34fae30a90d6891eb854bdd81216024944487f6fce370df663c0f39c952ad9f261329171ab18e1400196f7d874c50f4285adbf81c44f9c364cb78d259ef980aa13c62fbdddbc6e2a61db38de8b4ae7cd63689af2776a89031e94faf1686a782ca1bdaee800eb44b3bccbbba809c9fad8949fa61c4b31bb1dadca139187f7085ea1d1717a772ab8256ca472606a483b0e0f49aeb02c0aa69380452e8fa2829cf307dffb061";
const char dsa2048_x[] = "6c1da6c13b3ec47f0faaaf4b53fad195074095dab07eda3afa8d04a7b1ff8d25";
const char dsa2048_y[] = "8264dc400b7d1dc8458dbc002daaccd79658fb9db0c959d3f2d954814ac960c233fda948a2cbf82778bd224e6134585f10337f564c6dda55de5620a52c974bb362aecdabc341748551b112b4c16361e5a9c1341add44981571c2e2ba90df01ad907196976df6780e246f8707fbd92ad69f8a1db587e905e0e0b8fa1e828102fefdb0eadf7e9cd09c7080caa01927f252ea6058dbaa9d1514303547efe4b19e7a5750fc743b05b2f8920704ec087349786f334dd91b815280527763b572b58fe9054ac3e61550a15056f8d9ea0a1dcb6ca2d5694ac74ff6cd7f1f506ab766df9621b7a7720757c7c15d3f8b579de36ba4d61f6cfed90e819b7f3f68fd00d49862";
const char dh512_p[] = "ea785e0fe86289e71730a3cdc2b418666226c857902d7888dbe3e95af407a9bd6f72f55c5938269c972d903ea247277c7e11ebad97d764f1b7c88808ddbfb65f";
const char dh512_g[] = "02";
const char dh512_x[] = "2500c42b30918faf0e992ae685ef3a9713a5f7e7266cb0e4727656c595e711d2f94b3c8255bf1ae6e340939aa4ae51a78c80052afb997abc060ed9e8efd07d64";
const char dh512_y[] = "621e0f9f2bc1f438facbeb3f930d988e301eef60027c14d239030b2fe140850d21809a821f34c1fbfeddf37ae5ec6f25d108edc107b1bff31d76a813a6ba7464";
const char dh512b_x[] = "2ec54cfba638d3942ca877d007c617f25bc836ab07e9797028b34cb7a003cac571ad936856f44165bb83d48ed873e8390025d99de187599930c65b2b427befad";
const char dh512b_y[] = "bfe5f3b922ad1cda285bbcfa303efd516bffac2964a5f93104048f52c106287e832883105d5d05cea32afafd046ae2b7af460a9f2003cbab604403d33d9993d8";
const char modp14_x[] = "012d6e8713cc6bdf676bfee50d42ccf5ba550680f00d8c2c1eb9f438b2";
const char modp14_y[] = "63a1ddb0ab78a3d5b16bdc930f83a5afb4a5cf662f101e35f680c99d23048c8ee705ea8ecc47d05a4b88c84a98eace719429b679918d0097e39eea85a3c80fe9d08db17ade08202059b0502498e4cb964230354b8332d809505a10596f18cc6fc7ee167262b598b59eb0aa23ee7f1c19ec3c992be64b3e6a55d0efa9276f6fb305f4df7524c1822030ec39081945ca72389f9e883fab266856381127d867ae55092557c560c6a60d198af765f5f2c613c0dd8eae79569a99c71c3264d8101ddc2f8dbb6d13daef471e05f1501bbea7c995dd0d7d8714cb9b2cc073472419d609d34f6df1648a4f950f95bbb22c1784cd562bb8bd11634b3a68fa2a8753ef5d2a";

// The bytes of hexadecimal digits, as many of them as there are or as somebody wants.
size_t Read(const char* digits, unsigned char* out, size_t most) {
  size_t n = 0;
  for (; digits[0] != 0 && n < most; digits += 2) {
    int value = 0;
    for (int i = 0; i < 2; i++) value = value * 16 + (digits[i] <= '9' ? digits[i] - '0' : digits[i] - 'a' + 10);
    out[n++] = static_cast<unsigned char>(value);
  }
  return n;
}

// The parameters that somebody collects, with their bytes.
unsigned char kept[20000];
size_t used;
int values[40];
OSSL_PARAM words[40];
int count;

void Begin() {
  used = 0;
  count = 0;
}
OSSL_PARAM* All() {
  words[count] = OSSL_PARAM_construct_end();
  return words;
}
void WithNumber(const char* name, const char* digits) {
  const size_t n = Read(digits, kept + used, 2000);
  for (size_t i = 0; i < n / 2; i++) {
    const unsigned char first = kept[used + i];
    kept[used + i] = kept[used + n - 1 - i];
    kept[used + n - 1 - i] = first;
  }
  words[count++] = OSSL_PARAM_construct_BN(name, kept + used, n);
  used += n;
}
void WithOctets(const char* name, const char* digits, size_t most = 2000) {
  const size_t n = Read(digits, kept + used, most);
  words[count++] = OSSL_PARAM_construct_octet_string(name, kept + used, n);
  used += n + 1;
}
void WithText(const char* name, const char* text) { words[count++] = OSSL_PARAM_construct_utf8_string(name, const_cast<char*>(text), 0); }
void WithInteger(const char* name, int value) {
  values[count] = value;
  words[count] = OSSL_PARAM_construct_int(name, &values[count]);
  count++;
}

// A key of a kind from the parameters that are collected.
EVP_PKEY* Made(const char* kind, int selection) {
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, kind, nullptr);
  if (context == nullptr) {
    N(-5);
    return nullptr;
  }
  N(EVP_PKEY_fromdata_init(context));
  EVP_PKEY* key = nullptr;
  N(EVP_PKEY_fromdata(context, &key, selection, All()));
  EVP_PKEY_CTX_free(context);
  return key;
}

// What a selection of `EVP_PKEY_fromdata(3)` is: a whole key, its public half, and only what keys have in common.
const int pair = EVP_PKEY_KEYPAIR;
const int shown = EVP_PKEY_PUBLIC_KEY;
const int common = EVP_PKEY_KEY_PARAMETERS;

EVP_PKEY* RsaKey(const char* kind, int selection, const char* n, const char* d, const char* p, const char* q, const char* dp, const char* dq, const char* qi) {
  Begin();
  WithNumber("n", n);
  WithNumber("e", "010001");
  if (selection == pair) {
    WithNumber("d", d);
    WithNumber("rsa-factor1", p);
    WithNumber("rsa-factor2", q);
    WithNumber("rsa-exponent1", dp);
    WithNumber("rsa-exponent2", dq);
    WithNumber("rsa-coefficient1", qi);
  }
  return Made(kind, selection);
}
EVP_PKEY* Rsa1024(const char* kind, int selection) { return RsaKey(kind, selection, rsa1024_n, rsa1024_d, rsa1024_p, rsa1024_q, rsa1024_dp, rsa1024_dq, rsa1024_qi); }
EVP_PKEY* Rsa1031(const char* kind, int selection) { return RsaKey(kind, selection, rsa1031_n, rsa1031_d, rsa1031_p, rsa1031_q, rsa1031_dp, rsa1031_dq, rsa1031_qi); }
EVP_PKEY* Rsa512(const char* kind, int selection) { return RsaKey(kind, selection, rsa512_n, rsa512_d, rsa512_p, rsa512_q, rsa512_dp, rsa512_dq, rsa512_qi); }

EVP_PKEY* CurveKey(const char* group, const char* point, const char* d, int selection) {
  Begin();
  WithText("group", group);
  WithOctets("pub", point);
  if (selection == pair) WithNumber("priv", d);
  return Made("EC", selection);
}
EVP_PKEY* RawKey(const char* kind, const char* secret, const char* point) {
  Begin();
  if (secret != nullptr) WithOctets("priv", secret);
  if (point != nullptr) WithOctets("pub", point);
  return Made(kind, pair);
}
EVP_PKEY* FfcKey(const char* kind, int selection, const char* p, const char* q, const char* g, const char* x, const char* y) {
  Begin();
  WithNumber("p", p);
  if (q != nullptr) WithNumber("q", q);
  WithNumber("g", g);
  if (y != nullptr) WithNumber("pub", y);
  if (x != nullptr) WithNumber("priv", x);
  return Made(kind, selection);
}

// A message of the files beside this one, and a seed: bytes that count.
unsigned char counted[300];
void Count() {
  for (int i = 0; i < 300; i++) counted[i] = static_cast<unsigned char>(7 * i + i / 251);
}

const char* const numbers[] = {"n", "e", "d", "rsa-factor1", "rsa-factor2", "rsa-exponent1", "rsa-exponent2", "rsa-coefficient1", "p", "q", "g", "j", "a", "b", "order", "cofactor", "qx", "qy", "priv", "pub"};
const char* const integers[] = {"bits", "security-bits", "max-size", "saltlen", "gindex", "pcounter", "hindex", "validate-pq", "validate-g", "validate-legacy", "priv_len", "use-cofactor-flag", "include-public", "decoded-from-explicit", "m", "tp"};
const char* const texts[] = {"default-digest", "mandatory-digest", "digest", "mgf1-digest", "group", "field-type", "encoding", "point-format", "group-check", "basis-type"};
const char* const octets[] = {"pub", "priv", "encoded-pub-key", "generator", "seed"};

void Number(const BIGNUM* own) {
  char* digits = BN_bn2hex(own);
  S(digits);
  OPENSSL_free(digits);
}

// Bytes, or the SHA-256 of more than some of them.
void Octets(const unsigned char* own, size_t size) {
  if (size <= 70) {
    Bytes(own, size);
    return;
  }
  unsigned char hash[32];
  unsigned int n = 0;
  N(EVP_Digest(own, size, hash, &n, EVP_sha256(), nullptr));
  Bytes(hash, n);
}

// What a key says for each name as each type.
void Says(const EVP_PKEY* key) {
  N(EVP_PKEY_get_bits(key));
  N(EVP_PKEY_get_size(key));
  S(EVP_PKEY_get0_type_name(key));
  N(EVP_PKEY_get0_provider(key) != nullptr);
  End();
  for (const char* name : numbers) {
    BIGNUM* own = nullptr;
    if (EVP_PKEY_get_bn_param(key, name, &own) != 1) continue;
    S(name);
    Number(own);
    BN_free(own);
  }
  End();
  for (const char* name : integers) {
    int own = -77;
    if (EVP_PKEY_get_int_param(key, name, &own) != 1) continue;
    S(name);
    N(own);
  }
  End();
  for (const char* name : texts) {
    char own[40];
    size_t size = 0;
    memset(own, 'x', sizeof own);
    if (EVP_PKEY_get_utf8_string_param(key, name, own, sizeof own, &size) != 1) continue;
    S(name);
    N(size);
    S(own);
  }
  End();
  for (const char* name : octets) {
    static unsigned char own[6000];
    size_t size = 0;
    if (EVP_PKEY_get_octet_string_param(key, name, own, sizeof own, &size) != 1) continue;
    S(name);
    N(size);
    Octets(own, size);
  }
  End();
}

// The three checks, and the quick one.
void Checks(EVP_PKEY* key) {
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
  if (context == nullptr) return;
  N(EVP_PKEY_check(context));
  End();
  N(EVP_PKEY_private_check(context));
  N(EVP_PKEY_public_check(context));
  N(EVP_PKEY_public_check_quick(context));
  End();
  EVP_PKEY_CTX_free(context);
}

// The halves as octets, with too little room, and how long they are.
void Halves(const EVP_PKEY* key) {
  static unsigned char own[6000];
  size_t size = 0;
  N(EVP_PKEY_get_raw_private_key(key, nullptr, &size));
  N(size);
  N(EVP_PKEY_get_raw_private_key(key, own, &size));
  Octets(own, size);
  size = 5;
  N(EVP_PKEY_get_raw_private_key(key, own, &size));
  N(size);
  End();
  size = 0;
  N(EVP_PKEY_get_raw_public_key(key, nullptr, &size));
  N(size);
  N(EVP_PKEY_get_raw_public_key(key, own, &size));
  Octets(own, size);
  End();
}

void Whole(EVP_PKEY* key) {
  End();
  if (key == nullptr) return;
  Says(key);
  Halves(key);
  EVP_PKEY* copy = EVP_PKEY_dup(key);
  N(EVP_PKEY_eq(key, copy));
  N(EVP_PKEY_get_bits(copy));
  End();
  Checks(key);
  EVP_PKEY_free(copy);
  EVP_PKEY_free(key);
}

}  // namespace
