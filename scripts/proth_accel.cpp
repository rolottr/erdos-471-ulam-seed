// Independent C++20 Proth-ladder regenerator and verifier for Erdos #471
// Zero external dependencies:
//   - Built-in dual-state SHA-NI + portable SHA-256 (0 OpenSSL deps)
//   - 24-wide (3x8) / 32-wide (4x8) 2-limb 52-bit AVX-512 IFMA Montgomery engine (R = 2^104, p < 2^90)
//   - Mod-39 (43% of rungs, a=3 always): 3-bit unreduced window {1,3,9,27,81,243,729,2187} via vpermq!
//   - Mod-51 (57% of rungs, a<=53 for 99.994%): branchless 1-bit unreduced small-base exponentiation!
//   - Single-Barrett-pass 64-candidate vectorized AVX-512 block sieve (premultiplied by q^{-1} mod l)
//   - Exact scalar __uint128_t fallback for portable builds (non-AVX512 CPUs)

#if defined(__x86_64__) || defined(_M_X64)
#include <immintrin.h>
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <chrono>
#include <functional>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

#ifndef SIMD_GROUPS
#define SIMD_GROUPS 3
#endif
static_assert(SIMD_GROUPS >= 1 && SIMD_GROUPS <= 4);
static constexpr int NUM_LANES = SIMD_GROUPS * 8;

using u128 = __uint128_t;
using u64 = uint64_t;
using u32 = uint32_t;

static constexpr u128 ONE = 1;
static constexpr u128 LO = (u128)415 * 1000000000000000000ULL;
static constexpr u128 HI = (u128)1000000000 * 1000000000000000000ULL;
static constexpr u64 WIDTH = 4000000000000000000ULL;
static constexpr u64 STEP = WIDTH - 20000;
[[maybe_unused]] static constexpr u64 MASK52 = (1ULL << 52) - 1;

static constexpr unsigned CLASSES[28] = {
    1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20,
    22, 23, 25, 28, 29, 31, 32, 35, 37, 38, 40, 43, 46, 49
};

static inline unsigned class_mod(unsigned r) { return (r % 3 == 2) ? 39u : 51u; }

static std::string to_dec(u128 x) {
    char buf[48];
    int pos = 47;
    buf[pos] = '\0';
    do {
        buf[--pos] = char('0' + (x % 10));
        x /= 10;
    } while (x);
    return std::string(buf + pos);
}

static u128 parse_u128(const char* s) {
    u128 v = 0;
    if (!s || !*s) { fprintf(stderr, "empty number\n"); std::exit(1); }
    for (; *s; ++s) {
        if (*s < '0' || *s > '9') { fprintf(stderr, "bad number\n"); std::exit(1); }
        v = v * 10 + (unsigned)(*s - '0');
    }
    return v;
}

static u64 inv64(u64 n) {
    u64 x = n;
    for (int i = 0; i < 5; ++i) x *= 2 - n * x;
    return x;
}

// -----------------------------------------------------------------------------
// Built-in SHA-256 with hardware SHA-NI dual-compress (portable fallback)
// -----------------------------------------------------------------------------
static constexpr u32 SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static constexpr u32 SHA256_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

struct Sha256State {
    u32 h[8];
    u64 blocks;

    void init() {
        std::memcpy(h, SHA256_IV, sizeof(h));
        blocks = 0;
    }

    static inline void compress_portable(u32 state[8], const uint8_t block[64]) {
        u32 w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = ((u32)block[4*i] << 24) | ((u32)block[4*i+1] << 16) |
                   ((u32)block[4*i+2] << 8) | (u32)block[4*i+3];
        }
        auto rotr = [](u32 x, int n) -> u32 { return (x >> n) | (x << (32 - n)); };
        for (int i = 16; i < 64; ++i) {
            u32 s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            u32 s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        u32 a = state[0], b = state[1], c = state[2], d = state[3];
        u32 e = state[4], f = state[5], g = state[6], hh = state[7];
        for (int i = 0; i < 64; ++i) {
            u32 S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            u32 ch = (e & f) ^ ((~e) & g);
            u32 t1 = hh + S1 + ch + SHA256_K[i] + w[i];
            u32 S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            u32 maj = (a & b) ^ (a & c) ^ (b & c);
            u32 t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        state[0] += a; state[1] += b; state[2] += c; state[3] += d;
        state[4] += e; state[5] += f; state[6] += g; state[7] += hh;
    }

#if defined(__SHA__) && defined(__SSSE3__)
    static inline void compress_dual_shani(u32 s1[8], u32 s2[8], const uint8_t block[64]) {
        const __m128i shuf_mask = _mm_set_epi64x(0x0c0d0e0f08090a0bULL, 0x0405060700010203ULL);
        auto pack = [](const u32 st[8], __m128i& abef, __m128i& cdgh) {
            abef = _mm_set_epi32((int)st[0], (int)st[1], (int)st[4], (int)st[5]);
            cdgh = _mm_set_epi32((int)st[2], (int)st[3], (int)st[6], (int)st[7]);
        };
        auto unpack = [](u32 st[8], __m128i abef, __m128i cdgh) {
            alignas(16) u32 t0[4], t1[4];
            _mm_store_si128((__m128i*)t0, abef);
            _mm_store_si128((__m128i*)t1, cdgh);
            st[0] = t0[3]; st[1] = t0[2]; st[2] = t1[3]; st[3] = t1[2];
            st[4] = t0[1]; st[5] = t0[0]; st[6] = t1[1]; st[7] = t1[0];
        };

        __m128i a0, b0, a1, b1;
        pack(s1, a0, b0);
        pack(s2, a1, b1);
        __m128i save_a0 = a0, save_b0 = b0, save_a1 = a1, save_b1 = b1;

        __m128i msg0 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i*)(block + 0)), shuf_mask);
        __m128i msg1 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i*)(block + 16)), shuf_mask);
        __m128i msg2 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i*)(block + 32)), shuf_mask);
        __m128i msg3 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i*)(block + 48)), shuf_mask);

        auto do4 = [&](__m128i m, int kidx) {
            __m128i msg = _mm_add_epi32(m, _mm_loadu_si128((const __m128i*)(SHA256_K + kidx)));
            b0 = _mm_sha256rnds2_epu32(b0, a0, msg);
            b1 = _mm_sha256rnds2_epu32(b1, a1, msg);
            msg = _mm_shuffle_epi32(msg, 0x0E);
            a0 = _mm_sha256rnds2_epu32(a0, b0, msg);
            a1 = _mm_sha256rnds2_epu32(a1, b1, msg);
        };

        do4(msg0, 0);
        do4(msg1, 4);
        msg0 = _mm_sha256msg1_epu32(msg0, msg1);
        do4(msg2, 8);
        msg1 = _mm_sha256msg1_epu32(msg1, msg2);
        do4(msg3, 12);

        auto step = [&](__m128i& m0, __m128i& m2, __m128i& m3, int kidx, bool do_msg1) {
            __m128i tmp = _mm_alignr_epi8(m3, m2, 4);
            m0 = _mm_add_epi32(m0, tmp);
            m0 = _mm_sha256msg2_epu32(m0, m3);
            if (do_msg1) m2 = _mm_sha256msg1_epu32(m2, m3);
            do4(m0, kidx);
        };

        step(msg0, msg2, msg3, 16, true);
        step(msg1, msg3, msg0, 20, true);
        step(msg2, msg0, msg1, 24, true);
        step(msg3, msg1, msg2, 28, true);
        step(msg0, msg2, msg3, 32, true);
        step(msg1, msg3, msg0, 36, true);
        step(msg2, msg0, msg1, 40, true);
        step(msg3, msg1, msg2, 44, true);
        step(msg0, msg2, msg3, 48, true);
        step(msg1, msg3, msg0, 52, true);
        step(msg2, msg0, msg1, 56, false);
        step(msg3, msg1, msg2, 60, false);

        a0 = _mm_add_epi32(a0, save_a0);
        b0 = _mm_add_epi32(b0, save_b0);
        a1 = _mm_add_epi32(a1, save_a1);
        b1 = _mm_add_epi32(b1, save_b1);
        unpack(s1, a0, b0);
        unpack(s2, a1, b1);
    }
#endif

    void update_block(const uint8_t block[64]) {
        compress_portable(h, block);
        blocks++;
    }

    static inline void update_dual(Sha256State& a, Sha256State& b, const uint8_t block[64]) {
#if defined(__SHA__) && defined(__SSSE3__)
        compress_dual_shani(a.h, b.h, block);
        a.blocks++;
        b.blocks++;
#else
        compress_portable(a.h, block);
        compress_portable(b.h, block);
        a.blocks++;
        b.blocks++;
#endif
    }

    void hex_state(char out[65]) const {
        for (int i = 0; i < 8; ++i) std::snprintf(out + 8 * i, 9, "%08x", h[i]);
        out[64] = '\0';
    }

    void hex_digest(char out[65]) const {
        u32 st[8];
        std::memcpy(st, h, sizeof(st));
        uint8_t pad[64] = {0};
        pad[0] = 0x80;
        u64 bitlen = blocks * 512ULL;
        for (int i = 0; i < 8; ++i) pad[56 + i] = (uint8_t)(bitlen >> (56 - 8 * i));
        compress_portable(st, pad);
        for (int i = 0; i < 8; ++i) std::snprintf(out + 8 * i, 9, "%08x", st[i]);
        out[64] = '\0';
    }
};

struct Rung {
    u128 p;
    u64 k;
    unsigned m, a;
};

static inline void encode_rung(const Rung& x, uint8_t out[64]) {
    const u128 fields[] = {x.p, x.m, x.k, x.a};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 16; ++j)
            out[16*i + j] = uint8_t(fields[i] >> (8*j));
}

// -----------------------------------------------------------------------------
// Single-Barrett-pass 64-candidate vectorized block sieve!
// Pre-multiplies (1, 2^15, 2^30, 2^{-m}) by q^{-1} (mod l) so only ONE vec_mod_u32 is needed!
// -----------------------------------------------------------------------------
static constexpr unsigned SIEVE_LIMIT = 768;
static constexpr unsigned MAX_BLK_PRIMES = 1280;

static constexpr u32 WHEEL16[16] = {
    5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61
};

struct SieveData {
    // 16 wheel primes 5..61 (premultiplied by q^{-1} mod l for qi=0 (39) and qi=1 (51))
    alignas(64) u32 wl[16];
    alignas(64) u32 w_barrett[16];
    alignas(64) u32 w_c0[2][16];          // q^{-1} % l
    alignas(64) u32 w_c1[2][16];          // (2^15 * q^{-1}) % l
    alignas(64) u32 w_c2[2][16];          // (2^30 * q^{-1}) % l
    alignas(64) u32 w_cm[2][46][16];      // (2^{-m} * q^{-1}) % l
    u64 w_clear_mask[16][64];

    // Block primes 67..SIEVE_LIMIT (premultiplied by q^{-1} mod l!)
    unsigned n_blk;
    alignas(64) u32 bl[MAX_BLK_PRIMES];
    alignas(64) u32 b_barrett[MAX_BLK_PRIMES];
    alignas(64) u32 b_c0[2][MAX_BLK_PRIMES];
    alignas(64) u32 b_c1[2][MAX_BLK_PRIMES];
    alignas(64) u32 b_c2[2][MAX_BLK_PRIMES];
    alignas(64) u32 b_cm[2][46][MAX_BLK_PRIMES];

    // Fast non-square base lookup (primes 5..199)
    unsigned n_bases;
    u32 base_l[48];
    u32 base_p15[48];
    u32 base_p30[48];
    u32 base_pow2m[46][48];
    u32 base_barrett[48];
    unsigned char is_square[200][200];

    unsigned residue[52][46];
};

static SieveData SIEVE;

static inline u32 fast_mod32(u32 x, u32 l, u32 barrett) {
    u32 q = (u32)(((u64)x * barrett) >> 32);
    u32 r = x - q * l;
    if (r >= l) r -= l;
    return r;
}

// Fast exact mod 39 and mod 51 for 45-bit k (< 2^45)
static inline u64 align_k_down(u64 k, unsigned r, unsigned m, int qi) {
    u32 d0 = (u32)(k & 0x7FFFu);
    u32 d1 = (u32)((k >> 15) & 0x7FFFu);
    u32 d2 = (u32)(k >> 30);
    if (qi == 0) {
        // q = 39: 2^15 % 39 = 8, 2^30 % 39 = 25, floor(2^32 / 39) = 110127366
        u32 x = d0 + d1 * 8u + d2 * 25u + (39u - SIEVE.residue[r][m]);
        u32 rem = fast_mod32(x, 39u, 110127366u);
        return k - rem;
    } else {
        // q = 51: 2^15 % 51 = 26, 2^30 % 51 = 13, floor(2^32 / 51) = 84215045
        u32 x = d0 + d1 * 26u + d2 * 13u + (51u - SIEVE.residue[r][m]);
        u32 rem = fast_mod32(x, 51u, 84215045u);
        return k - rem;
    }
}

static void init_tables() {
    std::memset(&SIEVE, 0, sizeof(SIEVE));
    std::vector<u32> odd_primes;
    for (u32 l = 3; l <= SIEVE_LIMIT; l += 2) {
        bool prime = true;
        for (u32 t = 3; t * t <= l; t += 2) if (l % t == 0) { prime = false; break; }
        if (prime) odd_primes.push_back(l);
    }

    SIEVE.n_bases = 0;
    for (u32 l : odd_primes) {
        if (l <= 199) {
            for (u32 i = 0; i < l; ++i) SIEVE.is_square[l][(i * i) % l] = 1;
            if (l >= 5) {
                unsigned bi = SIEVE.n_bases++;
                SIEVE.base_l[bi] = l;
                SIEVE.base_p15[bi] = (1u << 15) % l;
                SIEVE.base_p30[bi] = (1u << 30) % l;
                SIEVE.base_barrett[bi] = (u32)(0x100000000ULL / l);
                u32 p2 = 1;
                for (unsigned m = 1; m <= 45; ++m) { p2 = (p2 * 2u) % l; SIEVE.base_pow2m[m][bi] = p2; }
            }
        }
    }

    for (unsigned i = 0; i < 16; ++i) {
        u32 l = WHEEL16[i];
        SIEVE.wl[i] = l;
        SIEVE.w_barrett[i] = (u32)(0x100000000ULL / l);
        u64 inv2 = (l + 1) / 2;
        for (int qi = 0; qi < 2; ++qi) {
            u32 q = (qi == 0) ? 39u : 51u, qinv = 0;
            if (q % l != 0) for (u32 x = 1; x < l; ++x) if ((x * q) % l == 1) { qinv = x; break; }
            SIEVE.w_c0[qi][i] = qinv;
            SIEVE.w_c1[qi][i] = (u32)(((u64)(1u << 15) * qinv) % l);
            SIEVE.w_c2[qi][i] = (u32)(((u64)(1u << 30) * qinv) % l);
            u64 cur = qinv;
            for (unsigned m = 1; m <= 45; ++m) { cur = (cur * inv2) % l; SIEVE.w_cm[qi][m][i] = (u32)cur; }
        }
        for (u32 rem = 0; rem < l; ++rem) {
            u64 msk = ~0ULL;
            for (u32 j = rem; j < 64; j += l) msk &= ~(1ULL << j);
            SIEVE.w_clear_mask[i][rem] = msk;
        }
    }

    unsigned idx = 0;
    for (u32 l : odd_primes) {
        if (l <= 61) continue;
        if (idx >= MAX_BLK_PRIMES - 16) break;
        SIEVE.bl[idx] = l;
        SIEVE.b_barrett[idx] = (u32)(0x100000000ULL / l);
        u64 inv2 = (l + 1) / 2;
        for (int qi = 0; qi < 2; ++qi) {
            u32 q = (qi == 0) ? 39u : 51u, qinv = 0;
            for (u32 x = 1; x < l; ++x) if ((x * q) % l == 1) { qinv = x; break; }
            SIEVE.b_c0[qi][idx] = qinv;
            SIEVE.b_c1[qi][idx] = (u32)(((u64)(1u << 15) * qinv) % l);
            SIEVE.b_c2[qi][idx] = (u32)(((u64)(1u << 30) * qinv) % l);
            u64 cur = qinv;
            for (unsigned m = 1; m <= 45; ++m) { cur = (cur * inv2) % l; SIEVE.b_cm[qi][m][idx] = (u32)cur; }
        }
        idx++;
    }
    while (idx % 16 != 0) {
        SIEVE.bl[idx] = 1000003u;
        SIEVE.b_barrett[idx] = (u32)(0x100000000ULL / 1000003u);
        for (int qi = 0; qi < 2; ++qi) {
            SIEVE.b_c0[qi][idx] = 0; SIEVE.b_c1[qi][idx] = 0; SIEVE.b_c2[qi][idx] = 0;
            for (unsigned m = 1; m <= 45; ++m) SIEVE.b_cm[qi][m][idx] = 100u;
        }
        idx++;
    }
    SIEVE.n_blk = idx;

    for (unsigned r : CLASSES) {
        unsigned q = class_mod(r);
        for (unsigned m = 1; m <= 45; ++m) {
            for (unsigned k = 0; k < q; ++k) {
                if ((((u128)k << m) + 1) % q == r) { SIEVE.residue[r][m] = k; break; }
            }
        }
    }
}

#if defined(__AVX512F__)
static inline __m512i vec_mod_u32(__m512i x, __m512i vl, __m512i vbar) {
    __m512i q_even = _mm512_srli_epi64(_mm512_mul_epu32(x, vbar), 32);
    __m512i x_odd = _mm512_srli_epi64(x, 32);
    __m512i bar_odd = _mm512_srli_epi64(vbar, 32);
    __m512i q_odd = _mm512_mul_epu32(x_odd, bar_odd);
    __m512i q = _mm512_mask_blend_epi32(0xAAAA, q_even, q_odd);
    __m512i r = _mm512_sub_epi32(x, _mm512_mullo_epi32(q, vl));
    __mmask16 ge = _mm512_cmpge_epu32_mask(r, vl);
    return _mm512_mask_sub_epi32(r, ge, r, vl);
}
#endif

// Single-Barrett-pass 64-candidate vectorized block sieve!
static inline u64 block_sieve64(u64 k0, unsigned m, int qi) {
    u32 d0 = (u32)(k0 & 0x7FFFu);
    u32 d1 = (u32)((k0 >> 15) & 0x7FFFu);
    u32 d2 = (u32)(k0 >> 30);
    u64 alive = ~0ULL;

#if defined(__AVX512F__)
    __m512i vd0 = _mm512_set1_epi32((int)d0);
    __m512i vd1 = _mm512_set1_epi32((int)d1);
    __m512i vd2 = _mm512_set1_epi32((int)d2);
    __m512i v64 = _mm512_set1_epi32(64);

    // 1) 16 wheel primes 5..61: ONE vec_mod_u32!
    {
        __m512i vl = _mm512_load_si512(SIEVE.wl);
        __m512i vbar = _mm512_load_si512(SIEVE.w_barrett);
        __m512i vx = _mm512_add_epi32(
            _mm512_add_epi32(_mm512_mullo_epi32(vd0, _mm512_load_si512(SIEVE.w_c0[qi])),
                             _mm512_mullo_epi32(vd1, _mm512_load_si512(SIEVE.w_c1[qi]))),
            _mm512_add_epi32(_mm512_mullo_epi32(vd2, _mm512_load_si512(SIEVE.w_c2[qi])),
                             _mm512_load_si512(SIEVE.w_cm[qi][m])));
        __m512i vr = vec_mod_u32(vx, vl, vbar);
        alignas(64) u32 rems[16];
        _mm512_store_si512(rems, vr);
        const unsigned skip = (qi == 0) ? 3u : 4u;
        for (unsigned i = 0; i < 16; ++i) {
            if (i != skip) alive &= SIEVE.w_clear_mask[i][rems[i]];
        }
    }

    // 2) Block primes 67..SIEVE_LIMIT: ONE vec_mod_u32 per 16 primes!
    const u32* bl = SIEVE.bl;
    const u32* bbar = SIEVE.b_barrett;
    const u32* bc0 = SIEVE.b_c0[qi];
    const u32* bc1 = SIEVE.b_c1[qi];
    const u32* bc2 = SIEVE.b_c2[qi];
    const u32* bcm = SIEVE.b_cm[qi][m];

    for (unsigned i = 0; i < SIEVE.n_blk; i += 16) {
        __m512i vl = _mm512_load_si512(bl + i);
        __m512i vbar = _mm512_load_si512(bbar + i);
        __m512i vx = _mm512_add_epi32(
            _mm512_add_epi32(_mm512_mullo_epi32(vd0, _mm512_load_si512(bc0 + i)),
                             _mm512_mullo_epi32(vd1, _mm512_load_si512(bc1 + i))),
            _mm512_add_epi32(_mm512_mullo_epi32(vd2, _mm512_load_si512(bc2 + i)),
                             _mm512_load_si512(bcm + i)));
        __m512i vr = vec_mod_u32(vx, vl, vbar);
        __mmask16 hits = _mm512_cmplt_epu32_mask(vr, v64);
        if (hits) {
            alignas(64) u32 rems[16];
            _mm512_store_si512(rems, vr);
            unsigned hm = (unsigned)hits;
            while (hm) {
                unsigned lane = (unsigned)__builtin_ctz(hm);
                hm &= (hm - 1);
                alive &= ~(1ULL << rems[lane]);
            }
        }
    }
#else
    const unsigned skip = (qi == 0) ? 3u : 4u;
    for (unsigned i = 0; i < 16; ++i) {
        if (i == skip) continue;
        u32 x = d0 * SIEVE.w_c0[qi][i] + d1 * SIEVE.w_c1[qi][i] + d2 * SIEVE.w_c2[qi][i] + SIEVE.w_cm[qi][m][i];
        u32 r = fast_mod32(x, SIEVE.wl[i], SIEVE.w_barrett[i]);
        alive &= SIEVE.w_clear_mask[i][r];
    }
    for (unsigned i = 0; i < SIEVE.n_blk; ++i) {
        u32 x = d0 * SIEVE.b_c0[qi][i] + d1 * SIEVE.b_c1[qi][i] + d2 * SIEVE.b_c2[qi][i] + SIEVE.b_cm[qi][m][i];
        u32 r = fast_mod32(x, SIEVE.bl[i], SIEVE.b_barrett[i]);
        if (r < 64) alive &= ~(1ULL << r);
    }
#endif
    return alive;
}

static inline unsigned find_base_fast(u64 k, unsigned m, int qi) {
    if (qi == 0) return 3u;
    u32 d0 = (u32)(k & 0x7FFFu);
    u32 d1 = (u32)((k >> 15) & 0x7FFFu);
    u32 d2 = (u32)(k >> 30);
    for (unsigned bi = 0; bi < SIEVE.n_bases; ++bi) {
        u32 a = SIEVE.base_l[bi], bar = SIEVE.base_barrett[bi];
        u32 km = fast_mod32(d0 + d1 * SIEVE.base_p15[bi] + d2 * SIEVE.base_p30[bi], a, bar);
        u32 pm = fast_mod32(km * SIEVE.base_pow2m[m][bi] + 1u, a, bar);
        if (!SIEVE.is_square[a][pm]) return a;
    }
    return 0;
}

// -----------------------------------------------------------------------------
// Scalar 128-bit Montgomery reference
// -----------------------------------------------------------------------------
struct Mont128 { u128 p, one; u64 inv; };

static inline Mont128 mont128_setup(u128 p) {
    return {p, (-p) % p, -inv64((u64)p)};
}

static inline u128 mont128_mul(const Mont128& n, u128 a, u128 b) {
    u64 a0 = (u64)a, a1 = (u64)(a >> 64);
    u64 b0 = (u64)b, b1 = (u64)(b >> 64);
    u64 p0 = (u64)n.p, p1 = (u64)(n.p >> 64);
    u128 t = (u128)a0 * b0;
    u64 q = (u64)t * n.inv;
    u128 s = (t >> 64) + (((u128)q * p0) >> 64) + ((u64)t != 0) + (u128)a0 * b1 + (u128)q * p1;
    t = s + (u128)a1 * b;
    q = (u64)t * n.inv;
    s = (t >> 64) + (((u128)q * p0) >> 64) + ((u64)t != 0) + (u128)q * p1;
    return s >= n.p ? s - n.p : s;
}

static inline u128 mont128_pow(const Mont128& n, unsigned a, u128 e) {
    u128 base = (n.one * a) % n.p, v = base;
    unsigned top = (e >> 64) ? (127u - (unsigned)__builtin_clzll((u64)(e >> 64)))
                             : (63u - (unsigned)__builtin_clzll((u64)e));
    for (u128 bit = (ONE << top) >> 1; bit; bit >>= 1) {
        v = mont128_mul(n, v, v);
        if (e & bit) v = mont128_mul(n, v, base);
    }
    return mont128_mul(n, v, 1);
}

static bool valid_rung(const Rung& x, unsigned r, u128 prev, bool reprove) {
    if (x.p <= prev || x.p - prev > STEP || x.p >= (ONE << 90) || x.p % class_mod(r) != r ||
        !x.m || x.m >= 90 || !(x.k & 1) || x.k != ((x.p - 1) >> x.m) ||
        (((u128)x.k << x.m) + 1) != x.p || x.a < 2 || x.a > 199)
        return false;
    return x.k < (ONE << x.m) && (!reprove || mont128_pow(mont128_setup(x.p), x.a, (x.p - 1) / 2) == x.p - 1);
}

// -----------------------------------------------------------------------------
// Parameterized (SIMD_GROUPS x 8)-wide AVX-512 IFMA Montgomery Engine
// -----------------------------------------------------------------------------
#if defined(__AVX512IFMA__) && defined(__AVX512F__) && defined(__AVX512DQ__)

struct Vec2 { __m512i l0, l1; };
struct Mont8 { __m512i p0, p1, ninv, r0, r1; };

static inline Vec2 mont_sqr_8x(Vec2 a, const Mont8& n) {
    const __m512i vmask = _mm512_set1_epi64((long long)MASK52);
    const __m512i zero = _mm512_setzero_si512();
    __m512i m_lo = _mm512_madd52lo_epu64(zero, a.l0, a.l1);
    __m512i m_hi = _mm512_madd52hi_epu64(zero, a.l0, a.l1);

    __m512i t0 = _mm512_madd52lo_epu64(zero, a.l0, a.l0);
    __m512i q0 = _mm512_madd52lo_epu64(zero, t0, n.ninv);
    __m512i c0 = _mm512_srli_epi64(_mm512_add_epi64(t0, vmask), 52);
    __m512i s0 = _mm512_add_epi64(c0, m_lo);
    s0 = _mm512_madd52hi_epu64(s0, q0, n.p0);
    s0 = _mm512_madd52hi_epu64(s0, a.l0, a.l0);
    s0 = _mm512_madd52lo_epu64(s0, q0, n.p1);
    __m512i u0 = _mm512_and_si512(s0, vmask);
    __m512i u1 = _mm512_add_epi64(_mm512_srli_epi64(s0, 52), m_hi);
    u1 = _mm512_madd52hi_epu64(u1, q0, n.p1);

    __m512i t1 = _mm512_add_epi64(u0, m_lo);
    __m512i q1 = _mm512_madd52lo_epu64(zero, t1, n.ninv);
    __m512i c1 = _mm512_srli_epi64(_mm512_add_epi64(t1, vmask), 52);
    __m512i s1 = _mm512_add_epi64(_mm512_add_epi64(c1, u1), m_hi);
    s1 = _mm512_madd52hi_epu64(s1, q1, n.p0);
    s1 = _mm512_madd52lo_epu64(s1, a.l1, a.l1);
    s1 = _mm512_madd52lo_epu64(s1, q1, n.p1);
    __m512i r0 = _mm512_and_si512(s1, vmask);
    __m512i r1 = _mm512_madd52hi_epu64(_mm512_srli_epi64(s1, 52), a.l1, a.l1);
    r1 = _mm512_madd52hi_epu64(r1, q1, n.p1);
    return {r0, r1};
}

static inline Vec2 mont_from_8x(Vec2 a, const Mont8& n) {
    const __m512i vmask = _mm512_set1_epi64((long long)MASK52);
    const __m512i zero = _mm512_setzero_si512();
    __m512i q0 = _mm512_madd52lo_epu64(zero, a.l0, n.ninv);
    __m512i c0 = _mm512_srli_epi64(_mm512_add_epi64(a.l0, vmask), 52);
    __m512i s0 = _mm512_add_epi64(c0, a.l1);
    s0 = _mm512_madd52hi_epu64(s0, q0, n.p0);
    s0 = _mm512_madd52lo_epu64(s0, q0, n.p1);
    __m512i u0 = _mm512_and_si512(s0, vmask);
    __m512i u1 = _mm512_madd52hi_epu64(_mm512_srli_epi64(s0, 52), q0, n.p1);

    __m512i q1 = _mm512_madd52lo_epu64(zero, u0, n.ninv);
    __m512i c1 = _mm512_srli_epi64(_mm512_add_epi64(u0, vmask), 52);
    __m512i s1 = _mm512_add_epi64(c1, u1);
    s1 = _mm512_madd52hi_epu64(s1, q1, n.p0);
    s1 = _mm512_madd52lo_epu64(s1, q1, n.p1);
    __m512i r0 = _mm512_and_si512(s1, vmask);
    __m512i r1 = _mm512_madd52hi_epu64(_mm512_srli_epi64(s1, 52), q1, n.p1);
    return {r0, r1};
}

static inline Vec2 mul_small_unreduced_8x(Vec2 v, __m512i va, __mmask8 msk) {
    const __m512i zero = _mm512_setzero_si512();
    __m512i w0 = _mm512_madd52lo_epu64(zero, v.l0, va);
    __m512i c  = _mm512_madd52hi_epu64(zero, v.l0, va);
    __m512i w1 = _mm512_madd52lo_epu64(c, v.l1, va);
    return {_mm512_mask_mov_epi64(v.l0, msk, w0),
            _mm512_mask_mov_epi64(v.l1, msk, w1)};
}

// Unconditional unreduced small multiply (used by 3-bit window for a=3: {1,3,9,27,81,243,729,2187}!)
static inline Vec2 mul_small_all_8x(Vec2 v, __m512i va) {
    const __m512i zero = _mm512_setzero_si512();
    __m512i w0 = _mm512_madd52lo_epu64(zero, v.l0, va);
    __m512i c  = _mm512_madd52hi_epu64(zero, v.l0, va);
    __m512i w1 = _mm512_madd52lo_epu64(c, v.l1, va);
    return {w0, w1};
}

static inline Mont8 setup_mont8_fast(const u128 p[8]) {
    alignas(64) u64 p0a[8], p1a[8], ninva[8], r0a[8], r1a[8], phi[8];
    for (int i = 0; i < 8; ++i) {
        u128 pi = p[i];
        p0a[i] = (u64)pi & MASK52;
        p1a[i] = (u64)(pi >> 52);
        phi[i] = (u64)(pi >> 38);
        ninva[i] = (p0a[i] - 2ULL) & MASK52;
    }
    __m512d vphi = _mm512_cvtepu64_pd(_mm512_load_si512(phi));
    __m512d vnum = _mm512_set1_pd(73786976294838206464.0); // 2^66
    alignas(64) u64 qa[8];
    _mm512_store_si512(qa, _mm512_cvttpd_epu64(_mm512_div_pd(vnum, vphi)));
    for (int i = 0; i < 8; ++i) {
        u128 pi = p[i];
        u128 rem = (ONE << 104) - (u128)qa[i] * pi;
        while (rem >> 127) rem += pi;
        while (rem >= pi) rem -= pi;
        r0a[i] = (u64)rem & MASK52;
        r1a[i] = (u64)(rem >> 52);
    }
    return {
        _mm512_load_si512(p0a), _mm512_load_si512(p1a), _mm512_load_si512(ninva),
        _mm512_load_si512(r0a), _mm512_load_si512(r1a)
    };
}

template <bool ALL_BASE3>
static inline uint32_t proth_test_batch(const u128 p[NUM_LANES], const u64 k[NUM_LANES],
                                        const unsigned m[NUM_LANES], const unsigned a[NUM_LANES]) {
    uint32_t rare_mask = 0;
    alignas(64) u64 a_safe[NUM_LANES];
    alignas(64) u64 ka[NUM_LANES];
    u64 max_k = 0;
    unsigned max_m = 0, min_m = 90;
    for (int i = 0; i < NUM_LANES; ++i) {
        if constexpr (!ALL_BASE3) {
            if (a[i] > 53) { rare_mask |= (1u << i); a_safe[i] = 3; }
            else a_safe[i] = a[i];
        }
        ka[i] = k[i];
        if (k[i] > max_k) max_k = k[i];
        if (m[i] > max_m) max_m = m[i];
        if (m[i] < min_m) min_m = m[i];
    }

    Mont8 n[SIMD_GROUPS];
    Vec2 v[SIMD_GROUPS];
    for (int g = 0; g < SIMD_GROUPS; ++g) {
        n[g] = setup_mont8_fast(p + 8 * g);
        v[g] = {n[g].r0, n[g].r1};
    }

    unsigned kbits = 64u - (unsigned)__builtin_clzll(max_k);

    if constexpr (ALL_BASE3) {
        // 3-bit unreduced window for a=3: {1, 3, 9, 27, 81, 243, 729, 2187}!
        // Saves 3x unreduced multiplies AND skips 2 initial squarings!
        // Provable invariant: v < 1.003p before each window, w < 2190p (< 2^50 * 2^52),
        // after 3 squarings v' < 1.0025p!
        const __m512i vpow3 = _mm512_set_epi64(2187, 729, 243, 81, 27, 9, 3, 1);
        const __m512i v7 = _mm512_set1_epi64(7);
        int top = ((int)kbits + 2) / 3 * 3 - 3;
        // First window (no prior squaring!)
        for (int g = 0; g < SIMD_GROUPS; ++g) {
            __m512i nib = _mm512_and_si512(_mm512_srli_epi64(_mm512_load_si512(ka + 8 * g), top), v7);
            v[g] = mul_small_all_8x(v[g], _mm512_permutexvar_epi64(nib, vpow3));
        }
        for (int sh = top - 3; sh >= 0; sh -= 3) {
            for (int g = 0; g < SIMD_GROUPS; ++g) v[g] = mont_sqr_8x(v[g], n[g]);
            for (int g = 0; g < SIMD_GROUPS; ++g) v[g] = mont_sqr_8x(v[g], n[g]);
            for (int g = 0; g < SIMD_GROUPS; ++g) v[g] = mont_sqr_8x(v[g], n[g]);
            for (int g = 0; g < SIMD_GROUPS; ++g) {
                __m512i nib = _mm512_and_si512(_mm512_srli_epi64(_mm512_load_si512(ka + 8 * g), sh), v7);
                v[g] = mul_small_all_8x(v[g], _mm512_permutexvar_epi64(nib, vpow3));
            }
        }
    } else {
        // Branchless 1-bit unreduced small-base exponentiation for arbitrary a <= 53
        for (int bit = (int)kbits - 1; bit >= 0; --bit) {
            if (bit < (int)kbits - 1) {
                for (int g = 0; g < SIMD_GROUPS; ++g) v[g] = mont_sqr_8x(v[g], n[g]);
            }
            __m512i bm = _mm512_set1_epi64(1LL << bit);
            for (int g = 0; g < SIMD_GROUPS; ++g) {
                __mmask8 hg = _mm512_test_epi64_mask(_mm512_load_si512(ka + 8 * g), bm);
                v[g] = mul_small_unreduced_8x(v[g], _mm512_load_si512(a_safe + 8 * g), hg);
            }
        }
    }

    if (min_m == max_m) {
        for (unsigned s = 0; s < max_m - 1; ++s) {
            for (int g = 0; g < SIMD_GROUPS; ++g) v[g] = mont_sqr_8x(v[g], n[g]);
        }
    } else {
        alignas(64) u64 ma[NUM_LANES];
        for (int i = 0; i < NUM_LANES; ++i) ma[i] = m[i] - 1;
        for (unsigned s = 0; s < max_m - 1; ++s) {
            __m512i vs = _mm512_set1_epi64((long long)s);
            for (int g = 0; g < SIMD_GROUPS; ++g) {
                Vec2 sq = mont_sqr_8x(v[g], n[g]);
                __mmask8 act = _mm512_cmpgt_epu64_mask(_mm512_load_si512(ma + 8 * g), vs);
                v[g].l0 = _mm512_mask_mov_epi64(v[g].l0, act, sq.l0);
                v[g].l1 = _mm512_mask_mov_epi64(v[g].l1, act, sq.l1);
            }
        }
    }

    alignas(64) u64 o0[NUM_LANES], o1[NUM_LANES];
    for (int g = 0; g < SIMD_GROUPS; ++g) {
        v[g] = mont_from_8x(v[g], n[g]);
        _mm512_store_si512(o0 + 8 * g, v[g].l0);
        _mm512_store_si512(o1 + 8 * g, v[g].l1);
    }

    uint32_t pass_mask = 0;
    for (int i = 0; i < NUM_LANES; ++i) {
        if constexpr (!ALL_BASE3) {
            if ((rare_mask >> i) & 1u) {
                if (mont128_pow(mont128_setup(p[i]), a[i], (p[i] - 1) / 2) == p[i] - 1)
                    pass_mask |= (1u << i);
                continue;
            }
        }
        u128 val = ((u128)o1[i] << 52) | o0[i];
        if (val >= p[i]) val -= p[i];
        if (val == p[i] - 1) pass_mask |= (1u << i);
    }
    return pass_mask;
}
#endif

// -----------------------------------------------------------------------------
// Per-lane candidate stream
// -----------------------------------------------------------------------------
struct CandStream {
    unsigned r, q;
    int qi;
    u128 prev, hi, lo;
    unsigned m;
    u64 k_block;
    u64 alive_mask;

    void reset_window(u128 new_prev, unsigned r_) {
        r = r_;
        q = class_mod(r);
        qi = (q == 39) ? 0 : 1;
        prev = new_prev;
        u128 top = prev + STEP;
        m = 45;
        while ((ONE << (2 * m - 2)) >= top) m--;
        hi = top;
        lo = ONE << (2 * m - 2);
        if (lo < prev) lo = prev;
        k_block = align_k_down((u64)((hi - 1) >> m), r, m, qi);
        alive_mask = block_sieve64(k_block, m, qi);
    }

    inline void next_cand(u128& out_p, u64& out_k, unsigned& out_m, unsigned& out_a) {
        while (true) {
            while (alive_mask) {
                unsigned j = (unsigned)__builtin_ctzll(alive_mask);
                alive_mask &= (alive_mask - 1);
                u64 kj = k_block - (u64)j * q;
                u128 pj = ((u128)kj << m) + 1;
                if (pj <= lo) {
                    alive_mask = 0;
                    break;
                }
                unsigned aj = find_base_fast(kj, m, qi);
                if (!aj) continue;
                out_p = pj; out_k = kj; out_m = m; out_a = aj;
                return;
            }
            u64 step64 = 64ULL * q;
            if (k_block > step64 && (((u128)(k_block - step64) << m) + 1) > lo) {
                k_block -= step64;
                alive_mask = block_sieve64(k_block, m, qi);
            } else {
                hi = lo;
                if (hi <= prev) {
                    fprintf(stderr, "FATAL: empty Proth window r=%u prev=%s\n", r, to_dec(prev).c_str());
                    std::exit(1);
                }
                m--;
                lo = ONE << (2 * m - 2);
                if (lo < prev) lo = prev;
                k_block = align_k_down((u64)((hi - 1) >> m), r, m, qi);
                alive_mask = block_sieve64(k_block, m, qi);
            }
        }
    }
};

static Rung next_rung_scalar(u128 prev, unsigned r) {
    CandStream st;
    st.reset_window(prev, r);
    while (true) {
        u128 p; u64 k; unsigned m, a;
        st.next_cand(p, k, m, a);
        if (mont128_pow(mont128_setup(p), a, (p - 1) / 2) == p - 1) {
            unsigned z = (unsigned)__builtin_ctzll(k);
            return {p, k >> z, m + z, a};
        }
    }
}

// -----------------------------------------------------------------------------
// Checkpoints & lockstep verifier
// -----------------------------------------------------------------------------
struct Checkpoint {
    u64 idx;
    Rung rung;
    std::string running_hex, state_hex, block_hex;
};

static std::vector<Checkpoint> load_checkpoints(const std::string& path) {
    std::ifstream in(path);
    if (!in) { fprintf(stderr, "cannot open %s\n", path.c_str()); std::exit(1); }
    std::vector<Checkpoint> cps;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        Checkpoint cp;
        char pbuf[64], runb[80], stb[80], blkb[80];
        if (std::sscanf(line.c_str(), "%" SCNu64 "\t%63s\t%u\t%" SCNu64 "\t%u\t%64s\t%64s\t%64s",
                        &cp.idx, pbuf, &cp.rung.m, &cp.rung.k, &cp.rung.a, runb, stb, blkb) != 8) {
            fprintf(stderr, "malformed checkpoint line: %s\n", line.c_str());
            std::exit(1);
        }
        cp.rung.p = parse_u128(pbuf);
        cp.running_hex = runb; cp.state_hex = stb; cp.block_hex = blkb;
        cps.push_back(std::move(cp));
    }
    return cps;
}

static void parse_sha_state(const std::string& hex, u32 h[8]) {
    if (hex.size() != 64) { fprintf(stderr, "bad state hex\n"); std::exit(1); }
    for (int i = 0; i < 8; ++i) {
        if (std::sscanf(hex.c_str() + 8 * i, "%8x", &h[i]) != 1) {
            fprintf(stderr, "bad state word\n"); std::exit(1);
        }
    }
}

struct SegmentTask {
    unsigned r;
    u64 start_idx, end_idx;
    Rung start_rung;
    Checkpoint expected_end;
    std::string start_state_hex;
};

struct ClassStats {
    std::atomic<u64> min_gap{STEP};
    std::atomic<u64> max_gap{0};
    void update(u64 mn, u64 mx) {
        u64 cur = min_gap.load(std::memory_order_relaxed);
        while (mn < cur && !min_gap.compare_exchange_weak(cur, mn, std::memory_order_relaxed)) {}
        cur = max_gap.load(std::memory_order_relaxed);
        while (mx > cur && !max_gap.compare_exchange_weak(cur, mx, std::memory_order_relaxed)) {}
    }
};

static ClassStats CLASS_STATS[52];

struct LaneJob {
    bool active = false;
    SegmentTask task;
    u64 cur_idx = 0;
    Sha256State h_run, h_seg;
    CandStream stream;
    u64 min_gap = STEP, max_gap = 0;
};

template <bool ALL_BASE3>
static void run_segment_queue(const std::vector<SegmentTask>& tasks,
                              std::atomic<size_t>& next_idx,
                              std::atomic<u64>& total_rungs,
                              std::atomic<u64>& total_cands) {
    LaneJob lanes[NUM_LANES];
    u128 p[NUM_LANES];
    u64 k[NUM_LANES];
    unsigned m[NUM_LANES], a[NUM_LANES];

    auto load_lane = [&](int i) -> bool {
        size_t ti = next_idx.fetch_add(1, std::memory_order_relaxed);
        if (ti >= tasks.size()) {
            lanes[i].active = false;
            return false;
        }
        auto& L = lanes[i];
        L.active = true;
        L.task = tasks[ti];
        L.cur_idx = L.task.start_idx;
        parse_sha_state(L.task.start_state_hex, L.h_run.h);
        L.h_run.blocks = L.task.start_idx + 1;
        L.h_seg.init();
        L.min_gap = STEP;
        L.max_gap = 0;
        L.stream.reset_window(L.task.start_rung.p, L.task.r);
        L.stream.next_cand(p[i], k[i], m[i], a[i]);
        return true;
    };

    int active_cnt = 0;
    for (int i = 0; i < NUM_LANES; ++i) if (load_lane(i)) active_cnt++;
    if (active_cnt == 0) return;

    auto fill_dummies = [&]() {
        int ref = -1;
        for (int i = 0; i < NUM_LANES; ++i) if (lanes[i].active) { ref = i; break; }
        if (ref < 0) return;
        for (int i = 0; i < NUM_LANES; ++i) {
            if (!lanes[i].active) {
                p[i] = p[ref]; k[i] = k[ref]; m[i] = m[ref]; a[i] = a[ref];
            }
        }
    };
    fill_dummies();

    u64 local_rungs = 0, local_cands = 0;
    uint8_t enc[64];

    while (active_cnt > 0) {
        local_cands += (u64)active_cnt;
#if defined(__AVX512IFMA__) && defined(__AVX512F__) && defined(__AVX512DQ__)
        uint32_t mask = proth_test_batch<ALL_BASE3>(p, k, m, a);
#else
        uint32_t mask = 0;
        for (int i = 0; i < NUM_LANES; ++i) {
            if (!lanes[i].active) continue;
            if (mont128_pow(mont128_setup(p[i]), a[i], (p[i] - 1) / 2) == p[i] - 1)
                mask |= (1u << i);
        }
#endif
        for (int i = 0; i < NUM_LANES; ++i) {
            if (!lanes[i].active) continue;
            if ((mask >> i) & 1u) {
                auto& L = lanes[i];
                unsigned z = (unsigned)__builtin_ctzll(k[i]);
                Rung x{p[i], k[i] >> z, m[i] + z, a[i]};
                u64 gap = (u64)(x.p - L.stream.prev);
                if (x.p <= L.stream.prev || x.p - L.stream.prev > STEP || x.k >= (ONE << x.m)) {
                    fprintf(stderr, "FATAL: invalid rung r=%u idx=%" PRIu64 "\n", L.task.r, L.cur_idx + 1);
                    std::exit(1);
                }
                if (gap < L.min_gap) L.min_gap = gap;
                if (gap > L.max_gap) L.max_gap = gap;

                encode_rung(x, enc);
                Sha256State::update_dual(L.h_run, L.h_seg, enc);
                L.cur_idx++;
                local_rungs++;

                if (L.cur_idx == L.task.end_idx) {
                    char run_hex[65], st_hex[65], blk_hex[65];
                    L.h_run.hex_digest(run_hex);
                    L.h_run.hex_state(st_hex);
                    L.h_seg.hex_digest(blk_hex);
                    const auto& exp = L.task.expected_end;
                    if (x.p != exp.rung.p || x.m != exp.rung.m || x.k != exp.rung.k || x.a != exp.rung.a ||
                        exp.running_hex != run_hex || exp.state_hex != st_hex || exp.block_hex != blk_hex) {
                        fprintf(stderr, "MISMATCH r=%u seg %" PRIu64 "..%" PRIu64 "\n",
                                L.task.r, L.task.start_idx, L.task.end_idx);
                        std::exit(1);
                    }
                    CLASS_STATS[L.task.r].update(L.min_gap, L.max_gap);
                    if (!load_lane(i)) {
                        active_cnt--;
                        fill_dummies();
                    }
                } else {
                    L.stream.reset_window(x.p, L.task.r);
                    L.stream.next_cand(p[i], k[i], m[i], a[i]);
                }
            } else {
                lanes[i].stream.next_cand(p[i], k[i], m[i], a[i]);
            }
        }
    }
    total_rungs.fetch_add(local_rungs, std::memory_order_relaxed);
    total_cands.fetch_add(local_cands, std::memory_order_relaxed);
}

static void self_test() {
    // 1. Dual SHA-NI vs portable SHA-256
    Sha256State a, b, c;
    a.init(); b.init(); c.init();
    for (int t = 0; t < 100; ++t) {
        uint8_t blk[64];
        for (int j = 0; j < 64; ++j) blk[j] = (uint8_t)(t * 37 + j * 13 + 7);
        Sha256State::update_dual(a, b, blk);
        c.update_block(blk);
    }
    char ha[65], hb[65], hc[65];
    a.hex_digest(ha); b.hex_digest(hb); c.hex_digest(hc);
    if (std::strcmp(ha, hc) != 0 || std::strcmp(hb, hc) != 0) {
        fprintf(stderr, "SHA-NI mismatch\n"); std::exit(1);
    }

    // 2. Verify align_k_down + single-Barrett block_sieve64 across all 28 classes
    std::vector<u32> primes;
    for (u32 l = 3; l <= SIEVE_LIMIT; l += 2) {
        bool pr = true;
        for (u32 t = 3; t * t <= l; t += 2) if (l % t == 0) { pr = false; break; }
        if (pr) primes.push_back(l);
    }
    for (unsigned r : CLASSES) {
        int qi = (class_mod(r) == 39) ? 0 : 1;
        unsigned q = class_mod(r);
        u128 prev = HI - STEP - (u128)r * WIDTH;
        unsigned m = 45;
        while ((ONE << (2 * m - 2)) >= prev + STEP) m--;
        u64 raw = (u64)((prev + STEP - 1) >> m);
        u64 k0 = align_k_down(raw, r, m, qi);
        u64 k_ref = raw - (raw + q - SIEVE.residue[r][m]) % q;
        if (k0 != k_ref) { fprintf(stderr, "align_k_down mismatch r=%u\n", r); std::exit(1); }
        u64 mask = block_sieve64(k0, m, qi);
        for (unsigned j = 0; j < 64; ++j) {
            u128 pj = ((u128)(k0 - (u64)j * q) << m) + 1;
            bool div = false;
            for (u32 l : primes) if (pj % l == 0) { div = true; break; }
            if (div == (bool)((mask >> j) & 1ULL)) {
                fprintf(stderr, "block_sieve64 mismatch r=%u j=%u (sieve<=%u)\n", r, j, SIEVE_LIMIT);
                std::exit(1);
            }
        }
    }

    // 3. Verify BOTH ALL_BASE3 (3-bit window) and general (a<=53 & a=59) vs scalar Mont128
    u128 p[NUM_LANES]; u64 k[NUM_LANES]; unsigned m[NUM_LANES], av[NUM_LANES];
    for (int qi = 0; qi < 2; ++qi) {
        for (int round = 0; round < 20; ++round) {
            int filled = 0;
            for (unsigned r : CLASSES) {
                if ((class_mod(r) == 39 ? 0 : 1) != qi) continue;
                u128 prev = LO + (HI - STEP - LO) * (u128)((round * NUM_LANES + filled) % 1024) / 1023;
                CandStream st;
                st.reset_window(prev, r);
                for (int c_i = 0; c_i < 2 && filled < NUM_LANES; ++c_i) {
                    st.next_cand(p[filled], k[filled], m[filled], av[filled]);
                    if (qi == 1 && round == 0 && filled == NUM_LANES - 2) av[filled] = 53;
                    if (qi == 1 && round == 0 && filled == NUM_LANES - 1) av[filled] = 59;
                    filled++;
                }
                if (filled == NUM_LANES) break;
            }
            while (filled < NUM_LANES) {
                p[filled] = p[0]; k[filled] = k[0]; m[filled] = m[0]; av[filled] = av[0]; filled++;
            }
#if defined(__AVX512IFMA__) && defined(__AVX512F__) && defined(__AVX512DQ__)
            uint32_t got = (qi == 0) ? proth_test_batch<true>(p, k, m, av)
                                     : proth_test_batch<false>(p, k, m, av);
            uint32_t exp = 0;
            for (int i = 0; i < NUM_LANES; ++i) {
                if (mont128_pow(mont128_setup(p[i]), av[i], (p[i] - 1) / 2) == p[i] - 1)
                    exp |= (1u << i);
            }
            if (got != exp) {
                fprintf(stderr, "IFMA %dx mismatch qi=%d round=%d got=0x%08x exp=0x%08x\n", NUM_LANES, qi, round, got, exp);
                std::exit(1);
            }
#endif
        }
    }
    printf("PASS self-test (%dx, sieve<=%u)\n", NUM_LANES, SIEVE_LIMIT);
}

static unsigned argument(const char* s, unsigned lo, unsigned hi) {
    unsigned n;
    const char* end = s + std::strlen(s);
    auto result = std::from_chars(s, end, n);
    if (result.ec != std::errc{} || result.ptr != end || n < lo || n > hi) {
        fprintf(stderr, "expected integer %u..%u, got '%s'\n", lo, hi, s);
        std::exit(2);
    }
    return n;
}

int main(int argc, char** argv) {
#if defined(__AVX512IFMA__) && defined(__AVX512F__) && defined(__AVX512DQ__)
    printf("Proth: AVX-512 IFMA, ");
#else
    printf("Proth: scalar, ");
#endif
#if defined(__SHA__) && defined(__SSSE3__)
    printf("SHA-256: SHA-NI\n");
#else
    printf("SHA-256: portable\n");
#endif
    init_tables();
    const std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "--self-test" && argc == 2) {
        self_test();
        return 0;
    }
    const bool bench = mode == "--bench";
    const bool single = mode == "--verify-class";
    if ((bench && argc == 5) || (single && argc == 5) || (mode == "--verify-all" && argc == 4)) {
        const std::string base_dir = argv[2];
        const std::string cp_dir = bench ? base_dir : base_dir + "/checkpoints";
        const int nthreads = argument(argv[3], 1, 256);
        const size_t max_segs = bench ? argument(argv[4], 1, 4032) : 0;
        const unsigned selected = single ? CLASSES[argument(argv[4], 0, 27)] : 0;
        const unsigned classes = single ? 1 : 28;
        auto t_start = std::chrono::steady_clock::now();
        std::vector<SegmentTask> tasks39, tasks51;
        u64 total_checkpoints = 0;

        for (unsigned r : CLASSES) {
            if (single && r != selected) continue;
            if (single) printf("Verifying residue %u mod %u\n", r, class_mod(r));
            CLASS_STATS[r].min_gap.store(STEP);
            CLASS_STATS[r].max_gap.store(0);
            std::string path = cp_dir + "/class_" + std::to_string(r) + ".checkpoints.tsv";
            auto cps = load_checkpoints(path);
            total_checkpoints += cps.size();
            if (cps.empty() || cps[0].idx != 0) { fprintf(stderr, "bad cp0 r=%u\n", r); std::exit(1); }

            Rung r0 = next_rung_scalar(LO - WIDTH, r);
            if (!valid_rung(r0, r, LO - WIDTH, true) || r0.p != cps[0].rung.p ||
                r0.m != cps[0].rung.m || r0.k != cps[0].rung.k || r0.a != cps[0].rung.a) {
                fprintf(stderr, "cp0 rung mismatch r=%u\n", r); std::exit(1);
            }
            Sha256State s0; s0.init();
            uint8_t enc0[64]; encode_rung(r0, enc0); s0.update_block(enc0);
            char d0[65], st0[65]; s0.hex_digest(d0); s0.hex_state(st0);
            if (cps[0].running_hex != d0 || cps[0].block_hex != d0 || cps[0].state_hex != st0) {
                fprintf(stderr, "cp0 hash mismatch r=%u\n", r); std::exit(1);
            }
            if (!bench && (cps.size() != 253 || cps.back().rung.p < HI || cps.back().rung.p >= HI + STEP)) {
                fprintf(stderr, "final crossing invalid r=%u\n", r); std::exit(1);
            }

            auto& dst = (class_mod(r) == 39) ? tasks39 : tasks51;
            size_t start_j = (bench && cps.size() > 150) ? 150 : 0;
            for (size_t j = start_j; j + 1 < cps.size(); ++j) {
                if (bench && dst.size() >= max_segs) break;
                if (cps[j].rung.p < LO - WIDTH || cps[j].rung.p >= HI ||
                    cps[j].rung.p >= cps[j+1].rung.p || cps[j].idx != j * 1000000ULL ||
                    cps[j+1].idx <= cps[j].idx || cps[j+1].idx - cps[j].idx > 1000000ULL) {
                    fprintf(stderr, "invalid checkpoint interval r=%u j=%zu\n", r, j);
                    return 1;
                }
                SegmentTask st;
                st.r = r;
                st.start_idx = cps[j].idx;
                st.end_idx = cps[j + 1].idx;
                st.start_rung = cps[j].rung;
                st.expected_end = cps[j + 1];
                st.start_state_hex = cps[j].state_hex;
                dst.push_back(std::move(st));
            }
        }

        auto by_height = [](const SegmentTask& a, const SegmentTask& b) { return a.start_rung.p > b.start_rung.p; };
        std::stable_sort(tasks39.begin(), tasks39.end(), by_height);
        std::stable_sort(tasks51.begin(), tasks51.end(), by_height);

        std::atomic<u64> done_rungs{0}, done_cands{0};

        auto run_fam = [&](const std::vector<SegmentTask>& tasks, bool base3, const char* label) {
            if (tasks.empty()) return;
            auto tf0 = std::chrono::steady_clock::now();
            std::atomic<size_t> next_i{0};
            std::atomic<u64> fam_rungs{0}, fam_cands{0};
            std::vector<std::thread> threads;
            for (int t = 0; t < nthreads; ++t) {
                if (base3) threads.emplace_back(run_segment_queue<true>, std::cref(tasks), std::ref(next_i), std::ref(fam_rungs), std::ref(fam_cands));
                else       threads.emplace_back(run_segment_queue<false>, std::cref(tasks), std::ref(next_i), std::ref(fam_rungs), std::ref(fam_cands));
            }
            for (auto& th : threads) th.join();
            double dtf = std::chrono::duration<double>(std::chrono::steady_clock::now() - tf0).count();
            u64 rc = fam_rungs.load(), cc = fam_cands.load();
            done_rungs += rc; done_cands += cc;
            printf("PASS %s (%dx, sieve<=%u): %" PRIu64 " rungs (%zu segs) on %d thr in %.3fs wall | %.1f ns/rung/core | %.2f cands/rung\n",
                   label, NUM_LANES, SIEVE_LIMIT, rc, tasks.size(), nthreads, dtf,
                   dtf * nthreads * 1e9 / (double)rc, (double)cc / (double)rc);
            std::fflush(stdout);
        };

        run_fam(tasks39, true,  "mod-39");
        run_fam(tasks51, false, "mod-51");

        if (!bench) {
            std::ifstream sin(base_dir + "/summary.tsv");
            if (!sin) { fprintf(stderr, "cannot open summary.tsv\n"); std::exit(1); }
            std::string hdr; std::getline(sin, hdr);
            unsigned rows = 0, checked = 0;
            std::string line;
            u64 sum_rungs = 0, global_max_gap = 0;
            while (std::getline(sin, line)) {
                if (line.empty()) continue;
                unsigned sr; char fp[64], lp[64], sha[80];
                u64 cnt, mg, xg, ex;
                if (std::sscanf(line.c_str(), "%u\t%63s\t%63s\t%" SCNu64 "\t%" SCNu64 "\t%" SCNu64 "\t%" SCNu64 "\t%64s",
                                &sr, fp, lp, &cnt, &mg, &xg, &ex, sha) != 8) {
                    fprintf(stderr, "bad summary row\n"); std::exit(1);
                }
                if (rows >= 28 || sr != CLASSES[rows++]) {
                    fprintf(stderr, "unexpected summary class r=%u\n", sr);
                    return 1;
                }
                if (single && sr != selected) continue;
                auto cps = load_checkpoints(cp_dir + "/class_" + std::to_string(sr) + ".checkpoints.tsv");
                u64 got_min = CLASS_STATS[sr].min_gap.load();
                u64 got_max = CLASS_STATS[sr].max_gap.load();
                if (cps[0].rung.p != parse_u128(fp) || cps.back().rung.p != parse_u128(lp) ||
                    cps.back().idx + 1 != cnt || ex != 0 || cps.back().running_hex != sha ||
                    got_min != mg || got_max != xg) {
                    fprintf(stderr, "SUMMARY MISMATCH r=%u min_gap=%llu/%llu max_gap=%llu/%llu\n",
                            sr, (unsigned long long)got_min, (unsigned long long)mg,
                            (unsigned long long)got_max, (unsigned long long)xg);
                    std::exit(1);
                }
                sum_rungs += cnt;
                if (got_max > global_max_gap) global_max_gap = got_max;
                checked++;
            }
            if (rows != 28 || checked != classes || sum_rungs != done_rungs.load() + classes) {
                fprintf(stderr, "summary row/count mismatch\n"); std::exit(1);
            }
            printf("SUMMARY VERIFIED: %u class%s, %" PRIu64 " total rungs, max_gap=%" PRIu64 " <= %" PRIu64 ", 0 exceptions, %u/%u SHA-256 & min/max gaps EXACT MATCH\n",
                   classes, single ? "" : "es", sum_rungs, global_max_gap, STEP, checked, classes);
        }

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        u64 final_rungs = done_rungs.load() + (bench ? 0 : classes);
        double cands_per_rung = (double)done_cands.load() / (double)final_rungs;
        printf("TOTAL PASS (%dx, sieve<=%u): %" PRIu64 " rungs (%zu+%zu segs, %" PRIu64 " cps) on %d threads in %.3fs wall | %.2f core-min | %.1f ns/rung/core | %.2f cands/rung\n",
               NUM_LANES, SIEVE_LIMIT, final_rungs, tasks39.size(), tasks51.size(), total_checkpoints, nthreads,
               dt, dt * nthreads / 60.0, dt * nthreads * 1e9 / (double)final_rungs, cands_per_rung);
        return 0;
    }
    fprintf(stderr, "Usage: %s (--self-test | --bench CHECKPOINTS THREADS SEGMENTS_PER_FAMILY | "
                    "--verify-all DIR THREADS | --verify-class DIR THREADS ID)\n", argv[0]);
    return 2;
}
