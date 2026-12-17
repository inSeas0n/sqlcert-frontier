/*
 * SQLCert v1.0.0 — Zero-Dependency C++20 / AVX-512F Core Engine (csrc/sqlcert_core.cpp)
 *
 * Implements:
 *   - Runtime CPUID + OSXSAVE AVX-512F gate
 *   - Pure AVX-512F 16-lane int32 / 8-lane uint64 U-expression & Kleene 3VL kernels
 *     with masked non-multiple tails
 *   - Grain-aware fan-out multiplicity & semi-join / pre-aggregation squash kernels
 *   - 2-hop transitive join fan-out evaluator
 *   - LEFT JOIN pushdown, NOT IN vs NOT EXISTS, COUNT(*) vs COUNT(col), AVG decomp, ORDER LIMIT
 *   - Zero-dependency FIPS 180-4 SHA-256 canonical certificate hashing
 *
 * Strictly CPU-only (0 B GPU). Zero third-party libraries. Zero UB.
 */

#include "sqlcert_core.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <unordered_map>
#include <utility>
#include <vector>

#if defined(_MSC_VER)
#include <intrin.h>
#endif
#include <immintrin.h>

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#endif

namespace {

static int32_t detect_avx512f_runtime() noexcept {
#if !defined(__AVX512F__)
    return 0;
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int cpu_info[4] = {0, 0, 0, 0};
    __cpuid(cpu_info, 0);
    if (cpu_info[0] < 7) {
        return 0;
    }
    __cpuid(cpu_info, 1);
    const bool has_osxsave = (cpu_info[2] & (1 << 27)) != 0;
    if (!has_osxsave) {
        return 0;
    }
    const unsigned long long xcr0 = _xgetbv(0);
    /* Require XMM (bit 1), YMM (bit 2), opmask (bit 5), ZMM_Hi256 (bit 6), Hi16_ZMM (bit 7) -> 0xE6 */
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) {
        return 0;
    }
    __cpuidex(cpu_info, 7, 0);
    return ((cpu_info[1] & (1 << 16)) != 0) ? 1 : 0;
#elif defined(__GNUC__) || defined(__clang__)
#if defined(__x86_64__) || defined(__i386__)
    return __builtin_cpu_supports("avx512f") ? 1 : 0;
#else
    return 0;
#endif
#else
    return 0;
#endif
}

static inline int32_t cached_avx512f() noexcept {
    static const int32_t flag = detect_avx512f_runtime();
    return flag;
}

static inline uint64_t squash_u64(uint64_t x) noexcept {
    return x == 0ULL ? 0ULL : 1ULL;
}

static inline uint64_t left_mult_u64(uint64_t mu) noexcept {
    return mu == 0ULL ? 1ULL : mu;
}

static inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

static constexpr std::array<uint32_t, 64> kSha256K = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

#if defined(__AVX512F__)
static inline uint64_t hsum_epu64(__m512i v) noexcept {
    alignas(64) uint64_t tmp[8];
    _mm512_store_si512(reinterpret_cast<__m512i*>(tmp), v);
    return (tmp[0] + tmp[4]) + (tmp[2] + tmp[6]) + (tmp[1] + tmp[5]) + (tmp[3] + tmp[7]);
}

static inline uint64_t hmax_epu64(__m512i v) noexcept {
    alignas(64) uint64_t tmp[8];
    _mm512_store_si512(reinterpret_cast<__m512i*>(tmp), v);
    uint64_t m = tmp[0];
    for (int i = 1; i < 8; ++i) {
        if (tmp[i] > m) m = tmp[i];
    }
    return m;
}

/* Pure AVX-512F 64-bit integer lane multiply (without requiring AVX-512DQ _mm512_mullo_epi64).
   Exact low 64 bits of a * b for unsigned 64-bit integers using _mm512_mul_epu32. */
static inline __m512i avx512f_mul_epu64(__m512i a, __m512i b) noexcept {
    const __m512i lo_lo = _mm512_mul_epu32(a, b);
    const __m512i a_hi = _mm512_srli_epi64(a, 32);
    const __m512i b_hi = _mm512_srli_epi64(b, 32);
    const __m512i hi_lo = _mm512_mul_epu32(a_hi, b);
    const __m512i lo_hi = _mm512_mul_epu32(a, b_hi);
    const __m512i cross = _mm512_slli_epi64(_mm512_add_epi64(hi_lo, lo_hi), 32);
    return _mm512_add_epi64(lo_lo, cross);
}
#endif

} /* namespace */

extern "C" {

SQLCERT_API int32_t sqlcert_has_avx512f(void) {
    return cached_avx512f();
}

SQLCERT_API int32_t sqlcert_val3_eq_i64(int32_t a_is_null, int64_t a_val,
                                        int32_t b_is_null, int64_t b_val) {
    if (a_is_null != 0 || b_is_null != 0) {
        return SQLCERT_VAL3_UNKNOWN;
    }
    return (a_val == b_val) ? SQLCERT_VAL3_TRUE : SQLCERT_VAL3_FALSE;
}

SQLCERT_API int32_t sqlcert_val3_not(int32_t a) {
    if (a == SQLCERT_VAL3_FALSE) return SQLCERT_VAL3_TRUE;
    if (a == SQLCERT_VAL3_TRUE)  return SQLCERT_VAL3_FALSE;
    return SQLCERT_VAL3_UNKNOWN;
}

SQLCERT_API int32_t sqlcert_val3_and(int32_t a, int32_t b) {
    if (a == SQLCERT_VAL3_FALSE || b == SQLCERT_VAL3_FALSE) return SQLCERT_VAL3_FALSE;
    if (a == SQLCERT_VAL3_TRUE  && b == SQLCERT_VAL3_TRUE)  return SQLCERT_VAL3_TRUE;
    return SQLCERT_VAL3_UNKNOWN;
}

SQLCERT_API int32_t sqlcert_val3_or(int32_t a, int32_t b) {
    if (a == SQLCERT_VAL3_TRUE  || b == SQLCERT_VAL3_TRUE)  return SQLCERT_VAL3_TRUE;
    if (a == SQLCERT_VAL3_FALSE && b == SQLCERT_VAL3_FALSE) return SQLCERT_VAL3_FALSE;
    return SQLCERT_VAL3_UNKNOWN;
}

SQLCERT_API int32_t sqlcert_val3_ind3(int32_t a) {
    return (a == SQLCERT_VAL3_TRUE) ? 1 : 0;
}

SQLCERT_API int32_t sqlcert_val3_and_batch(const int32_t* a, const int32_t* b,
                                           int32_t* out, size_t n) {
    if (n == 0) return 0;
    if (!a || !b || !out) return -1;
#if defined(__AVX512F__)
    if (cached_avx512f()) {
        const __m512i v0 = _mm512_setzero_si512();
        const __m512i v1 = _mm512_set1_epi32(SQLCERT_VAL3_TRUE);
        const __m512i v2 = _mm512_set1_epi32(SQLCERT_VAL3_UNKNOWN);
        size_t i = 0;
        for (; i + 16 <= n; i += 16) {
            const __m512i va = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(a + i));
            const __m512i vb = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(b + i));
            const __mmask16 m_false = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v0) | _mm512_cmpeq_epi32_mask(vb, v0));
            const __mmask16 m_true = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v1) & _mm512_cmpeq_epi32_mask(vb, v1));
            __m512i res = _mm512_mask_blend_epi32(m_true, v2, v1);
            res = _mm512_mask_blend_epi32(m_false, res, v0);
            _mm512_storeu_si512(reinterpret_cast<__m512i*>(out + i), res);
        }
        if (i < n) {
            const __mmask16 tail = static_cast<__mmask16>((1U << (n - i)) - 1U);
            const __m512i va = _mm512_maskz_loadu_epi32(tail, a + i);
            const __m512i vb = _mm512_maskz_loadu_epi32(tail, b + i);
            const __mmask16 m_false = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v0) | _mm512_cmpeq_epi32_mask(vb, v0));
            const __mmask16 m_true = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v1) & _mm512_cmpeq_epi32_mask(vb, v1));
            __m512i res = _mm512_mask_blend_epi32(m_true, v2, v1);
            res = _mm512_mask_blend_epi32(m_false, res, v0);
            _mm512_mask_storeu_epi32(out + i, tail, res);
        }
        return 0;
    }
#endif
    for (size_t i = 0; i < n; ++i) {
        out[i] = sqlcert_val3_and(a[i], b[i]);
    }
    return 0;
}

SQLCERT_API int32_t sqlcert_val3_or_batch(const int32_t* a, const int32_t* b,
                                          int32_t* out, size_t n) {
    if (n == 0) return 0;
    if (!a || !b || !out) return -1;
#if defined(__AVX512F__)
    if (cached_avx512f()) {
        const __m512i v0 = _mm512_setzero_si512();
        const __m512i v1 = _mm512_set1_epi32(SQLCERT_VAL3_TRUE);
        const __m512i v2 = _mm512_set1_epi32(SQLCERT_VAL3_UNKNOWN);
        size_t i = 0;
        for (; i + 16 <= n; i += 16) {
            const __m512i va = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(a + i));
            const __m512i vb = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(b + i));
            const __mmask16 m_true = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v1) | _mm512_cmpeq_epi32_mask(vb, v1));
            const __mmask16 m_false = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v0) & _mm512_cmpeq_epi32_mask(vb, v0));
            __m512i res = _mm512_mask_blend_epi32(m_false, v2, v0);
            res = _mm512_mask_blend_epi32(m_true, res, v1);
            _mm512_storeu_si512(reinterpret_cast<__m512i*>(out + i), res);
        }
        if (i < n) {
            const __mmask16 tail = static_cast<__mmask16>((1U << (n - i)) - 1U);
            const __m512i va = _mm512_maskz_loadu_epi32(tail, a + i);
            const __m512i vb = _mm512_maskz_loadu_epi32(tail, b + i);
            const __mmask16 m_true = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v1) | _mm512_cmpeq_epi32_mask(vb, v1));
            const __mmask16 m_false = static_cast<__mmask16>(
                _mm512_cmpeq_epi32_mask(va, v0) & _mm512_cmpeq_epi32_mask(vb, v0));
            __m512i res = _mm512_mask_blend_epi32(m_false, v2, v0);
            res = _mm512_mask_blend_epi32(m_true, res, v1);
            _mm512_mask_storeu_epi32(out + i, tail, res);
        }
        return 0;
    }
#endif
    for (size_t i = 0; i < n; ++i) {
        out[i] = sqlcert_val3_or(a[i], b[i]);
    }
    return 0;
}

SQLCERT_API int32_t sqlcert_val3_eq_i64_batch(const uint8_t* a_null, const int64_t* a_val,
                                              const uint8_t* b_null, const int64_t* b_val,
                                              int32_t* out_tag, size_t n) {
    if (n == 0) return 0;
    if (!a_null || !a_val || !b_null || !b_val || !out_tag) return -1;
#if defined(__AVX512F__)
    if (cached_avx512f()) {
        size_t i = 0;
        for (; i + 8 <= n; i += 8) {
            const __m512i va = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(a_val + i));
            const __m512i vb = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(b_val + i));
            const __mmask8 eq_mask = _mm512_cmpeq_epi64_mask(va, vb);
            for (size_t lane = 0; lane < 8; ++lane) {
                if (a_null[i + lane] != 0 || b_null[i + lane] != 0) {
                    out_tag[i + lane] = SQLCERT_VAL3_UNKNOWN;
                } else {
                    out_tag[i + lane] = ((eq_mask >> lane) & 1U) ? SQLCERT_VAL3_TRUE : SQLCERT_VAL3_FALSE;
                }
            }
        }
        if (i < n) {
            const __mmask8 tail = static_cast<__mmask8>((1U << (n - i)) - 1U);
            const __m512i va = _mm512_maskz_loadu_epi64(tail, a_val + i);
            const __m512i vb = _mm512_maskz_loadu_epi64(tail, b_val + i);
            const __mmask8 eq_mask = _mm512_cmpeq_epi64_mask(va, vb);
            for (size_t lane = 0; lane < n - i; ++lane) {
                if (a_null[i + lane] != 0 || b_null[i + lane] != 0) {
                    out_tag[i + lane] = SQLCERT_VAL3_UNKNOWN;
                } else {
                    out_tag[i + lane] = ((eq_mask >> lane) & 1U) ? SQLCERT_VAL3_TRUE : SQLCERT_VAL3_FALSE;
                }
            }
        }
        return 0;
    }
#endif
    for (size_t i = 0; i < n; ++i) {
        out_tag[i] = sqlcert_val3_eq_i64(a_null[i], a_val[i], b_null[i], b_val[i]);
    }
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_bag_distinct_u64(const uint64_t* mults, size_t n,
                                                  SqlCertBagDistinctResult* out) {
    if (!out) return -1;
    out->raw_card = 0;
    out->distinct_card = 0;
    out->double_distinct_card = 0;
    out->distinct_elim_exact = 1;
    out->_pad = 0;
    if (n == 0) return 0;
    if (!mults) return -1;

    uint64_t raw = 0;
    uint64_t dist = 0;
#if defined(__AVX512F__)
    if (cached_avx512f()) {
        const __m512i vzero = _mm512_setzero_si512();
        const __m512i vone  = _mm512_set1_epi64(1);
        __m512i acc_raw  = vzero;
        __m512i acc_dist = vzero;
        size_t i = 0;
        for (; i + 8 <= n; i += 8) {
            const __m512i vm = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(mults + i));
            acc_raw = _mm512_add_epi64(acc_raw, vm);
            const __mmask8 nz = _mm512_cmpneq_epu64_mask(vm, vzero);
            acc_dist = _mm512_add_epi64(acc_dist, _mm512_maskz_mov_epi64(nz, vone));
        }
        if (i < n) {
            const __mmask8 tail = static_cast<__mmask8>((1U << (n - i)) - 1U);
            const __m512i vm = _mm512_maskz_loadu_epi64(tail, mults + i);
            acc_raw = _mm512_add_epi64(acc_raw, vm);
            const __mmask8 nz = static_cast<__mmask8>(_mm512_cmpneq_epu64_mask(vm, vzero) & tail);
            acc_dist = _mm512_add_epi64(acc_dist, _mm512_maskz_mov_epi64(nz, vone));
        }
        raw = hsum_epu64(acc_raw);
        dist = hsum_epu64(acc_dist);
    } else
#endif
    {
        for (size_t i = 0; i < n; ++i) {
            raw += mults[i];
            dist += squash_u64(mults[i]);
        }
    }
    out->raw_card = raw;
    out->distinct_card = dist;
    out->double_distinct_card = dist; /* squash(squash(m)) == squash(m) */
    out->distinct_elim_exact = (raw == dist) ? 1 : 0;
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_grain_batch_u64(
    const uint64_t* fact_mults, const uint64_t* fact_measures,
    const uint64_t* join_mults, size_t n,
    int32_t force_scalar,
    SqlCertFanoutResult* out) {
    if (!out) return -1;
    std::memset(out, 0, sizeof(*out));
    if (n == 0) return 0;
    if (!fact_mults || !fact_measures || !join_mults) return -1;

#if defined(__AVX512F__)
    if (!force_scalar && cached_avx512f()) {
        const __m512i vzero = _mm512_setzero_si512();
        const __m512i vone  = _mm512_set1_epi64(1);
        __m512i acc_base = vzero;
        __m512i acc_inner = vzero;
        __m512i acc_semi = vzero;
        __m512i acc_max_mu = vzero;
        uint64_t fan_rows = 0;

        size_t i = 0;
        for (; i + 8 <= n; i += 8) {
            const __m512i r = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(fact_mults + i));
            const __m512i m = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(fact_measures + i));
            const __m512i mu = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(join_mults + i));

            const __m512i rm = avx512f_mul_epu64(r, m);
            acc_base = _mm512_add_epi64(acc_base, rm);
            acc_inner = _mm512_add_epi64(acc_inner, avx512f_mul_epu64(rm, mu));

            const __mmask8 mu_nz = _mm512_cmpneq_epu64_mask(mu, vzero);
            acc_semi = _mm512_mask_add_epi64(acc_semi, mu_nz, acc_semi, rm);

            const __mmask8 r_active = _mm512_cmpneq_epu64_mask(r, vzero);
            const __m512i active_mu = _mm512_maskz_mov_epi64(r_active, mu);
            acc_max_mu = _mm512_max_epu64(acc_max_mu, active_mu);

            const uint32_t fan_mask = static_cast<uint32_t>(
                r_active & _mm512_cmpgt_epu64_mask(mu, vone));
            fan_rows += static_cast<uint64_t>(__popcnt(fan_mask));
        }

        if (i < n) {
            const __mmask8 tail = static_cast<__mmask8>((1U << (n - i)) - 1U);
            const __m512i r = _mm512_maskz_loadu_epi64(tail, fact_mults + i);
            const __m512i m = _mm512_maskz_loadu_epi64(tail, fact_measures + i);
            const __m512i mu = _mm512_maskz_loadu_epi64(tail, join_mults + i);

            const __m512i rm = avx512f_mul_epu64(r, m);
            acc_base = _mm512_add_epi64(acc_base, rm);
            acc_inner = _mm512_add_epi64(acc_inner, avx512f_mul_epu64(rm, mu));

            const __mmask8 mu_nz = static_cast<__mmask8>(_mm512_cmpneq_epu64_mask(mu, vzero) & tail);
            acc_semi = _mm512_mask_add_epi64(acc_semi, mu_nz, acc_semi, rm);

            const __mmask8 r_active = static_cast<__mmask8>(_mm512_cmpneq_epu64_mask(r, vzero) & tail);
            const __m512i active_mu = _mm512_maskz_mov_epi64(r_active, mu);
            acc_max_mu = _mm512_max_epu64(acc_max_mu, active_mu);

            const uint32_t fan_mask = static_cast<uint32_t>(
                r_active & _mm512_cmpgt_epu64_mask(mu, vone));
            fan_rows += static_cast<uint64_t>(__popcnt(fan_mask));
        }

        const uint64_t base_s = hsum_epu64(acc_base);
        const uint64_t inner_s = hsum_epu64(acc_inner);
        const uint64_t semi_s = hsum_epu64(acc_semi);
        const uint64_t max_m = hmax_epu64(acc_max_mu);
        out->base_sum = base_s;
        out->inner_join_sum = inner_s;
        /* Exact algebraic identity: leftMult(mu) = mu + (1 - squash(mu)) => left = inner + (base - semi) */
        out->left_join_sum = inner_s + (base_s - semi_s);
        out->semijoin_sum = semi_s;
        out->left_preagg_sum = base_s; /* Proved SC2: leftMult(squash(mu)) == 1 unconditionally */
        out->max_join_mult = max_m;
        out->fanout_rows = fan_rows;
        out->fanout_detected = (max_m >= 2ULL) ? 1 : 0;
        out->used_avx512 = 1;
        return 0;
    }
#endif

    uint64_t base_s = 0;
    uint64_t inner_s = 0;
    uint64_t left_s = 0;
    uint64_t semi_s = 0;
    uint64_t max_m = 0;
    uint64_t fan_rows = 0;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (size_t i = 0; i < n; ++i) {
        const uint64_t r = fact_mults[i];
        const uint64_t m = fact_measures[i];
        const uint64_t mu = join_mults[i];
        const uint64_t rm = r * m;
        base_s += rm;
        inner_s += rm * mu;
        left_s += rm * left_mult_u64(mu);
        semi_s += rm * squash_u64(mu);
        if (r > 0ULL) {
            if (mu > max_m) max_m = mu;
            if (mu >= 2ULL) ++fan_rows;
        }
    }
    out->base_sum = base_s;
    out->inner_join_sum = inner_s;
    out->left_join_sum = left_s;
    out->semijoin_sum = semi_s;
    out->left_preagg_sum = base_s;
    out->max_join_mult = max_m;
    out->fanout_rows = fan_rows;
    out->fanout_detected = (max_m >= 2ULL) ? 1 : 0;
    out->used_avx512 = 0;
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_join_fanout_i64(
    const uint8_t* fact_key_null, const int64_t* fact_keys,
    const uint64_t* fact_mults, const uint64_t* fact_measures, size_t n_facts,
    const uint8_t* dim_key_null, const int64_t* dim_keys,
    const uint64_t* dim_mults, size_t n_dims,
    SqlCertFanoutResult* out) {
    if (!out) return -1;
    std::memset(out, 0, sizeof(*out));
    if (n_facts == 0) return 0;
    if (!fact_key_null || !fact_keys || !fact_mults || !fact_measures) return -1;
    if (n_dims > 0 && (!dim_key_null || !dim_keys || !dim_mults)) return -1;

    /* Build exact non-NULL key multiplicity table for dims (NULL keys never match in SQL 3VL). */
    std::unordered_map<int64_t, uint64_t> dim_mu;
    dim_mu.reserve(n_dims * 2 + 16);
    for (size_t j = 0; j < n_dims; ++j) {
        if (dim_key_null[j] == 0) {
            dim_mu[dim_keys[j]] += dim_mults[j];
        }
    }

    std::vector<uint64_t> mu_vec(n_facts, 0ULL);
    for (size_t i = 0; i < n_facts; ++i) {
        if (fact_key_null[i] == 0) {
            const auto it = dim_mu.find(fact_keys[i]);
            if (it != dim_mu.end()) {
                mu_vec[i] = it->second;
            }
        }
    }

    return sqlcert_eval_grain_batch_u64(
        fact_mults, fact_measures, mu_vec.data(), n_facts, 0, out);
}

SQLCERT_API int32_t sqlcert_eval_two_hop_fanout_i64(
    const uint8_t* fact_key_null, const int64_t* fact_keys,
    const uint64_t* fact_mults, const uint64_t* fact_measures, size_t n_facts,
    const uint8_t* d1_key_null, const int64_t* d1_keys,
    const uint8_t* d1_next_null, const int64_t* d1_next_keys,
    const uint64_t* d1_mults, size_t n_d1,
    const uint8_t* d2_key_null, const int64_t* d2_keys,
    const uint64_t* d2_mults, size_t n_d2,
    SqlCertTwoHopResult* out) {
    if (!out) return -1;
    std::memset(out, 0, sizeof(*out));
    if (n_facts == 0) return 0;
    if (!fact_key_null || !fact_keys || !fact_mults || !fact_measures) return -1;
    if (n_d1 > 0 && (!d1_key_null || !d1_keys || !d1_next_null || !d1_next_keys || !d1_mults)) return -1;
    if (n_d2 > 0 && (!d2_key_null || !d2_keys || !d2_mults)) return -1;

    std::unordered_map<int64_t, uint64_t> d2_mu;
    d2_mu.reserve(n_d2 * 2 + 16);
    for (size_t k = 0; k < n_d2; ++k) {
        if (d2_key_null[k] == 0) {
            d2_mu[d2_keys[k]] += d2_mults[k];
        }
    }

    std::unordered_map<int64_t, uint64_t> hop1_mu;
    std::unordered_map<int64_t, uint64_t> hop2_mu;
    hop1_mu.reserve(n_d1 * 2 + 16);
    hop2_mu.reserve(n_d1 * 2 + 16);
    for (size_t j = 0; j < n_d1; ++j) {
        if (d1_key_null[j] == 0) {
            hop1_mu[d1_keys[j]] += d1_mults[j];
            if (d1_next_null[j] == 0) {
                const auto it2 = d2_mu.find(d1_next_keys[j]);
                if (it2 != d2_mu.end()) {
                    hop2_mu[d1_keys[j]] += d1_mults[j] * it2->second;
                }
            }
        }
    }

    uint64_t base_s = 0;
    uint64_t h1_s = 0;
    uint64_t h2_s = 0;
    for (size_t i = 0; i < n_facts; ++i) {
        const uint64_t rm = fact_mults[i] * fact_measures[i];
        base_s += rm;
        if (fact_key_null[i] == 0) {
            const auto it1 = hop1_mu.find(fact_keys[i]);
            if (it1 != hop1_mu.end()) h1_s += rm * it1->second;
            const auto it2 = hop2_mu.find(fact_keys[i]);
            if (it2 != hop2_mu.end()) h2_s += rm * it2->second;
        }
    }
    out->base_sum = base_s;
    out->hop1_sum = h1_s;
    out->hop2_sum = h2_s;
    out->fanout_detected = (h2_s > base_s) ? 1 : 0;
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_left_pushdown(
    int32_t mode, const int64_t* s_vals, size_t n_s,
    int32_t on_matched, int64_t target,
    SqlCertLeftPushdownResult* out) {
    if (!out) return -1;
    std::memset(out, 0, sizeof(*out));
    if (n_s > 0 && !s_vals) return -1;

    const int32_t on_val3 = (on_matched != 0) ? SQLCERT_VAL3_TRUE : SQLCERT_VAL3_FALSE;
    const int32_t p_null = (mode == 0) ? SQLCERT_VAL3_UNKNOWN : SQLCERT_VAL3_TRUE;

    uint64_t on_matches = 0;
    uint64_t where_matched = 0;
    uint64_t pushed_matches = 0;
    for (size_t i = 0; i < n_s; ++i) {
        const int32_t p_some = (s_vals[i] == target) ? SQLCERT_VAL3_TRUE : SQLCERT_VAL3_FALSE;
        const uint64_t on_ind = static_cast<uint64_t>(sqlcert_val3_ind3(on_val3));
        const uint64_t w_ind = static_cast<uint64_t>(sqlcert_val3_ind3(p_some));
        const uint64_t both_ind = static_cast<uint64_t>(
            sqlcert_val3_ind3(sqlcert_val3_and(on_val3, p_some)));
        on_matches += on_ind;
        where_matched += on_ind * w_ind;
        pushed_matches += both_ind;
    }

    const uint64_t where_cnt = (on_matches == 0ULL)
        ? static_cast<uint64_t>(sqlcert_val3_ind3(p_null))
        : where_matched;
    const uint64_t on_cnt = left_mult_u64(pushed_matches);
    out->where_count = where_cnt;
    out->on_push_count = on_cnt;
    out->pushdown_exact = (where_cnt == on_cnt) ? 1 : 0;
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_not_in_vs_not_exists(
    int32_t probe_is_null, int64_t probe_val,
    const uint8_t* sub_is_null, const int64_t* sub_vals, size_t n_sub,
    SqlCertNotInResult* out) {
    if (!out) return -1;
    std::memset(out, 0, sizeof(*out));
    if (n_sub > 0 && (!sub_is_null || !sub_vals)) return -1;

    int32_t ni = SQLCERT_VAL3_TRUE;
    int32_t ne = SQLCERT_VAL3_TRUE;
    for (size_t i = 0; i < n_sub; ++i) {
        const int32_t eq = sqlcert_val3_eq_i64(probe_is_null, probe_val, sub_is_null[i], sub_vals[i]);
        ni = sqlcert_val3_and(ni, sqlcert_val3_not(eq));
        if (eq == SQLCERT_VAL3_TRUE) {
            ne = SQLCERT_VAL3_FALSE;
        }
    }
    const int32_t ni_ind = sqlcert_val3_ind3(ni);
    const int32_t ne_ind = sqlcert_val3_ind3(ne);
    out->not_in_tag = ni;
    out->not_in_ind3 = ni_ind;
    out->not_exists_tag = ne;
    out->not_exists_ind3 = ne_ind;
    out->ind3_equal = (ni_ind == ne_ind) ? 1 : 0;
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_count_star_vs_col(
    const uint8_t* col_is_null, size_t n,
    SqlCertCountResult* out) {
    if (!out) return -1;
    out->count_star = static_cast<uint64_t>(n);
    out->count_col = 0;
    out->counts_equal = 1;
    out->_pad = 0;
    if (n == 0) return 0;
    if (!col_is_null) return -1;

    uint64_t non_null = 0;
    for (size_t i = 0; i < n; ++i) {
        if (col_is_null[i] == 0) {
            ++non_null;
        }
    }
    out->count_col = non_null;
    out->counts_equal = (non_null == static_cast<uint64_t>(n)) ? 1 : 0;
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_avg_decomp_i64(
    int64_t s1, int64_t n1, int64_t s2, int64_t n2,
    SqlCertAvgDecompResult* out) {
    if (!out) return -1;
    const int64_t lhs = 2LL * n1 * n2 * (s1 + s2);
    const int64_t rhs = (s1 * n2 + s2 * n1) * (n1 + n2);
    out->true_cross = lhs;
    out->avg_of_avg_cross = rhs;
    out->avg_of_avg_exact = (lhs == rhs) ? 1 : 0;
    out->_pad = 0;
    return 0;
}

SQLCERT_API int32_t sqlcert_eval_order_limit_u64(
    const uint64_t* keys, const uint64_t* ids, size_t n, size_t limit,
    uint64_t* out_keys, uint64_t* out_ids, size_t* out_len, int32_t* out_unique_keys) {
    if (!out_len || !out_unique_keys) return -1;
    if (n > 0 && (!keys || !ids)) return -1;
    if (limit > 0 && n > 0 && (!out_keys || !out_ids)) return -1;

    std::vector<std::pair<uint64_t, uint64_t>> items;
    items.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        items.emplace_back(keys[i], ids[i]);
    }
    std::stable_sort(items.begin(), items.end(), [](const auto& a, const auto& b) {
        if (a.first != b.first) return a.first < b.first;
        return a.second < b.second;
    });

    int32_t unique = 1;
    for (size_t i = 1; i < items.size(); ++i) {
        if (items[i].first == items[i - 1].first) {
            unique = 0;
            break;
        }
    }
    const size_t take_n = std::min(n, limit);
    for (size_t i = 0; i < take_n; ++i) {
        out_keys[i] = items[i].first;
        out_ids[i] = items[i].second;
    }
    *out_len = take_n;
    *out_unique_keys = unique;
    return 0;
}

SQLCERT_API int32_t sqlcert_sha256_hex(const uint8_t* data, size_t len, char* out_hex65) {
    if (!out_hex65) return -1;
    if (len > 0 && !data) return -1;

    std::vector<uint8_t> buf;
    buf.reserve(len + 72);
    if (len > 0) {
        buf.insert(buf.end(), data, data + len);
    }
    buf.push_back(0x80U);
    while ((buf.size() % 64U) != 56U) {
        buf.push_back(0x00U);
    }
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    for (int i = 7; i >= 0; --i) {
        buf.push_back(static_cast<uint8_t>((bit_len >> (8 * i)) & 0xFFU));
    }

    uint32_t h[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };

    const size_t n_blocks = buf.size() / 64U;
    uint32_t w[64];
    for (size_t blk = 0; blk < n_blocks; ++blk) {
        const uint8_t* p = buf.data() + blk * 64U;
        for (size_t i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(p[4 * i]) << 24) |
                   (static_cast<uint32_t>(p[4 * i + 1]) << 16) |
                   (static_cast<uint32_t>(p[4 * i + 2]) << 8) |
                   static_cast<uint32_t>(p[4 * i + 3]);
        }
        for (size_t i = 16; i < 64; ++i) {
            const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
            const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
        uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
        for (size_t i = 0; i < 64; ++i) {
            const uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            const uint32_t ch = (e & f) ^ ((~e) & g);
            const uint32_t temp1 = hh + s1 + ch + kSha256K[i] + w[i];
            const uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            const uint32_t temp2 = s0 + maj;
            hh = g;
            g = f;
            f = e;
            e = d + temp1;
            d = c;
            c = b;
            b = a;
            a = temp1 + temp2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }

    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            out_hex65[i * 8 + j] = kHex[(h[i] >> (28 - 4 * j)) & 0xFU];
        }
    }
    out_hex65[64] = '\0';
    return 0;
}

} /* extern "C" */

#if defined(_MSC_VER)
#pragma float_control(pop)
#endif
