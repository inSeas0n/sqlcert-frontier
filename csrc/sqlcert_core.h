/*
 * SQLCert v1.0.0 — Frozen C-ABI Header (csrc/sqlcert_core.h)
 * Zero-dependency C++20 / AVX-512F U-expression bag/3VL/grain-multiplicity evaluator
 * and canonical FIPS 180-4 SHA-256 certificate digest engine.
 *
 * Strictly CPU-only (0 B GPU). Deterministic zero-FMA /fp:precise hygiene.
 */

#ifndef SQLCERT_CORE_H
#define SQLCERT_CORE_H

#include <stddef.h>
#include <stdint.h>

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#endif

#if defined(_WIN32)
#define SQLCERT_API __declspec(dllexport)
#else
#define SQLCERT_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Kleene 3-Valued Logic canonical tags matching Lean Val3.toNat */
#define SQLCERT_VAL3_FALSE   0
#define SQLCERT_VAL3_TRUE    1
#define SQLCERT_VAL3_UNKNOWN 2

typedef struct SqlCertBagDistinctResult {
    uint64_t raw_card;
    uint64_t distinct_card;
    uint64_t double_distinct_card;
    int32_t  distinct_elim_exact;
    int32_t  _pad;
} SqlCertBagDistinctResult;

typedef struct SqlCertFanoutResult {
    uint64_t base_sum;
    uint64_t inner_join_sum;
    uint64_t left_join_sum;
    uint64_t semijoin_sum;
    uint64_t left_preagg_sum;
    uint64_t max_join_mult;
    uint64_t fanout_rows;
    int32_t  fanout_detected;
    int32_t  used_avx512;
} SqlCertFanoutResult;

typedef struct SqlCertTwoHopResult {
    uint64_t base_sum;
    uint64_t hop1_sum;
    uint64_t hop2_sum;
    int32_t  fanout_detected;
    int32_t  _pad;
} SqlCertTwoHopResult;

typedef struct SqlCertLeftPushdownResult {
    uint64_t where_count;
    uint64_t on_push_count;
    int32_t  pushdown_exact;
    int32_t  _pad;
} SqlCertLeftPushdownResult;

typedef struct SqlCertNotInResult {
    int32_t not_in_tag;
    int32_t not_in_ind3;
    int32_t not_exists_tag;
    int32_t not_exists_ind3;
    int32_t ind3_equal;
    int32_t _pad;
} SqlCertNotInResult;

typedef struct SqlCertCountResult {
    uint64_t count_star;
    uint64_t count_col;
    int32_t  counts_equal;
    int32_t  _pad;
} SqlCertCountResult;

typedef struct SqlCertAvgDecompResult {
    int64_t true_cross;
    int64_t avg_of_avg_cross;
    int32_t avg_of_avg_exact;
    int32_t _pad;
} SqlCertAvgDecompResult;

/* Runtime CPUID + OSXSAVE check for AVX-512F support. */
SQLCERT_API int32_t sqlcert_has_avx512f(void);

/* Scalar & AVX-512F batched Kleene 3VL primitives. */
SQLCERT_API int32_t sqlcert_val3_eq_i64(int32_t a_is_null, int64_t a_val,
                                        int32_t b_is_null, int64_t b_val);
SQLCERT_API int32_t sqlcert_val3_not(int32_t a);
SQLCERT_API int32_t sqlcert_val3_and(int32_t a, int32_t b);
SQLCERT_API int32_t sqlcert_val3_or(int32_t a, int32_t b);
SQLCERT_API int32_t sqlcert_val3_ind3(int32_t a);

SQLCERT_API int32_t sqlcert_val3_and_batch(const int32_t* a, const int32_t* b,
                                           int32_t* out, size_t n);
SQLCERT_API int32_t sqlcert_val3_or_batch(const int32_t* a, const int32_t* b,
                                          int32_t* out, size_t n);
SQLCERT_API int32_t sqlcert_val3_eq_i64_batch(const uint8_t* a_null, const int64_t* a_val,
                                              const uint8_t* b_null, const int64_t* b_val,
                                              int32_t* out_tag, size_t n);

/* Bag DISTINCT / squash evaluation (AVX-512F 8-lane uint64 with masked tail). */
SQLCERT_API int32_t sqlcert_eval_bag_distinct_u64(const uint64_t* mults, size_t n,
                                                  SqlCertBagDistinctResult* out);

/* Grain-aware join fan-out evaluation over nullable fact/dim relations. */
SQLCERT_API int32_t sqlcert_eval_join_fanout_i64(
    const uint8_t* fact_key_null, const int64_t* fact_keys,
    const uint64_t* fact_mults, const uint64_t* fact_measures, size_t n_facts,
    const uint8_t* dim_key_null, const int64_t* dim_keys,
    const uint64_t* dim_mults, size_t n_dims,
    SqlCertFanoutResult* out);

/* Pure AVX-512F high-throughput grain fan-out batch kernel over pre-indexed mu_s vector. */
SQLCERT_API int32_t sqlcert_eval_grain_batch_u64(
    const uint64_t* fact_mults, const uint64_t* fact_measures,
    const uint64_t* join_mults, size_t n,
    int32_t force_scalar,
    SqlCertFanoutResult* out);

/* 2-hop transitive join fan-out evaluation (facts ⋈ dims1 ⋈ dims2). */
SQLCERT_API int32_t sqlcert_eval_two_hop_fanout_i64(
    const uint8_t* fact_key_null, const int64_t* fact_keys,
    const uint64_t* fact_mults, const uint64_t* fact_measures, size_t n_facts,
    const uint8_t* d1_key_null, const int64_t* d1_keys,
    const uint8_t* d1_next_null, const int64_t* d1_next_keys,
    const uint64_t* d1_mults, size_t n_d1,
    const uint8_t* d2_key_null, const int64_t* d2_keys,
    const uint64_t* d2_mults, size_t n_d2,
    SqlCertTwoHopResult* out);

/* LEFT JOIN WHERE vs ON predicate pushdown (SC3 / BUG2). */
SQLCERT_API int32_t sqlcert_eval_left_pushdown(
    int32_t mode, const int64_t* s_vals, size_t n_s,
    int32_t on_matched, int64_t target,
    SqlCertLeftPushdownResult* out);

/* NOT IN vs NOT EXISTS 3VL evaluation (BUG3). */
SQLCERT_API int32_t sqlcert_eval_not_in_vs_not_exists(
    int32_t probe_is_null, int64_t probe_val,
    const uint8_t* sub_is_null, const int64_t* sub_vals, size_t n_sub,
    SqlCertNotInResult* out);

/* COUNT(*) vs COUNT(col) non-NULL evaluation. */
SQLCERT_API int32_t sqlcert_eval_count_star_vs_col(
    const uint8_t* col_is_null, size_t n,
    SqlCertCountResult* out);

/* Exact (SUM, COUNT) cross-multiplied AVG decomposition check (SC5 / BUG5). */
SQLCERT_API int32_t sqlcert_eval_avg_decomp_i64(
    int64_t s1, int64_t n1, int64_t s2, int64_t n2,
    SqlCertAvgDecompResult* out);

/* Deterministic ORDER BY key LIMIT m + unique tie-breaker check. */
SQLCERT_API int32_t sqlcert_eval_order_limit_u64(
    const uint64_t* keys, const uint64_t* ids, size_t n, size_t limit,
    uint64_t* out_keys, uint64_t* out_ids, size_t* out_len, int32_t* out_unique_keys);

/* Canonical FIPS 180-4 SHA-256 hex digest (writes 64 hex chars + NUL -> 65 bytes). */
SQLCERT_API int32_t sqlcert_sha256_hex(const uint8_t* data, size_t len, char* out_hex65);

#ifdef __cplusplus
}
#endif

#if defined(_MSC_VER)
#pragma float_control(pop)
#endif

#endif /* SQLCERT_CORE_H */
