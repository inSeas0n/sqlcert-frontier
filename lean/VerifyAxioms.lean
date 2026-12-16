/-
  SQLCert — Axiom Audit Gate (VerifyAxioms.lean)
  Audits every public theorem across all 5 Pure-Init Lean 4.37.0 modules.
  Expected: 0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler,
  0 Classical.choice, 0 custom axioms.
-/

import UExprCore
import GrainFanoutAlgebra
import NullAndJoinRewrites
import EqSatAIAndAggOrder
import InhabitationAndRefinement

-- Module 1: UExprCore
#print axioms SQLCert.Val3.kNot_involutive
#print axioms SQLCert.Val3.kAnd_comm
#print axioms SQLCert.Val3.kAnd_assoc
#print axioms SQLCert.Val3.kOr_comm
#print axioms SQLCert.Val3.kNot_kAnd
#print axioms SQLCert.Val3.kNot_kOr
#print axioms SQLCert.Val3.ind3_le_one
#print axioms SQLCert.Val3.ind3_kAnd
#print axioms SQLCert.Val3.ind3_eq_one_iff
#print axioms SQLCert.Val3.ind3_eq_zero_iff
#print axioms SQLCert.squash_zero
#print axioms SQLCert.squash_succ
#print axioms SQLCert.squash_le_one
#print axioms SQLCert.squash_idempotent
#print axioms SQLCert.squash_of_pos
#print axioms SQLCert.squash_eq_self_of_le_one
#print axioms SQLCert.squash_mul
#print axioms SQLCert.listSum_nil
#print axioms SQLCert.listSum_cons
#print axioms SQLCert.listSum_append
#print axioms SQLCert.listSum_congr
#print axioms SQLCert.listSum_le_listSum
#print axioms SQLCert.listSum_mul_left
#print axioms SQLCert.listSum_mul_right
#print axioms SQLCert.listSum_const_zero
#print axioms SQLCert.listSum_ge_mem
#print axioms SQLCert.distinct_idempotent_pointwise
#print axioms SQLCert.distinct_elim_under_key_SC4
#print axioms SQLCert.distinct_drop_fails_without_key_BUG4
#print axioms SQLCert.bagSelect_kAnd
#print axioms SQLCert.bagSelect_comm

-- Module 2: GrainFanoutAlgebra
#print axioms SQLCert.grainUnique_implies_row_mult_le_one
#print axioms SQLCert.joinedSumMeasure_eq_double_sum
#print axioms SQLCert.grain_preservation_inner_SC1
#print axioms SQLCert.leftMult_of_le_one
#print axioms SQLCert.grain_preservation_left_SC1
#print axioms SQLCert.fanout_inflation_lower_bound_BUG1
#print axioms SQLCert.semijoin_squash_repair_exact_SC2
#print axioms SQLCert.semijoin_repair_never_inflates
#print axioms SQLCert.leftPreagg_repair_unconditional_SC2
#print axioms SQLCert.transitive_two_hop_fanout_lb
#print axioms SQLCert.transitive_two_hop_fanout_ge_two

-- Module 3: NullAndJoinRewrites
#print axioms SQLCert.leftJoin_strict_where_equals_inner
#print axioms SQLCert.leftJoin_where_pushdown_SC3
#print axioms SQLCert.leftJoin_strict_where_drops_unmatched_BUG2
#print axioms SQLCert.notIn_eq_notExists_of_notNull
#print axioms SQLCert.sqlNotExists_tru_of_no_match
#print axioms SQLCert.notIn_null_poison_BUG3
#print axioms SQLCert.notIn_ind3_eq_notExists_iff_notNull
#print axioms SQLCert.countCol_le_countStar
#print axioms SQLCert.countStar_eq_countCol_iff_notNull
#print axioms SQLCert.null_eq_null_is_unk
#print axioms SQLCert.null_eq_null_ind3_zero
#print axioms SQLCert.joinMult_null_key_zero

-- Module 4: EqSatAIAndAggOrder
#print axioms SQLCert.satisfies_combineSame
#print axioms SQLCert.satisfies_join_left
#print axioms SQLCert.rewriteStep_preserves_facts
#print axioms SQLCert.rewriteStep_equiv_dropDistinct
#print axioms SQLCert.rewriteStep_equiv_countCol
#print axioms SQLCert.rewriteTrace_preserves_facts
#print axioms SQLCert.listSumInt_append
#print axioms SQLCert.listCount_append
#print axioms SQLCert.avg_drift_factorization
#print axioms SQLCert.avg_of_avgs_exact_iff_SC5
#print axioms SQLCert.avg_of_avgs_drift_BUG5
#print axioms SQLCert.sorted_unique_eq
#print axioms SQLCert.order_limit_unique_tiebreaker_eq
#print axioms SQLCert.order_limit_nonunique_ambiguous

-- Module 5: InhabitationAndRefinement
#print axioms SQLCert.evalInnerJoinSum_refines_double_sum
#print axioms SQLCert.evalLeftPreaggSum_refines_base
#print axioms SQLCert.inhabit_SC1_inner
#print axioms SQLCert.inhabit_BUG1_and_SC2_repair
#print axioms SQLCert.inhabit_SC3_left_pushdown
#print axioms SQLCert.inhabit_BUG3_notIn_null_poison
#print axioms SQLCert.inhabit_SC4_and_BUG4
#print axioms SQLCert.inhabit_countStar_vs_countCol
#print axioms SQLCert.inhabit_null_eq_null_rejected
#print axioms SQLCert.inhabit_transitive_two_hop_fanout
#print axioms SQLCert.inhabit_eqsat_ai_trace
#print axioms SQLCert.inhabit_order_limit_unique
