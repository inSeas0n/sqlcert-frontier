/-
  Negative Control 09 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming EqSat-AI accepts dropDistinctUnderUnique when isUnique = false.
-/

import EqSatAIAndAggOrder

open SQLCert

theorem neg_09_unsound_eqsat_rewrite_step_accepted :
    let fBad : AbstractFacts := { isUnique := false, notNull := true, grainMultLeOne := true }
    ruleGuard RewriteRule.dropDistinctUnderUnique fBad = true := by
  decide
