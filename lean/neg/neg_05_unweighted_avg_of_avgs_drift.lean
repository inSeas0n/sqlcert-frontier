/-
  Negative Control 05 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming unweighted AVG(AVG_p) equals exact combined AVG under unequal counts (BUG5).
-/

import EqSatAIAndAggOrder

open SQLCert

theorem neg_05_unweighted_avg_of_avgs_drift :
    (2 : Int) * 2 * 3 * (0 + 7) = (0 * 3 + 7 * 2) * (2 + 3) := by
  decide
