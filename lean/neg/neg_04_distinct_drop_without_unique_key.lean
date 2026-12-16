/-
  Negative Control 04 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming dropping DISTINCT preserves cardinality on a bag with multiplicity 2 (BUG4).
-/

import UExprCore

open SQLCert

theorem neg_04_distinct_drop_without_unique_key :
    let rBag : Bag Nat := fun k => if k = 1 then 2 else 0
    bagDistinct rBag 1 = rBag 1 := by
  decide
