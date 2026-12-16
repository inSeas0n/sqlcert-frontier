/-
  Negative Control 01 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming fan-out multiplicity mu = 2 still preserves base SUM (BUG1).
-/

import InhabitationAndRefinement

open SQLCert

theorem neg_01_fanout_mult2_claims_sum_preserved :
    let facts : List FactRow := [⟨1, some 1, 1, 13⟩, ⟨2, some 2, 1, 5⟩]
    let dims  : List DimRow  := [⟨some 1, none, 2, some 1⟩, ⟨some 2, none, 2, some 2⟩]
    evalInnerJoinSum facts dims = evalBaseSum facts := by
  decide
