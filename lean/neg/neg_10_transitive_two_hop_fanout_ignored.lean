/-
  Negative Control 10 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming 2-hop transitive snowflake join (1-to-1 hop 1 x 1-to-3 hop 2) preserves base SUM.
-/

import InhabitationAndRefinement

open SQLCert

theorem neg_10_transitive_two_hop_fanout_ignored :
    let facts : List FactRow := [⟨1, some 10, 1, 100⟩]
    let dims1 : List DimRow  := [⟨some 10, some 100, 1, some 1⟩]
    let dims2 : List DimRow  := [⟨some 100, none, 3, some 7⟩]
    evalTwoHopJoinSum facts dims1 dims2 = evalBaseSum facts := by
  decide
