/-
  SQLCert — Module 5: InhabitationAndRefinement
  Constructive Non-Vacuity Inhabitation Witnesses for Every Major Theorem +
  Executable Finite-Relation U-Expression / 3VL / Fan-Out / Order Evaluator
  Shared Directly With EmitGoldenVectors.lean (4-Way Semantic Fidelity Guard).

  Zero Mathlib, zero sorryAx, zero native_decide, zero bv_decide, zero grind,
  zero Classical.choice.
-/

import UExprCore
import GrainFanoutAlgebra
import NullAndJoinRewrites
import EqSatAIAndAggOrder

namespace SQLCert

/-! ### Part 1: Executable Finite-Relation Evaluator (Shared With Golden Vectors) -/

/-- Row with optional integer join key, multiplicity, and non-negative integer measure. -/
structure FactRow where
  rowId : Nat
  joinKey : Option Nat
  mult : Nat
  measure : Nat
  deriving DecidableEq, Repr, BEq

/-- Dimension row with optional join key, optional secondary key (for 2-hop), and multiplicity. -/
structure DimRow where
  joinKey : Option Nat
  nextKey : Option Nat
  mult : Nat
  val : Option Nat
  deriving DecidableEq, Repr, BEq

/-- Executable per-key join multiplicity over concrete `DimRow` list. -/
def evalJoinMult (dims : List DimRow) (k : Option Nat) : Nat :=
  joinMult dims DimRow.mult DimRow.joinKey k

/-- Executable base `SUM` over `FactRow` list. -/
def evalBaseSum (facts : List FactRow) : Nat :=
  sumMeasure facts FactRow.mult FactRow.measure

/-- Executable `INNER JOIN` `SUM` over `FactRow` × `DimRow`. -/
def evalInnerJoinSum (facts : List FactRow) (dims : List DimRow) : Nat :=
  joinedSumMeasure facts FactRow.mult FactRow.joinKey FactRow.measure dims DimRow.mult DimRow.joinKey

/-- Executable `LEFT JOIN` `SUM` over `FactRow` × `DimRow`. -/
def evalLeftJoinSum (facts : List FactRow) (dims : List DimRow) : Nat :=
  leftJoinSumMeasure facts FactRow.mult FactRow.joinKey FactRow.measure dims DimRow.mult DimRow.joinKey

/-- Executable semi-join / pre-aggregation repaired `INNER JOIN` `SUM`. -/
def evalSemijoinSum (facts : List FactRow) (dims : List DimRow) : Nat :=
  semijoinSumMeasure facts FactRow.mult FactRow.joinKey FactRow.measure dims DimRow.mult DimRow.joinKey

/-- Executable pre-aggregated `LEFT JOIN` `SUM`. -/
def evalLeftPreaggSum (facts : List FactRow) (dims : List DimRow) : Nat :=
  leftPreaggSumMeasure facts FactRow.mult FactRow.joinKey FactRow.measure dims DimRow.mult DimRow.joinKey

/-- Maximum per-key join multiplicity across active fact rows (`≥ 2` triggers fan-out guard). -/
def evalMaxJoinMult (facts : List FactRow) (dims : List DimRow) : Nat :=
  facts.foldl (fun acc r =>
    if r.mult > 0 then
      let mu := evalJoinMult dims r.joinKey
      if mu > acc then mu else acc
    else acc) 0

/-- Executable 2-hop transitive join `SUM` (`facts ⋈ dims1 ⋈ dims2`). -/
def evalTwoHopJoinSum (facts : List FactRow) (dims1 : List DimRow) (dims2 : List DimRow) : Nat :=
  listSum facts (fun r =>
    r.mult *
    twoHopJoinMult dims1 DimRow.mult DimRow.joinKey DimRow.nextKey dims2 DimRow.mult DimRow.joinKey r.joinKey *
    r.measure)

/-- Executable deterministic insertion sort by `(key, id)` for `ORDER BY key LIMIT m`. -/
def insertByKey (item : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | []      => [item]
  | y :: ys =>
    if item.1 < y.1 then item :: y :: ys
    else if item.1 == y.1 && item.2 <= y.2 then item :: y :: ys
    else y :: insertByKey item ys

def sortByKey : List (Nat × Nat) → List (Nat × Nat)
  | []      => []
  | x :: xs => insertByKey x (sortByKey xs)

def evalOrderLimit (rows : List (Nat × Nat)) (lim : Nat) : List (Nat × Nat) :=
  (sortByKey rows).take lim

/-- Decidable check whether all keys in `(key, id)` list are pairwise distinct. -/
def hasUniqueKeys : List (Nat × Nat) → Bool
  | []      => true
  | x :: xs => !(xs.any (fun y => y.1 == x.1)) && hasUniqueKeys xs

/-! ### Part 2: Refinement Identities Connecting Executable Evaluator to Formal Theorems -/

theorem evalInnerJoinSum_refines_double_sum (facts : List FactRow) (dims : List DimRow) :
    listSum facts (fun r =>
      listSum dims (fun d =>
        (r.mult * d.mult * Val3.ind3 (Val3.eqOpt r.joinKey d.joinKey)) * r.measure))
    = evalInnerJoinSum facts dims :=
  joinedSumMeasure_eq_double_sum facts FactRow.mult FactRow.joinKey FactRow.measure
    dims DimRow.mult DimRow.joinKey

theorem evalLeftPreaggSum_refines_base (facts : List FactRow) (dims : List DimRow) :
    evalLeftPreaggSum facts dims = evalBaseSum facts :=
  leftPreagg_repair_unconditional_SC2 facts FactRow.mult FactRow.joinKey FactRow.measure
    dims DimRow.mult DimRow.joinKey

/-! ### Part 3: Constructive Non-Vacuity Inhabitation Witnesses -/

/-- Non-vacuity witness for `SC1` (`INNER JOIN` exact grain preservation: `100 + 250 = 350`). -/
theorem inhabit_SC1_inner :
    let facts : List FactRow := [⟨1, some 10, 1, 100⟩, ⟨2, some 20, 1, 250⟩]
    let dims  : List DimRow  := [⟨some 10, none, 1, some 1⟩, ⟨some 20, none, 1, some 2⟩]
    evalInnerJoinSum facts dims = evalBaseSum facts ∧ evalBaseSum facts = 350 := by
  decide

/-- Non-vacuity witness for `BUG1` & `SC2` (Order-to-LineItem fan-out `13*15 + 5*16 = 275 ≠ 18`,
    repaired by semi-join squash back to exact `18`). -/
theorem inhabit_BUG1_and_SC2_repair :
    let facts : List FactRow := [⟨1, some 1, 1, 13⟩, ⟨2, some 2, 1, 5⟩]
    let dims  : List DimRow  := [⟨some 1, none, 15, some 1⟩, ⟨some 2, none, 16, some 2⟩]
    evalBaseSum facts = 18 ∧
    evalInnerJoinSum facts dims = 275 ∧
    evalSemijoinSum facts dims = 18 ∧
    evalLeftPreaggSum facts dims = 18 := by
  decide

/-- Non-vacuity witness for `SC3` (NULL-preserving `WHERE S.val IS NULL OR S.val > 0` pushdown). -/
theorem inhabit_SC3_left_pushdown :
    let pred : Option Nat → Val3 := fun o =>
      match o with
      | none   => Val3.tru
      | some v => if v > 0 then Val3.tru else Val3.fls
    leftJoinWhereMult [10] (fun _ => 1) (fun _ => Val3.fls) pred =
      leftJoinOnPushMult [10] (fun _ => 1) (fun _ => Val3.fls) pred := by
  decide

/-- Non-vacuity witness for `BUG3` (`x = 1 NOT IN (0, NULL)` = `UNKNOWN` -> `0`, `NOT EXISTS` -> `1`). -/
theorem inhabit_BUG3_notIn_null_poison :
    Val3.ind3 (sqlNotIn (some (1 : Nat)) [some 0, none]) = 0 ∧
    Val3.ind3 (sqlNotExists (some (1 : Nat)) [some 0, none]) = 1 ∧
    Val3.ind3 (sqlNotIn (some (1 : Nat)) [some 0, some 2]) =
      Val3.ind3 (sqlNotExists (some (1 : Nat)) [some 0, some 2]) := by
  decide

/-- Non-vacuity witness for `SC4` vs `BUG4` (`DISTINCT` under key vs bag multiplicity 2). -/
theorem inhabit_SC4_and_BUG4 :
    let rUnique : Bag Nat := fun k => if k = 1 then 1 else 0
    let rBag    : Bag Nat := fun k => if k = 1 then 2 else 0
    bagDistinct rUnique 1 = rUnique 1 ∧
    bagDistinct rBag 1 = 1 ∧
    rBag 1 = 2 := by
  decide

/-- Non-vacuity witness for `COUNT(*)` vs `COUNT(col)` with and without NULLs. -/
theorem inhabit_countStar_vs_countCol :
    countStar [some (1 : Nat), some 2, some 3] = countCol [some (1 : Nat), some 2, some 3] ∧
    countStar [some (1 : Nat), none, some 3] = 3 ∧
    countCol [some (1 : Nat), none, some 3] = 2 := by
  decide

/-- Non-vacuity witness for `NULL = NULL` join non-matching (`evalInnerJoinSum = 0`). -/
theorem inhabit_null_eq_null_rejected :
    let facts : List FactRow := [⟨1, none, 1, 500⟩]
    let dims  : List DimRow  := [⟨none, none, 3, none⟩]
    evalJoinMult dims none = 0 ∧
    evalInnerJoinSum facts dims = 0 ∧
    evalLeftJoinSum facts dims = 500 := by
  decide

/-- Non-vacuity witness for transitive 2-hop fan-out (`1-to-1` hop 1 × `1-to-3` hop 2 = `3×` inflation). -/
theorem inhabit_transitive_two_hop_fanout :
    let facts : List FactRow := [⟨1, some 10, 1, 100⟩]
    let dims1 : List DimRow  := [⟨some 10, some 100, 1, some 1⟩]
    let dims2 : List DimRow  := [⟨some 100, none, 3, some 7⟩]
    evalInnerJoinSum facts dims1 = 100 ∧
    evalTwoHopJoinSum facts dims1 dims2 = 300 := by
  decide

/-- Non-vacuity witness for contextual `EqSat-AI` guarded `RewriteTrace`. -/
theorem inhabit_eqsat_ai_trace :
    let f0 : AbstractFacts := { isUnique := true, notNull := true, grainMultLeOne := false }
    let tr : RewriteTrace := [
      RewriteRule.dropDistinctUnderUnique,
      RewriteRule.countColEqStar,
      RewriteRule.squashJoinMult
    ]
    traceGuarded tr f0 = true ∧
    (runTraceFacts tr f0).grainMultLeOne = true := by
  decide

/-- Non-vacuity witness for `ORDER BY ... LIMIT` unique tie-breaker determinism. -/
theorem inhabit_order_limit_unique :
    let rows := [(30, 1), (10, 2), (20, 3)]
    hasUniqueKeys rows = true ∧
    evalOrderLimit rows 2 = [(10, 2), (20, 3)] := by
  decide

end SQLCert
