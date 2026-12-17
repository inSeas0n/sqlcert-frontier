import InhabitationAndRefinement

/-!
# The Theorems of SQLCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `Option`, `List`).
- Each theorem `example` restates all 28 audited headline theorems across all five Pure-`Init`
  proof modules (`SC1`–`SC5`, `BUG1`–`BUG5`, Kleene 3VL, 2-hop fan-out, contextual `EqSat-AI`,
  `ORDER BY ... LIMIT`, and executable oracle refinement) with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Quot.sound}` (`11` zero-axiom, `16` `[propext]`-only,
  `1` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open SQLCert

namespace SQLCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example : Val3.kNot Val3.fls = Val3.tru ∧ Val3.kNot Val3.tru = Val3.fls ∧ Val3.kNot Val3.unk = Val3.unk :=
  ⟨rfl, rfl, rfl⟩

example :
    Val3.kAnd Val3.fls Val3.unk = Val3.fls ∧
    Val3.kAnd Val3.tru Val3.tru = Val3.tru ∧
    Val3.kAnd Val3.tru Val3.unk = Val3.unk ∧
    Val3.kOr Val3.tru Val3.unk = Val3.tru ∧
    Val3.kOr Val3.fls Val3.unk = Val3.unk :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : Val3.isTrue Val3.tru = true ∧ Val3.isTrue Val3.fls = false ∧ Val3.isTrue Val3.unk = false :=
  ⟨rfl, rfl, rfl⟩

example : Val3.ind3 Val3.tru = 1 ∧ Val3.ind3 Val3.fls = 0 ∧ Val3.ind3 Val3.unk = 0 :=
  ⟨rfl, rfl, rfl⟩

example {α : Type} [DecidableEq α] (a b : α) :
    Val3.eqOpt (some a) (some b) = (if a = b then Val3.tru else Val3.fls) ∧
    Val3.eqOpt (none : Option α) none = Val3.unk ∧
    Val3.eqOpt (none : Option α) (some b) = Val3.unk ∧
    Val3.eqOpt (some a) (none : Option α) = Val3.unk :=
  ⟨rfl, rfl, rfl, rfl⟩

example {α : Type} (a : α) :
    Val3.isNotNullOpt (none : Option α) = Val3.fls ∧
    Val3.isNotNullOpt (some a) = Val3.tru :=
  ⟨rfl, rfl⟩

example (n : Nat) : squash 0 = 0 ∧ squash (n + 1) = 1 :=
  ⟨rfl, rfl⟩

example {α : Type} (r : Bag α) (t : α) : bagDistinct r t = squash (r t) := rfl

example {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    listSum ([] : List α) f = 0 ∧ listSum (x :: xs) f = f x + listSum xs f :=
  ⟨rfl, rfl⟩

example {β K : Type} [DecidableEq K]
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) (k : Option K) :
    joinMult sRows sBag keyS k =
      listSum sRows (fun tS => sBag tS * Val3.ind3 (Val3.eqOpt k (keyS tS))) := rfl

example (n : Nat) : leftMult 0 = 1 ∧ leftMult (n + 1) = n + 1 :=
  ⟨rfl, rfl⟩

example {α : Type} (rRows : List α) (rBag : α → Nat) (m : α → Nat) :
    sumMeasure rRows rBag m = listSum rRows (fun tR => rBag tR * m tR) := rfl

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    joinedSumMeasure rRows rBag keyR m sRows sBag keyS =
      listSum rRows (fun tR => rBag tR * joinMult sRows sBag keyS (keyR tR) * m tR) := rfl

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    semijoinSumMeasure rRows rBag keyR m sRows sBag keyS =
      listSum rRows (fun tR => rBag tR * squash (joinMult sRows sBag keyS (keyR tR)) * m tR) := rfl

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    leftJoinSumMeasure rRows rBag keyR m sRows sBag keyS =
      listSum rRows (fun tR => rBag tR * leftMult (joinMult sRows sBag keyS (keyR tR)) * m tR) := rfl

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    leftPreaggSumMeasure rRows rBag keyR m sRows sBag keyS =
      listSum rRows (fun tR => rBag tR * leftMult (squash (joinMult sRows sBag keyS (keyR tR))) * m tR) := rfl

example {β γ K1 K2 : Type} [DecidableEq K1] [DecidableEq K2]
    (sRows : List β) (sBag : β → Nat) (keyS1 : β → Option K1) (keyS2 : β → Option K2)
    (tRows : List γ) (tBag : γ → Nat) (keyT : γ → Option K2) (k1 : Option K1) :
    twoHopJoinMult sRows sBag keyS1 keyS2 tRows tBag keyT k1 =
      listSum sRows (fun tS =>
        sBag tS * Val3.ind3 (Val3.eqOpt k1 (keyS1 tS)) * joinMult tRows tBag keyT (keyS2 tS)) := rfl

example {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3) :
    innerJoinWhereMult sRows sBag onPred wherePred =
      listSum sRows (fun s => sBag s * Val3.ind3 (onPred s) * Val3.ind3 (wherePred (some s))) := rfl

example {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3) :
    leftJoinOnPushMult sRows sBag onPred wherePred =
      leftMult (listSum sRows (fun s => sBag s * Val3.ind3 (Val3.kAnd (onPred s) (wherePred (some s))))) := rfl

example {α : Type} [DecidableEq α] (x y : Option α) (ys : List (Option α)) :
    sqlNotIn x [] = Val3.tru ∧
    sqlNotIn x (y :: ys) = Val3.kAnd (Val3.kNot (Val3.eqOpt x y)) (sqlNotIn x ys) :=
  ⟨rfl, rfl⟩

example {α : Type} [DecidableEq α] (x y : Option α) (ys : List (Option α)) :
    sqlNotExists x [] = Val3.tru ∧
    sqlNotExists x (y :: ys) = (if Val3.isTrue (Val3.eqOpt x y) then Val3.fls else sqlNotExists x ys) :=
  ⟨rfl, rfl⟩

example {α : Type} (rows : List (Option α)) :
    countStar rows = rows.length ∧
    countCol rows = listSum rows (fun o => Val3.ind3 (Val3.isNotNullOpt o)) :=
  ⟨rfl, rfl⟩

example (st : QueryState) (f : AbstractFacts) :
    Satisfies st f =
      ((f.isUnique = true → ∀ t, st.bag t ≤ 1) ∧
       (f.notNull = true → ∀ o ∈ st.colVals, o ≠ none) ∧
       (f.grainMultLeOne = true → ∀ k, st.joinMu k ≤ 1)) := rfl

example (f : AbstractFacts) :
    ruleGuard RewriteRule.dropDistinctUnderUnique f = f.isUnique ∧
    ruleGuard RewriteRule.squashDistinct f = true ∧
    ruleGuard RewriteRule.squashJoinMult f = true ∧
    ruleGuard RewriteRule.countColEqStar f = f.notNull :=
  ⟨rfl, rfl, rfl, rfl⟩

example (r : RewriteRule) (rs : RewriteTrace) (st : QueryState) (f : AbstractFacts) :
    runTraceState [] st = st ∧
    runTraceState (r :: rs) st = runTraceState rs (applyState r st) ∧
    runTraceFacts [] f = f ∧
    runTraceFacts (r :: rs) f = runTraceFacts rs (applyFacts r f) :=
  ⟨rfl, rfl, rfl, rfl⟩

example {α : Type} [DecidableEq α] (x y : α) (ys : List α) :
    listCount x [] = 0 ∧
    listCount x (y :: ys) = (if x = y then 1 else 0) + listCount x ys :=
  ⟨rfl, rfl⟩

example {α : Type} [DecidableEq α] (xs ys : List α) :
    SameBag xs ys = (∀ x : α, listCount x xs = listCount x ys) := rfl

example {α : Type} (key : α → Nat) (xs : List α) :
    KeysUnique key xs = (∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a = b) := rfl

example (facts : List FactRow) (dims : List DimRow) :
    evalBaseSum facts = sumMeasure facts FactRow.mult FactRow.measure ∧
    evalInnerJoinSum facts dims =
      joinedSumMeasure facts FactRow.mult FactRow.joinKey FactRow.measure dims DimRow.mult DimRow.joinKey ∧
    evalLeftPreaggSum facts dims =
      leftPreaggSumMeasure facts FactRow.mult FactRow.joinKey FactRow.measure dims DimRow.mult DimRow.joinKey :=
  ⟨rfl, rfl, rfl⟩

/-! ## Theorem Family 1: Bag-Semiring U-Expressions, Kleene 3VL & `SC4` / `BUG4` (`UExprCore`) -/

example (a b : Val3) : Val3.kNot (Val3.kAnd a b) = Val3.kOr (Val3.kNot a) (Val3.kNot b) :=
  Val3.kNot_kAnd a b

example (a b : Val3) : Val3.ind3 (Val3.kAnd a b) = Val3.ind3 a * Val3.ind3 b :=
  Val3.ind3_kAnd a b

example (a b : Nat) : squash (a * b) = squash a * squash b :=
  squash_mul a b

example {α : Type} (r : Bag α) (hKey : ∀ t, r t ≤ 1) (t : α) :
    bagDistinct r t = r t :=
  distinct_elim_under_key_SC4 r hKey t

example : ∃ n : Nat, n ≥ 2 ∧ squash n ≠ n :=
  distinct_drop_fails_without_key_BUG4

/-! ## Theorem Family 2: Grain Preservation (`SC1`), Fan-Out Lower Bound (`BUG1`), Squash Repair (`SC2`) & 2-Hop Blowup -/

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    listSum rRows (fun tR =>
      listSum sRows (fun tS =>
        (rBag tR * sBag tS * Val3.ind3 (Val3.eqOpt (keyR tR) (keyS tS))) * m tR))
    = joinedSumMeasure rRows rBag keyR m sRows sBag keyS :=
  joinedSumMeasure_eq_double_sum rRows rBag keyR m sRows sBag keyS

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hExact : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) = 1) :
    joinedSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m :=
  grain_preservation_inner_SC1 rRows rBag keyR m sRows sBag keyS hExact

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hLeOne : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) ≤ 1) :
    leftJoinSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m :=
  grain_preservation_left_SC1 rRows rBag keyR m sRows sBag keyS hLeOne

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hCov : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) ≥ 1)
    {t0 : α} (ht0 : t0 ∈ rRows) (hr0 : rBag t0 ≥ 1) (hm0 : m t0 > 0)
    (hFan : joinMult sRows sBag keyS (keyR t0) ≥ 2) :
    joinedSumMeasure rRows rBag keyR m sRows sBag keyS ≥
      sumMeasure rRows rBag m + rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) * m t0 ∧
    joinedSumMeasure rRows rBag keyR m sRows sBag keyS > sumMeasure rRows rBag m :=
  fanout_inflation_lower_bound_BUG1 rRows rBag keyR m sRows sBag keyS hCov ht0 hr0 hm0 hFan

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hCov : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) ≥ 1) :
    semijoinSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m :=
  semijoin_squash_repair_exact_SC2 rRows rBag keyR m sRows sBag keyS hCov

example {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    leftPreaggSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m :=
  leftPreagg_repair_unconditional_SC2 rRows rBag keyR m sRows sBag keyS

example {β γ K1 K2 : Type} [DecidableEq K1] [DecidableEq K2]
    (sRows : List β) (sBag : β → Nat) (keyS1 : β → Option K1) (keyS2 : β → Option K2)
    (tRows : List γ) (tBag : γ → Nat) (keyT : γ → Option K2)
    (k1 : Option K1)
    (hS : joinMult sRows sBag keyS1 k1 ≥ 1)
    (hT : ∀ tS ∈ sRows, sBag tS * Val3.ind3 (Val3.eqOpt k1 (keyS1 tS)) > 0 →
            joinMult tRows tBag keyT (keyS2 tS) ≥ 2) :
    twoHopJoinMult sRows sBag keyS1 keyS2 tRows tBag keyT k1 ≥ 2 :=
  transitive_two_hop_fanout_ge_two sRows sBag keyS1 keyS2 tRows tBag keyT k1 hS hT

/-! ## Theorem Family 3: `LEFT JOIN` Pushdown (`SC3` / `BUG2`), `NOT IN` (`BUG3`), `COUNT` & `NULL = NULL` -/

example {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3)
    (hStrict : wherePred none ≠ Val3.tru) :
    leftJoinWhereMult sRows sBag onPred wherePred =
      innerJoinWhereMult sRows sBag onPred wherePred :=
  leftJoin_strict_where_equals_inner sRows sBag onPred wherePred hStrict

example {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3)
    (hNullTrue : wherePred none = Val3.tru)
    (hMatchedTrue : ∀ s ∈ sRows, sBag s > 0 → onPred s = Val3.tru →
      wherePred (some s) = Val3.tru) :
    leftJoinWhereMult sRows sBag onPred wherePred =
      leftJoinOnPushMult sRows sBag onPred wherePred :=
  leftJoin_where_pushdown_SC3 sRows sBag onPred wherePred hNullTrue hMatchedTrue

example :
    leftJoinWhereMult ([] : List Nat) (fun _ => 1) (fun _ => Val3.fls)
      (fun o => Val3.eqOpt o (some 5)) = 0 ∧
    leftJoinOnPushMult ([] : List Nat) (fun _ => 1) (fun _ => Val3.fls)
      (fun o => Val3.eqOpt o (some 5)) = 1 :=
  leftJoin_strict_where_drops_unmatched_BUG2

example {α : Type} [DecidableEq α]
    (x : Option α) (ys : List (Option α))
    (hNull : none ∈ ys)
    (hNoMatch : ∀ y ∈ ys, Val3.eqOpt x y ≠ Val3.tru) :
    sqlNotIn x ys = Val3.unk ∧
    Val3.ind3 (sqlNotIn x ys) = 0 ∧
    Val3.ind3 (sqlNotExists x ys) = 1 :=
  notIn_null_poison_BUG3 x ys hNull hNoMatch

example {α : Type} [DecidableEq α]
    (xv : α) (ys : List (Option α))
    (hNoMatch : ∀ y ∈ ys, Val3.eqOpt (some xv) y ≠ Val3.tru) :
    Val3.ind3 (sqlNotIn (some xv) ys) = Val3.ind3 (sqlNotExists (some xv) ys) ↔
      (∀ y ∈ ys, y ≠ none) :=
  notIn_ind3_eq_notExists_iff_notNull xv ys hNoMatch

example {α : Type} (rows : List (Option α)) :
    countStar rows = countCol rows ↔ (∀ o ∈ rows, o ≠ none) :=
  countStar_eq_countCol_iff_notNull rows

example {β K : Type} [DecidableEq K]
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    joinMult sRows sBag keyS none = 0 :=
  joinMult_null_key_zero sRows sBag keyS

/-! ## Theorem Family 4: Contextual `EqSat-AI`, Exact `(SUM, COUNT)` (`SC5` / `BUG5`) & `ORDER BY ... LIMIT` -/

example (tr : RewriteTrace) (st : QueryState) (f : AbstractFacts)
    (hSat : Satisfies st f) :
    Satisfies (runTraceState tr st) (runTraceFacts tr f) :=
  rewriteTrace_preserves_facts tr st f hSat

example (st : QueryState) (f : AbstractFacts)
    (hSat : Satisfies st f) (hGuard : ruleGuard RewriteRule.dropDistinctUnderUnique f = true) :
    ∀ t, (applyState RewriteRule.dropDistinctUnderUnique st).bag t = st.bag t :=
  rewriteStep_equiv_dropDistinct st f hSat hGuard

example (s1 n1 s2 n2 : Int) :
    2 * n1 * n2 * (s1 + s2) - (s1 * n2 + s2 * n1) * (n1 + n2) =
      (n1 - n2) * (s1 * n2 - s2 * n1) :=
  avg_drift_factorization s1 n1 s2 n2

example (s1 n1 s2 n2 : Int) :
    2 * n1 * n2 * (s1 + s2) = (s1 * n2 + s2 * n1) * (n1 + n2) ↔
      (n1 = n2 ∨ s1 * n2 = s2 * n1) :=
  avg_of_avgs_exact_iff_SC5 s1 n1 s2 n2

example : (2 : Int) * 2 * 3 * (0 + 7) ≠ (0 * 3 + 7 * 2) * (2 + 3) :=
  avg_of_avgs_drift_BUG5

example {α : Type} [DecidableEq α] (key : α → Nat)
    (xs ys : List α) (m : Nat)
    (hSx : IsSortedBy key xs) (hSy : IsSortedBy key ys)
    (hBag : SameBag xs ys) (hUniq : KeysUnique key xs) :
    xs.take m = ys.take m :=
  order_limit_unique_tiebreaker_eq key xs ys m hSx hSy hBag hUniq

example :
    ∃ (xs ys : List (Nat × Nat)),
      IsSortedBy Prod.fst xs ∧ IsSortedBy Prod.fst ys ∧
      SameBag xs ys ∧ xs.take 1 ≠ ys.take 1 :=
  order_limit_nonunique_ambiguous

/-! ## Theorem Family 5: Executable Finite-Relation Oracle Refinement (`InhabitationAndRefinement`) -/

example (facts : List FactRow) (dims : List DimRow) :
    listSum facts (fun r =>
      listSum dims (fun d =>
        (r.mult * d.mult * Val3.ind3 (Val3.eqOpt r.joinKey d.joinKey)) * r.measure))
    = evalInnerJoinSum facts dims :=
  evalInnerJoinSum_refines_double_sum facts dims

example (facts : List FactRow) (dims : List DimRow) :
    evalLeftPreaggSum facts dims = evalBaseSum facts :=
  evalLeftPreaggSum_refines_base facts dims

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`) -/

/-- info: 'SQLCert.Val3.kNot_kAnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.Val3.kNot_kAnd

/-- info: 'SQLCert.Val3.ind3_kAnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.Val3.ind3_kAnd

/-- info: 'SQLCert.squash_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.squash_mul

/-- info: 'SQLCert.distinct_elim_under_key_SC4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.distinct_elim_under_key_SC4

/-- info: 'SQLCert.distinct_drop_fails_without_key_BUG4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.distinct_drop_fails_without_key_BUG4

/-- info: 'SQLCert.joinedSumMeasure_eq_double_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.joinedSumMeasure_eq_double_sum

/-- info: 'SQLCert.grain_preservation_inner_SC1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.grain_preservation_inner_SC1

/-- info: 'SQLCert.grain_preservation_left_SC1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.grain_preservation_left_SC1

/-- info: 'SQLCert.fanout_inflation_lower_bound_BUG1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.fanout_inflation_lower_bound_BUG1

/-- info: 'SQLCert.semijoin_squash_repair_exact_SC2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.semijoin_squash_repair_exact_SC2

/-- info: 'SQLCert.leftPreagg_repair_unconditional_SC2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.leftPreagg_repair_unconditional_SC2

/-- info: 'SQLCert.transitive_two_hop_fanout_ge_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.transitive_two_hop_fanout_ge_two

/-- info: 'SQLCert.leftJoin_strict_where_equals_inner' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.leftJoin_strict_where_equals_inner

/-- info: 'SQLCert.leftJoin_where_pushdown_SC3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.leftJoin_where_pushdown_SC3

/-- info: 'SQLCert.leftJoin_strict_where_drops_unmatched_BUG2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.leftJoin_strict_where_drops_unmatched_BUG2

/-- info: 'SQLCert.notIn_null_poison_BUG3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.notIn_null_poison_BUG3

/-- info: 'SQLCert.notIn_ind3_eq_notExists_iff_notNull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.notIn_ind3_eq_notExists_iff_notNull

/-- info: 'SQLCert.countStar_eq_countCol_iff_notNull' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.countStar_eq_countCol_iff_notNull

/-- info: 'SQLCert.joinMult_null_key_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.joinMult_null_key_zero

/-- info: 'SQLCert.rewriteTrace_preserves_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.rewriteTrace_preserves_facts

/-- info: 'SQLCert.rewriteStep_equiv_dropDistinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.rewriteStep_equiv_dropDistinct

/-- info: 'SQLCert.avg_drift_factorization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.avg_drift_factorization

/-- info: 'SQLCert.avg_of_avgs_exact_iff_SC5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.avg_of_avgs_exact_iff_SC5

/-- info: 'SQLCert.avg_of_avgs_drift_BUG5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.avg_of_avgs_drift_BUG5

/-- info: 'SQLCert.order_limit_unique_tiebreaker_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.order_limit_unique_tiebreaker_eq

/-- info: 'SQLCert.order_limit_nonunique_ambiguous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.order_limit_nonunique_ambiguous

/-- info: 'SQLCert.evalInnerJoinSum_refines_double_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.evalInnerJoinSum_refines_double_sum

/-- info: 'SQLCert.evalLeftPreaggSum_refines_base' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SQLCert.evalLeftPreaggSum_refines_base

end SQLCert.Challenge
