/-
  SQLCert — Module 4: EqSatAIAndAggOrder
  Pure-Init Lean 4.37.0 Contextual EqSat-AI Abstract Domain & Witnessed RewriteTrace Soundness
  (arXiv:2612.00698), Exact (SUM, COUNT) Aggregate Decomposition (SC5 / BUG5), and
  ORDER BY ... LIMIT Deterministic Unique Tie-Breaker Equivalence (SQLution order semantics).

  Constructive zero-Classical.choice core:
  0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice.
-/

import UExprCore
import GrainFanoutAlgebra
import NullAndJoinRewrites

namespace SQLCert

/-- Contextual `EqSat-AI` abstract-domain facts attached to a versioned e-class. -/
structure AbstractFacts where
  isUnique : Bool
  notNull : Bool
  grainMultLeOne : Bool
  deriving DecidableEq, Repr, BEq

/-- Conservative join across two e-nodes merged into one e-class (sound must-fact intersection). -/
def AbstractFacts.join (a b : AbstractFacts) : AbstractFacts :=
  { isUnique := a.isUnique && b.isUnique
  , notNull := a.notNull && b.notNull
  , grainMultLeOne := a.grainMultLeOne && b.grainMultLeOne }

/-- Fact combination for two analyses proved about the same semantic query state (meet in must-lattice). -/
def AbstractFacts.combineSame (a b : AbstractFacts) : AbstractFacts :=
  { isUnique := a.isUnique || b.isUnique
  , notNull := a.notNull || b.notNull
  , grainMultLeOne := a.grainMultLeOne || b.grainMultLeOne }

/-- Concrete semantic snapshot of a relational query node for `EqSat-AI` concretization. -/
structure QueryState where
  bag : Nat → Nat
  colVals : List (Option Nat)
  joinMu : Nat → Nat

/-- Concretization relation `st ⊨ f` linking `AbstractFacts` to exact semantic invariants. -/
def Satisfies (st : QueryState) (f : AbstractFacts) : Prop :=
  (f.isUnique = true → ∀ t, st.bag t ≤ 1) ∧
  (f.notNull = true → ∀ o ∈ st.colVals, o ≠ none) ∧
  (f.grainMultLeOne = true → ∀ k, st.joinMu k ≤ 1)

theorem satisfies_combineSame {st : QueryState} {a b : AbstractFacts}
    (ha : Satisfies st a) (hb : Satisfies st b) :
    Satisfies st (AbstractFacts.combineSame a b) := by
  rcases ha with ⟨hau, han, hag⟩
  rcases hb with ⟨hbu, hbn, hbg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases hu : a.isUnique with
    | true => exact hau hu
    | false =>
      simp only [AbstractFacts.combineSame, hu, Bool.false_or] at h
      exact hbu h
  · intro h
    cases hn : a.notNull with
    | true => exact han hn
    | false =>
      simp only [AbstractFacts.combineSame, hn, Bool.false_or] at h
      exact hbn h
  · intro h
    cases hg : a.grainMultLeOne with
    | true => exact hag hg
    | false =>
      simp only [AbstractFacts.combineSame, hg, Bool.false_or] at h
      exact hbg h

theorem satisfies_join_left {st : QueryState} {a b : AbstractFacts}
    (ha : Satisfies st a) : Satisfies st (AbstractFacts.join a b) := by
  rcases ha with ⟨hau, han, hag⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases hu : a.isUnique with
    | true => exact hau hu
    | false => simp [AbstractFacts.join, hu] at h
  · intro h
    cases hn : a.notNull with
    | true => exact han hn
    | false => simp [AbstractFacts.join, hn] at h
  · intro h
    cases hg : a.grainMultLeOne with
    | true => exact hag hg
    | false => simp [AbstractFacts.join, hg] at h

/-- Certified `EqSat-AI` SQL rewrite rules guarded by abstract-domain preconditions. -/
inductive RewriteRule where
  | dropDistinctUnderUnique : RewriteRule
  | squashDistinct : RewriteRule
  | squashJoinMult : RewriteRule
  | countColEqStar : RewriteRule
  deriving DecidableEq, Repr, BEq

/-- Abstract precondition guard for each rewrite rule (`false` fails closed). -/
def ruleGuard (r : RewriteRule) (f : AbstractFacts) : Bool :=
  match r with
  | RewriteRule.dropDistinctUnderUnique => f.isUnique
  | RewriteRule.squashDistinct          => true
  | RewriteRule.squashJoinMult          => true
  | RewriteRule.countColEqStar          => f.notNull

/-- Abstract transformer updating `AbstractFacts` after a certified rewrite step. -/
def applyFacts (r : RewriteRule) (f : AbstractFacts) : AbstractFacts :=
  match r with
  | RewriteRule.dropDistinctUnderUnique => f
  | RewriteRule.squashDistinct          => { f with isUnique := true }
  | RewriteRule.squashJoinMult          => { f with grainMultLeOne := true }
  | RewriteRule.countColEqStar          => f

/-- Concrete state transition induced by a rewrite rule. -/
def applyState (r : RewriteRule) (st : QueryState) : QueryState :=
  match r with
  | RewriteRule.dropDistinctUnderUnique => { st with bag := bagDistinct st.bag }
  | RewriteRule.squashDistinct          => { st with bag := bagDistinct st.bag }
  | RewriteRule.squashJoinMult          => { st with joinMu := fun k => squash (st.joinMu k) }
  | RewriteRule.countColEqStar          => st

/-- Exact semantic preservation invariant for a single guarded `EqSat-AI` rewrite step. -/
theorem rewriteStep_preserves_facts (r : RewriteRule) (st : QueryState) (f : AbstractFacts)
    (hSat : Satisfies st f) :
    Satisfies (applyState r st) (applyFacts r f) := by
  rcases hSat with ⟨hu, hn, hg⟩
  cases r with
  | dropDistinctUnderUnique =>
    refine ⟨?_, hn, hg⟩
    intro _ t
    exact squash_le_one (st.bag t)
  | squashDistinct =>
    refine ⟨?_, hn, hg⟩
    intro _ t
    exact squash_le_one (st.bag t)
  | squashJoinMult =>
    refine ⟨hu, hn, ?_⟩
    intro _ k
    exact squash_le_one (st.joinMu k)
  | countColEqStar =>
    exact ⟨hu, hn, hg⟩

/-- Exact bag/count equivalence guaranteed when `ruleGuard r f = true` on equivalence-preserving rules. -/
theorem rewriteStep_equiv_dropDistinct (st : QueryState) (f : AbstractFacts)
    (hSat : Satisfies st f) (hGuard : ruleGuard RewriteRule.dropDistinctUnderUnique f = true) :
    ∀ t, (applyState RewriteRule.dropDistinctUnderUnique st).bag t = st.bag t := by
  intro t
  exact distinct_elim_under_key_SC4 st.bag (hSat.1 hGuard) t

theorem rewriteStep_equiv_countCol (st : QueryState) (f : AbstractFacts)
    (hSat : Satisfies st f) (hGuard : ruleGuard RewriteRule.countColEqStar f = true) :
    countStar st.colVals = countCol st.colVals :=
  (countStar_eq_countCol_iff_notNull st.colVals).mpr (hSat.2.1 hGuard)

/-- A witnessed `EqSat-AI` rewrite trace (list of rules). -/
abbrev RewriteTrace := List RewriteRule

/-- Check that every rule in a trace satisfies its abstract guard along the transformed facts. -/
def traceGuarded : RewriteTrace → AbstractFacts → Bool
  | [],      _ => true
  | r :: rs, f => ruleGuard r f && traceGuarded rs (applyFacts r f)

/-- Execute a rewrite trace on concrete state and abstract facts. -/
def runTraceState : RewriteTrace → QueryState → QueryState
  | [],      st => st
  | r :: rs, st => runTraceState rs (applyState r st)

def runTraceFacts : RewriteTrace → AbstractFacts → AbstractFacts
  | [],      f => f
  | r :: rs, f => runTraceFacts rs (applyFacts r f)

/-- Contextual `EqSat-AI` Trace Soundness Theorem:
    Any guarded `RewriteTrace` preserves `Satisfies` inductively from start to final e-class. -/
theorem rewriteTrace_preserves_facts (tr : RewriteTrace) (st : QueryState) (f : AbstractFacts)
    (hSat : Satisfies st f) :
    Satisfies (runTraceState tr st) (runTraceFacts tr f) := by
  induction tr generalizing st f with
  | nil => exact hSat
  | cons r rs ih =>
    exact ih (applyState r st) (applyFacts r f) (rewriteStep_preserves_facts r st f hSat)

/-- Exact integer list summation for `(SUM, COUNT)` aggregate decomposition. -/
def listSumInt : List Int → Int
  | []      => 0
  | x :: xs => x + listSumInt xs

theorem listSumInt_append (xs ys : List Int) :
    listSumInt (xs ++ ys) = listSumInt xs + listSumInt ys := by
  induction xs with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp [listSumInt, ih, Int.add_assoc]

theorem listCount_append (xs ys : List Int) :
    (xs ++ ys).length = xs.length + ys.length :=
  List.length_append

/-- Constructive abelian-group cancellation helper for `avg_drift_factorization` (zero `omega`). -/
private theorem int_four_term_cancel (a b c d : Int) :
    ((a + a) + (b + b)) - ((a + c) + (d + b)) = (a - d) - (c - b) := by
  have hL : (a + a) + (b + b) = (a + b) + (a + b) := by
    rw [Int.add_assoc, Int.add_left_comm a b, ← Int.add_assoc]
  have hR : (a + c) + (d + b) = (a + b) + (c + d) := by
    rw [Int.add_comm d b, Int.add_assoc, Int.add_left_comm c b, ← Int.add_assoc]
  rw [hL, hR, Int.add_sub_add_left]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_add, Int.neg_neg]
  rw [Int.add_assoc, Int.add_comm (-c) (-d), Int.add_left_comm b (-d),
      Int.add_comm b (-c), ← Int.add_assoc]

/-- Exact algebraic factorization of unweighted `AVG(AVG_p)` drift vs true `(s1+s2)/(n1+n2)`:
    `2·n1·n2·(s1 + s2) - (s1·n2 + s2·n1)·(n1 + n2) = (n1 - n2)·(s1·n2 - s2·n1)`. -/
theorem avg_drift_factorization (s1 n1 s2 n2 : Int) :
    2 * n1 * n2 * (s1 + s2) - (s1 * n2 + s2 * n1) * (n1 + n2) =
      (n1 - n2) * (s1 * n2 - s2 * n1) := by
  have h1 : 2 * n1 * n2 * (s1 + s2) =
      (n1 * n2 * s1 + n1 * n2 * s1) + (n1 * n2 * s2 + n1 * n2 * s2) := by
    have h2 : (2 : Int) * n1 = n1 + n1 := by
      have h11 : (2 : Int) = 1 + 1 := rfl
      rw [h11, Int.add_mul, Int.one_mul]
    rw [h2, Int.add_mul, Int.add_mul, Int.mul_add]
    simp only [Int.add_assoc]
    rw [Int.add_left_comm (n1 * n2 * s2) (n1 * n2 * s1)]
  have h2 : (s1 * n2 + s2 * n1) * (n1 + n2) =
      (n1 * n2 * s1 + n2 * n2 * s1) + (n1 * n1 * s2 + n1 * n2 * s2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : s1 * n2 * n1 = n1 * n2 * s1 := by
      rw [Int.mul_assoc, Int.mul_comm n2 n1, Int.mul_comm s1 (n1 * n2)]
    have t2 : s1 * n2 * n2 = n2 * n2 * s1 := by
      rw [Int.mul_assoc, Int.mul_comm s1 (n2 * n2)]
    have t3 : s2 * n1 * n1 = n1 * n1 * s2 := by
      rw [Int.mul_assoc, Int.mul_comm s2 (n1 * n1)]
    have t4 : s2 * n1 * n2 = n1 * n2 * s2 := by
      rw [Int.mul_assoc, Int.mul_comm s2 (n1 * n2)]
    rw [t1, t2, t3, t4]
  have h3 : (n1 - n2) * (s1 * n2 - s2 * n1) =
      (n1 * n2 * s1 - n1 * n1 * s2) - (n2 * n2 * s1 - n1 * n2 * s2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have u1 : n1 * (s1 * n2) = n1 * n2 * s1 := by
      rw [← Int.mul_assoc, Int.mul_comm n1 s1, Int.mul_assoc, Int.mul_comm s1 (n1 * n2)]
    have u2 : n1 * (s2 * n1) = n1 * n1 * s2 := by
      rw [← Int.mul_assoc, Int.mul_comm n1 s2, Int.mul_assoc, Int.mul_comm s2 (n1 * n1)]
    have u3 : n2 * (s1 * n2) = n2 * n2 * s1 := by
      rw [← Int.mul_assoc, Int.mul_comm n2 s1, Int.mul_assoc, Int.mul_comm s1 (n2 * n2)]
    have u4 : n2 * (s2 * n1) = n1 * n2 * s2 := by
      rw [← Int.mul_assoc, Int.mul_comm n2 s2, Int.mul_assoc, Int.mul_comm n2 n1,
          Int.mul_comm s2 (n1 * n2)]
    rw [u1, u2, u3, u4]
  rw [h1, h2, h3]
  exact int_four_term_cancel (n1 * n2 * s1) (n1 * n2 * s2) (n2 * n2 * s1) (n1 * n1 * s2)

/-- `SC5` (Exact `AVG` Decomposition Equivalence):
    Unweighted `AVG(AVG_1, AVG_2)` equals exact `(s1+s2)/(n1+n2)` iff equal counts (`n1 = n2`)
    or equal means (`s1·n2 = s2·n1`). General exact form MUST carry `(SUM, COUNT)` pairs. -/
theorem avg_of_avgs_exact_iff_SC5 (s1 n1 s2 n2 : Int) :
    2 * n1 * n2 * (s1 + s2) = (s1 * n2 + s2 * n1) * (n1 + n2) ↔
      (n1 = n2 ∨ s1 * n2 = s2 * n1) := by
  have hDiff := avg_drift_factorization s1 n1 s2 n2
  constructor
  · intro hEq
    have hProd : (n1 - n2) * (s1 * n2 - s2 * n1) = 0 := by
      rw [← hDiff, hEq, Int.sub_self]
    rcases Int.mul_eq_zero.mp hProd with hL | hR
    · exact Or.inl (Int.sub_eq_zero.mp hL)
    · exact Or.inr (Int.sub_eq_zero.mp hR)
  · intro hDisj
    have hZero : (n1 - n2) * (s1 * n2 - s2 * n1) = 0 := by
      rcases hDisj with hN | hM
      · rw [hN, Int.sub_self, Int.zero_mul]
      · rw [hM, Int.sub_self, Int.mul_zero]
    rw [← hDiff] at hZero
    exact Int.sub_eq_zero.mp hZero

/-- `BUG5` Closed: concrete integer witness `(s1=0, n1=2, s2=7, n2=3)` where `AVG(AVG) ≠ AVG`. -/
theorem avg_of_avgs_drift_BUG5 :
    (2 : Int) * 2 * 3 * (0 + 7) ≠ (0 * 3 + 7 * 2) * (2 + 3) := by
  decide

/-! ### `ORDER BY ... LIMIT` Deterministic Tie-Breaker Equivalence (`SQLution` Order Semantics) -/

/-- Non-decreasing sorted predicate under key projection `key : α → Nat`. -/
inductive IsSortedBy {α : Type} (key : α → Nat) : List α → Prop where
  | nil : IsSortedBy key []
  | single (x : α) : IsSortedBy key [x]
  | cons {x y : α} {rest : List α} :
      key x ≤ key y → IsSortedBy key (y :: rest) → IsSortedBy key (x :: y :: rest)

/-- Constructive multiplicity counter for exact bag equality on `List α`. -/
def listCount {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | []      => 0
  | y :: ys => (if x = y then 1 else 0) + listCount x ys

/-- Bag equality of two lists: every element appears with identical multiplicity. -/
def SameBag {α : Type} [DecidableEq α] (xs ys : List α) : Prop :=
  ∀ x : α, listCount x xs = listCount x ys

/-- Unique tie-breaker key invariant on a finite list. -/
def KeysUnique {α : Type} (key : α → Nat) (xs : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a = b

private theorem isSortedBy_tail {α : Type} {key : α → Nat} {x : α} {xs : List α}
    (h : IsSortedBy key (x :: xs)) : IsSortedBy key xs := by
  cases h with
  | single => exact IsSortedBy.nil
  | cons _ htail => exact htail

private theorem isSortedBy_head_le {α : Type} {key : α → Nat} {x : α} {xs : List α}
    (h : IsSortedBy key (x :: xs)) : ∀ z ∈ xs, key x ≤ key z := by
  induction xs generalizing x with
  | nil => intro z hz; cases hz
  | cons y ys ih =>
    cases h with
    | cons hxy htail =>
      intro z hz
      cases hz with
      | head => exact hxy
      | tail _ hmem => exact Nat.le_trans hxy (ih htail z hmem)

private theorem listCount_pos_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : listCount x xs > 0 := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listCount]
    cases hx with
    | head =>
      simp only [↓reduceIte]
      rw [Nat.add_comm]
      exact Nat.succ_pos _
    | tail _ hmem =>
      exact Nat.lt_of_lt_of_le (ih hmem) (Nat.le_add_left _ _)

private theorem mem_of_listCount_pos {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hpos : listCount x xs > 0) : x ∈ xs := by
  induction xs with
  | nil => cases hpos
  | cons y ys ih =>
    simp only [listCount] at hpos
    cases decEq x y with
    | isTrue hxy => subst hxy; exact List.Mem.head ys
    | isFalse hne =>
      simp only [hne, ↓reduceIte, Nat.zero_add] at hpos
      exact List.Mem.tail y (ih hpos)

/-- Two bag-equal lists sorted by a unique tie-breaker key are identically ordered (`xs = ys`). -/
theorem sorted_unique_eq {α : Type} [DecidableEq α] (key : α → Nat)
    (xs ys : List α)
    (hSx : IsSortedBy key xs) (hSy : IsSortedBy key ys)
    (hBag : SameBag xs ys) (hUniq : KeysUnique key xs) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      have heq := hBag y
      simp only [listCount, ↓reduceIte] at heq
      rw [Nat.add_comm] at heq
      exact absurd heq.symm (Nat.succ_ne_zero _)
  | cons x xs' ih =>
    cases ys with
    | nil =>
      have heq := hBag x
      simp only [listCount, ↓reduceIte] at heq
      rw [Nat.add_comm] at heq
      exact absurd heq (Nat.succ_ne_zero _)
    | cons y ys' =>
      have hxInY : x ∈ y :: ys' := by
        apply mem_of_listCount_pos
        rw [← hBag x]
        exact listCount_pos_of_mem (List.Mem.head xs')
      have hyInX : y ∈ x :: xs' := by
        apply mem_of_listCount_pos
        rw [hBag y]
        exact listCount_pos_of_mem (List.Mem.head ys')
      have hky_le_kx : key y ≤ key x := by
        cases hxInY with
        | head => exact Nat.le_refl _
        | tail _ hmem => exact isSortedBy_head_le hSy x hmem
      have hkx_le_ky : key x ≤ key y := by
        cases hyInX with
        | head => exact Nat.le_refl _
        | tail _ hmem => exact isSortedBy_head_le hSx y hmem
      have hkEq : key x = key y := Nat.le_antisymm hkx_le_ky hky_le_kx
      have hxy : x = y := hUniq x (List.Mem.head xs') y hyInX hkEq
      subst hxy
      have hBagTail : SameBag xs' ys' := by
        intro z
        have hz := hBag z
        simp only [listCount] at hz
        exact Nat.add_left_cancel hz
      have hUniqTail : KeysUnique key xs' :=
        fun a ha b hb hkab => hUniq a (List.Mem.tail x ha) b (List.Mem.tail x hb) hkab
      have hTailEq := ih ys' (isSortedBy_tail hSx) (isSortedBy_tail hSy) hBagTail hUniqTail
      rw [hTailEq]

/-- `ORDER BY k LIMIT m` Equivalence Theorem:
    When `k` is a unique tie-breaker key, any two bag-equal sorted streams produce
    bit-identical `LIMIT m` prefixes. -/
theorem order_limit_unique_tiebreaker_eq {α : Type} [DecidableEq α] (key : α → Nat)
    (xs ys : List α) (m : Nat)
    (hSx : IsSortedBy key xs) (hSy : IsSortedBy key ys)
    (hBag : SameBag xs ys) (hUniq : KeysUnique key xs) :
    xs.take m = ys.take m := by
  rw [sorted_unique_eq key xs ys hSx hSy hBag hUniq]

/-- Non-unique tie-breaker key allows distinct `LIMIT 1` results on bag-equal sorted streams. -/
theorem order_limit_nonunique_ambiguous :
    ∃ (xs ys : List (Nat × Nat)),
      IsSortedBy Prod.fst xs ∧ IsSortedBy Prod.fst ys ∧
      SameBag xs ys ∧ xs.take 1 ≠ ys.take 1 := by
  refine ⟨[(1, 10), (1, 20)], [(1, 20), (1, 10)], ?_, ?_, ?_, ?_⟩
  · exact IsSortedBy.cons (Nat.le_refl 1) (IsSortedBy.single (1, 20))
  · exact IsSortedBy.cons (Nat.le_refl 1) (IsSortedBy.single (1, 10))
  · intro x
    simp only [listCount]
    cases decEq x (1, 10) with
    | isTrue h1 => subst h1; decide
    | isFalse h1 =>
      cases decEq x (1, 20) with
      | isTrue h2 => subst h2; decide
      | isFalse h2 => simp [h1, h2]
  · decide

end SQLCert
