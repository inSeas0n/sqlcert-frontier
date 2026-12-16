/-
  SQLCert — Module 2: GrainFanoutAlgebra
  Pure-Init Lean 4.37.0 Grain-Aware Join Multiplicity & Fan-Out Algebra.

  Constructive zero-Classical.choice core:
  0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice.
-/

import UExprCore

namespace SQLCert

/-- Per-key join multiplicity `μ_S(k) = ∑_{t_S ∈ S} S(t_S) · [k = t_S.j]_3VL`. -/
def joinMult {β K : Type} [DecidableEq K]
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) (k : Option K) : Nat :=
  listSum sRows (fun tS => sBag tS * Val3.ind3 (Val3.eqOpt k (keyS tS)))

/-- `LEFT JOIN` effective multiplicity: unmatched rows (`μ = 0`) are NULL-padded to `1`. -/
def leftMult : Nat → Nat
  | 0     => 1
  | n + 1 => n + 1

/-- Entity grain uniqueness: each entity key `g` has total multiplicity `≤ 1` in `R`. -/
def GrainUnique {α G : Type} [DecidableEq G]
    (rRows : List α) (rBag : α → Nat) (grain : α → G) : Prop :=
  ∀ g : G, listSum rRows (fun tR => if grain tR = g then rBag tR else 0) ≤ 1

/-- Base grain `SUM_m(R) = ∑_{t_R} R(t_R) · m(t_R)`. -/
def sumMeasure {α : Type} (rRows : List α) (rBag : α → Nat) (m : α → Nat) : Nat :=
  listSum rRows (fun tR => rBag tR * m tR)

/-- Factored `INNER JOIN` sum `∑_{t_R} R(t_R) · μ_S(t_R.j) · m(t_R)`. -/
def joinedSumMeasure {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) : Nat :=
  listSum rRows (fun tR => rBag tR * joinMult sRows sBag keyS (keyR tR) * m tR)

/-- Semi-join / pre-aggregation repaired `INNER JOIN` sum `∑_{t_R} R(t_R) · ‖μ_S(t_R.j)‖ · m(t_R)`. -/
def semijoinSumMeasure {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) : Nat :=
  listSum rRows (fun tR => rBag tR * squash (joinMult sRows sBag keyS (keyR tR)) * m tR)

/-- `LEFT JOIN` sum `∑_{t_R} R(t_R) · leftMult(μ_S(t_R.j)) · m(t_R)`. -/
def leftJoinSumMeasure {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) : Nat :=
  listSum rRows (fun tR => rBag tR * leftMult (joinMult sRows sBag keyS (keyR tR)) * m tR)

/-- Pre-aggregated `LEFT JOIN` sum `∑_{t_R} R(t_R) · leftMult(‖μ_S(t_R.j)‖) · m(t_R)`. -/
def leftPreaggSumMeasure {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) : Nat :=
  listSum rRows (fun tR => rBag tR * leftMult (squash (joinMult sRows sBag keyS (keyR tR))) * m tR)

/-- `GrainUnique` implies every row in `rRows` has bag multiplicity `≤ 1` (bridges to `SC4`). -/
theorem grainUnique_implies_row_mult_le_one {α G : Type} [DecidableEq G]
    (rRows : List α) (rBag : α → Nat) (grain : α → G)
    (hG : GrainUnique rRows rBag grain) {tR : α} (ht : tR ∈ rRows) :
    rBag tR ≤ 1 := by
  have h1 := hG (grain tR)
  have h2 := listSum_ge_mem (fun x => if grain x = grain tR then rBag x else 0) ht
  simp only [↓reduceIte] at h2
  exact Nat.le_trans h2 h1

/-- Exact U-expression double-sum join factorization:
    `∑_{t_R} ∑_{t_S} (R(t_R) · S(t_S) · [t_R.j = t_S.j]_3VL) · m(t_R)
     = ∑_{t_R} R(t_R) · μ_S(t_R.j) · m(t_R)`. -/
theorem joinedSumMeasure_eq_double_sum {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    listSum rRows (fun tR =>
      listSum sRows (fun tS =>
        (rBag tR * sBag tS * Val3.ind3 (Val3.eqOpt (keyR tR) (keyS tS))) * m tR))
    = joinedSumMeasure rRows rBag keyR m sRows sBag keyS := by
  unfold joinedSumMeasure joinMult
  apply listSum_congr
  intro tR _
  have hAssoc :
      listSum sRows (fun tS =>
        (rBag tR * sBag tS * Val3.ind3 (Val3.eqOpt (keyR tR) (keyS tS))) * m tR)
      = listSum sRows (fun tS =>
          (rBag tR * (sBag tS * Val3.ind3 (Val3.eqOpt (keyR tR) (keyS tS)))) * m tR) := by
    apply listSum_congr
    intro tS _
    rw [Nat.mul_assoc (rBag tR)]
  rw [hAssoc, listSum_mul_right, listSum_mul_left]

/-- `SC1` (Exact Grain Preservation for `INNER JOIN`):
    `SUM_m(R ⋈_j S) = SUM_m(R)` whenever every active row has `μ_S(t_R.j) = 1`. -/
theorem grain_preservation_inner_SC1 {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hExact : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) = 1) :
    joinedSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m := by
  unfold joinedSumMeasure sumMeasure
  apply listSum_congr
  intro tR ht
  cases h : rBag tR with
  | zero => simp
  | succ k =>
    have hpos : rBag tR > 0 := by rw [h]; exact Nat.succ_pos k
    rw [hExact tR ht hpos, Nat.mul_one]

/-- `leftMult μ = 1` whenever `μ ≤ 1`. -/
theorem leftMult_of_le_one {mu : Nat} (h : mu ≤ 1) : leftMult mu = 1 := by
  cases mu with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero m)

/-- `SC1` (Exact Grain Preservation for `LEFT JOIN`):
    `SUM_m(R ⟕_j S) = SUM_m(R)` whenever every active row has `μ_S(t_R.j) ≤ 1`. -/
theorem grain_preservation_left_SC1 {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hLeOne : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) ≤ 1) :
    leftJoinSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m := by
  unfold leftJoinSumMeasure sumMeasure
  apply listSum_congr
  intro tR ht
  cases h : rBag tR with
  | zero => simp
  | succ k =>
    have hpos : rBag tR > 0 := by rw [h]; exact Nat.succ_pos k
    rw [leftMult_of_le_one (hLeOne tR ht hpos), Nat.mul_one]

/-- Constructive helper: splitting out the excess of one distinguished list element. -/
private theorem listSum_ge_add_excess {α : Type} (xs : List α) (f g : α → Nat)
    (hge : ∀ x ∈ xs, g x ≤ f x) {x0 : α} (hx0 : x0 ∈ xs) :
    listSum xs g + (f x0 - g x0) ≤ listSum xs f := by
  induction xs with
  | nil => cases hx0
  | cons y ys ih =>
    simp only [listSum]
    cases hx0 with
    | head =>
      have h0 : g x0 + (f x0 - g x0) = f x0 := Nat.add_sub_of_le (hge x0 (List.Mem.head ys))
      have htail : listSum ys g ≤ listSum ys f :=
        listSum_le_listSum (fun z hz => hge z (List.Mem.tail x0 hz))
      calc g x0 + listSum ys g + (f x0 - g x0)
          = g x0 + (f x0 - g x0) + listSum ys g := by
              rw [Nat.add_assoc, Nat.add_comm (listSum ys g), ← Nat.add_assoc]
        _ = f x0 + listSum ys g := by rw [h0]
        _ ≤ f x0 + listSum ys f := Nat.add_le_add_left htail (f x0)
    | tail _ hmem =>
      have hy : g y ≤ f y := hge y (List.Mem.head ys)
      have hrec := ih (fun z hz => hge z (List.Mem.tail y hz)) hmem
      calc g y + listSum ys g + (f x0 - g x0)
          = g y + (listSum ys g + (f x0 - g x0)) := Nat.add_assoc _ _ _
        _ ≤ f y + listSum ys f := Nat.add_le_add hy hrec

/-- `BUG1` Closed (Fan-Out Inflation Exact Lower Bound):
    If every active `R` row is covered (`μ_S ≥ 1`) and some active row `t0` with `m(t0) > 0`
    experiences fan-out `μ_S(t0.j) ≥ 2`, then `SUM_m(R ⋈ S)` is inflated by at least
    `R(t0) · (μ_S(t0.j) - 1) · m(t0) > 0`. -/
theorem fanout_inflation_lower_bound_BUG1 {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hCov : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) ≥ 1)
    {t0 : α} (ht0 : t0 ∈ rRows) (hr0 : rBag t0 ≥ 1) (hm0 : m t0 > 0)
    (hFan : joinMult sRows sBag keyS (keyR t0) ≥ 2) :
    joinedSumMeasure rRows rBag keyR m sRows sBag keyS ≥
      sumMeasure rRows rBag m + rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) * m t0 ∧
    joinedSumMeasure rRows rBag keyR m sRows sBag keyS > sumMeasure rRows rBag m := by
  unfold joinedSumMeasure sumMeasure
  let f : α → Nat := fun tR => rBag tR * joinMult sRows sBag keyS (keyR tR) * m tR
  let g : α → Nat := fun tR => rBag tR * m tR
  have hge : ∀ x ∈ rRows, g x ≤ f x := by
    intro x hx
    show rBag x * m x ≤ rBag x * joinMult sRows sBag keyS (keyR x) * m x
    cases h : rBag x with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
    | succ k =>
      have hpos : rBag x > 0 := by rw [h]; exact Nat.succ_pos k
      have hc : 1 ≤ joinMult sRows sBag keyS (keyR x) := hCov x hx hpos
      have h1 : rBag x * 1 ≤ rBag x * joinMult sRows sBag keyS (keyR x) :=
        Nat.mul_le_mul_left (rBag x) hc
      rw [Nat.mul_one] at h1
      have h2 := Nat.mul_le_mul_right (m x) h1
      rw [h] at h2
      exact h2
  have hBound : listSum rRows g + (f t0 - g t0) ≤ listSum rRows f :=
    listSum_ge_add_excess rRows f g hge ht0
  have hMuGe1 : 1 ≤ joinMult sRows sBag keyS (keyR t0) :=
    Nat.le_trans (Nat.le_succ 1) hFan
  have hExcess :
      f t0 - g t0 = rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) * m t0 := by
    have hmu : (joinMult sRows sBag keyS (keyR t0) - 1) + 1 =
        joinMult sRows sBag keyS (keyR t0) := Nat.sub_add_cancel hMuGe1
    have hSplit :
        rBag t0 * joinMult sRows sBag keyS (keyR t0) * m t0 =
        rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) * m t0 + rBag t0 * m t0 := by
      calc rBag t0 * joinMult sRows sBag keyS (keyR t0) * m t0
          = rBag t0 * ((joinMult sRows sBag keyS (keyR t0) - 1) + 1) * m t0 := by
              rw [hmu]
        _ = (rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) + rBag t0 * 1) * m t0 := by
              rw [Nat.mul_add]
        _ = (rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) + rBag t0) * m t0 := by
              rw [Nat.mul_one]
        _ = rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) * m t0 + rBag t0 * m t0 := by
              rw [Nat.add_mul]
    show rBag t0 * joinMult sRows sBag keyS (keyR t0) * m t0 - rBag t0 * m t0 =
      rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) * m t0
    rw [hSplit, Nat.add_sub_cancel]
  rw [hExcess] at hBound
  dsimp only [f, g] at hBound
  have hPosDelta : rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) * m t0 > 0 := by
    have hmu1 : 1 ≤ joinMult sRows sBag keyS (keyR t0) - 1 :=
      Nat.le_sub_of_add_le hFan
    have h1 : rBag t0 * (joinMult sRows sBag keyS (keyR t0) - 1) > 0 :=
      Nat.mul_pos hr0 hmu1
    exact Nat.mul_pos h1 hm0
  have hStrict :
      listSum rRows (fun tR => rBag tR * m tR) <
      listSum rRows (fun tR => rBag tR * joinMult sRows sBag keyS (keyR tR) * m tR) :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPosDelta) hBound
  exact ⟨hBound, hStrict⟩

/-- `SC2` (Semi-Join / Pre-Aggregation Squash Repair Exactness):
    Replacing `μ_S(k)` by `‖μ_S(k)‖` restores exact grain equality on all covered keys
    regardless of arbitrary fan-out `μ_S(k) ≥ 2`. -/
theorem semijoin_squash_repair_exact_SC2 {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K)
    (hCov : ∀ tR ∈ rRows, rBag tR > 0 → joinMult sRows sBag keyS (keyR tR) ≥ 1) :
    semijoinSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m := by
  unfold semijoinSumMeasure sumMeasure
  apply listSum_congr
  intro tR ht
  cases h : rBag tR with
  | zero => simp
  | succ k =>
    have hpos : rBag tR > 0 := by rw [h]; exact Nat.succ_pos k
    rw [squash_of_pos (hCov tR ht hpos), Nat.mul_one]

/-- Semi-join / pre-aggregation repair never inflates a non-negative measure even without FK coverage. -/
theorem semijoin_repair_never_inflates {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    semijoinSumMeasure rRows rBag keyR m sRows sBag keyS ≤ sumMeasure rRows rBag m := by
  unfold semijoinSumMeasure sumMeasure
  apply listSum_le_listSum
  intro tR _
  have hs : squash (joinMult sRows sBag keyS (keyR tR)) ≤ 1 := squash_le_one _
  have h1 : rBag tR * squash (joinMult sRows sBag keyS (keyR tR)) ≤ rBag tR * 1 :=
    Nat.mul_le_mul_left (rBag tR) hs
  rw [Nat.mul_one] at h1
  exact Nat.mul_le_mul_right (m tR) h1

/-- Unconditional `LEFT JOIN` Pre-Aggregation Squash Repair (`SC2` for `LEFT JOIN`):
    `leftMult ‖μ‖ = 1` identically, so `R LEFT JOIN (SELECT j, agg(...) FROM S GROUP BY j)`
    preserves `SUM_m(R)` unconditionally without requiring FK coverage! -/
theorem leftPreagg_repair_unconditional_SC2 {α β K : Type} [DecidableEq K]
    (rRows : List α) (rBag : α → Nat) (keyR : α → Option K) (m : α → Nat)
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    leftPreaggSumMeasure rRows rBag keyR m sRows sBag keyS = sumMeasure rRows rBag m := by
  unfold leftPreaggSumMeasure sumMeasure
  apply listSum_congr
  intro tR _
  rw [leftMult_of_le_one (squash_le_one _), Nat.mul_one]

/-- Effective 2-hop transitive join multiplicity for `R ⋈_{j1} S ⋈_{j2} T`. -/
def twoHopJoinMult {β γ K1 K2 : Type} [DecidableEq K1] [DecidableEq K2]
    (sRows : List β) (sBag : β → Nat) (keyS1 : β → Option K1) (keyS2 : β → Option K2)
    (tRows : List γ) (tBag : γ → Nat) (keyT : γ → Option K2)
    (k1 : Option K1) : Nat :=
  listSum sRows (fun tS =>
    sBag tS * Val3.ind3 (Val3.eqOpt k1 (keyS1 tS)) * joinMult tRows tBag keyT (keyS2 tS))

/-- Transitive 2-hop star/snowflake fan-out composition lower bound:
    If every `S` row matching `k1` fans out into at least `cT` rows of `T`, then
    the composite 2-hop multiplicity is at least `μ_S(k1) · cT`. -/
theorem transitive_two_hop_fanout_lb {β γ K1 K2 : Type} [DecidableEq K1] [DecidableEq K2]
    (sRows : List β) (sBag : β → Nat) (keyS1 : β → Option K1) (keyS2 : β → Option K2)
    (tRows : List γ) (tBag : γ → Nat) (keyT : γ → Option K2)
    (k1 : Option K1) (cT : Nat)
    (hT : ∀ tS ∈ sRows, sBag tS * Val3.ind3 (Val3.eqOpt k1 (keyS1 tS)) > 0 →
            joinMult tRows tBag keyT (keyS2 tS) ≥ cT) :
    twoHopJoinMult sRows sBag keyS1 keyS2 tRows tBag keyT k1 ≥
      joinMult sRows sBag keyS1 k1 * cT := by
  unfold twoHopJoinMult joinMult
  rw [← listSum_mul_right]
  apply listSum_le_listSum
  intro tS htS
  cases h : sBag tS * Val3.ind3 (Val3.eqOpt k1 (keyS1 tS)) with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ w =>
    have hpos : sBag tS * Val3.ind3 (Val3.eqOpt k1 (keyS1 tS)) > 0 := by
      rw [h]; exact Nat.succ_pos w
    have hle := hT tS htS hpos
    rw [← h]
    exact Nat.mul_le_mul_left _ hle

/-- Corollary: even when Hop 1 (`R ⋈ S`) is 1-to-1 (`μ_S(k1) = 1`), Hop 2 (`S ⋈ T`) with `cT ≥ 2`
    forces composite multiplicity `≥ 2` (catches `ATK-12` transitive fan-out!). -/
theorem transitive_two_hop_fanout_ge_two {β γ K1 K2 : Type} [DecidableEq K1] [DecidableEq K2]
    (sRows : List β) (sBag : β → Nat) (keyS1 : β → Option K1) (keyS2 : β → Option K2)
    (tRows : List γ) (tBag : γ → Nat) (keyT : γ → Option K2)
    (k1 : Option K1)
    (hS : joinMult sRows sBag keyS1 k1 ≥ 1)
    (hT : ∀ tS ∈ sRows, sBag tS * Val3.ind3 (Val3.eqOpt k1 (keyS1 tS)) > 0 →
            joinMult tRows tBag keyT (keyS2 tS) ≥ 2) :
    twoHopJoinMult sRows sBag keyS1 keyS2 tRows tBag keyT k1 ≥ 2 := by
  have hlb := transitive_two_hop_fanout_lb sRows sBag keyS1 keyS2 tRows tBag keyT k1 2 hT
  have hmul : 2 ≤ joinMult sRows sBag keyS1 k1 * 2 := by
    have h1 := Nat.mul_le_mul_right 2 hS
    rw [Nat.one_mul] at h1
    exact h1
  exact Nat.le_trans hmul hlb

end SQLCert
