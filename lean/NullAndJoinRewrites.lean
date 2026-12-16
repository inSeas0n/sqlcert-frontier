/-
  SQLCert — Module 3: NullAndJoinRewrites
  Pure-Init Lean 4.37.0 Semantics for INNER vs LEFT JOIN, NULL-Preserving Predicate Pushdown (SC3 / BUG2),
  NOT IN vs NOT EXISTS iff NOT NULL (BUG3), COUNT(*) vs COUNT(col), and NULL = NULL Join Rejection.

  Constructive zero-Classical.choice core:
  0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice.
-/

import UExprCore
import GrainFanoutAlgebra

namespace SQLCert

/-- `INNER JOIN` multiplicity for one `R`-tuple against `sRows` with `ON` + `WHERE`. -/
def innerJoinWhereMult {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3) : Nat :=
  listSum sRows (fun s => sBag s * Val3.ind3 (onPred s) * Val3.ind3 (wherePred (some s)))

/-- `LEFT JOIN` followed by `WHERE wherePred`:
    if `ON` matches `0` rows in `S`, a single `NULL`-padded row (`none`) is emitted and filtered by `wherePred none`;
    otherwise matched `S` rows are filtered by `wherePred (some s)`. -/
def leftJoinWhereMult {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3) : Nat :=
  match listSum sRows (fun s => sBag s * Val3.ind3 (onPred s)) with
  | 0     => Val3.ind3 (wherePred none)
  | _ + 1 => listSum sRows (fun s => sBag s * Val3.ind3 (onPred s) * Val3.ind3 (wherePred (some s)))

/-- `LEFT JOIN` with `wherePred` pushed into the `ON` clause (before `NULL`-padding). -/
def leftJoinOnPushMult {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3) : Nat :=
  leftMult (listSum sRows (fun s => sBag s * Val3.ind3 (Val3.kAnd (onPred s) (wherePred (some s)))))

private theorem listSum_eq_zero_iff {α : Type} (xs : List α) (f : α → Nat) :
    listSum xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil =>
    constructor
    · intro _ x hx; cases hx
    · intro _; rfl
  | cons x xs ih =>
    simp only [listSum]
    constructor
    · intro h y hy
      have hpair := Nat.add_eq_zero_iff.mp h
      cases hy with
      | head => exact hpair.1
      | tail _ hmem => exact (ih.mp hpair.2) y hmem
    · intro hall
      have hx0 : f x = 0 := hall x (List.Mem.head xs)
      have hxs0 : listSum xs f = 0 := ih.mpr (fun y hy => hall y (List.Mem.tail x hy))
      rw [hx0, hxs0]

/-- Strict (NULL-rejecting) `WHERE` silently collapses `LEFT JOIN` into `INNER JOIN` (`BUG2` mechanism). -/
theorem leftJoin_strict_where_equals_inner {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3)
    (hStrict : wherePred none ≠ Val3.tru) :
    leftJoinWhereMult sRows sBag onPred wherePred =
      innerJoinWhereMult sRows sBag onPred wherePred := by
  unfold leftJoinWhereMult innerJoinWhereMult
  cases hZero : listSum sRows (fun s => sBag s * Val3.ind3 (onPred s)) with
  | zero =>
    have hInd0 : Val3.ind3 (wherePred none) = 0 := (Val3.ind3_eq_zero_iff _).mpr hStrict
    rw [hInd0]
    have hall := (listSum_eq_zero_iff sRows (fun s => sBag s * Val3.ind3 (onPred s))).mp hZero
    symm
    apply (listSum_eq_zero_iff sRows _).mpr
    intro s hs
    have hs0 := hall s hs
    rw [hs0, Nat.zero_mul]
  | succ _ => rfl

/-- `SC3` (NULL-Preserving `LEFT JOIN` Predicate Pushdown):
    Pushing `wherePred` from `WHERE` into `ON` is exact when `wherePred none = tru` and
    every `ON`-matched active `S`-row satisfies `wherePred (some s) = tru`. -/
theorem leftJoin_where_pushdown_SC3 {β : Type} (sRows : List β) (sBag : β → Nat)
    (onPred : β → Val3) (wherePred : Option β → Val3)
    (hNullTrue : wherePred none = Val3.tru)
    (hMatchedTrue : ∀ s ∈ sRows, sBag s > 0 → onPred s = Val3.tru →
      wherePred (some s) = Val3.tru) :
    leftJoinWhereMult sRows sBag onPred wherePred =
      leftJoinOnPushMult sRows sBag onPred wherePred := by
  unfold leftJoinWhereMult leftJoinOnPushMult
  have hSumEq :
      listSum sRows (fun s => sBag s * Val3.ind3 (Val3.kAnd (onPred s) (wherePred (some s)))) =
      listSum sRows (fun s => sBag s * Val3.ind3 (onPred s)) := by
    apply listSum_congr
    intro s hs
    rw [Val3.ind3_kAnd, ← Nat.mul_assoc]
    cases hb : sBag s with
    | zero => simp
    | succ k =>
      cases ho : onPred s with
      | fls => simp [Val3.ind3]
      | unk => simp [Val3.ind3]
      | tru =>
        have hpos : sBag s > 0 := by rw [hb]; exact Nat.succ_pos k
        have hw := hMatchedTrue s hs hpos ho
        simp [Val3.ind3, hw]
  have hWhereEq :
      listSum sRows (fun s => sBag s * Val3.ind3 (onPred s) * Val3.ind3 (wherePred (some s))) =
      listSum sRows (fun s => sBag s * Val3.ind3 (onPred s)) := by
    apply listSum_congr
    intro s hs
    cases hb : sBag s with
    | zero => simp
    | succ k =>
      cases ho : onPred s with
      | fls => simp [Val3.ind3]
      | unk => simp [Val3.ind3]
      | tru =>
        have hpos : sBag s > 0 := by rw [hb]; exact Nat.succ_pos k
        have hw := hMatchedTrue s hs hpos ho
        simp [Val3.ind3, hw]
  rw [hSumEq, hWhereEq]
  cases listSum sRows (fun s => sBag s * Val3.ind3 (onPred s)) with
  | zero =>
    rw [hNullTrue]
    rfl
  | succ _ => rfl

/-- `BUG2` Closed: Strict `WHERE S.x = 5` on unmatched `LEFT JOIN` drops the row (`0 ≠ 1`). -/
theorem leftJoin_strict_where_drops_unmatched_BUG2 :
    leftJoinWhereMult ([] : List Nat) (fun _ => 1) (fun _ => Val3.fls)
      (fun o => Val3.eqOpt o (some 5)) = 0 ∧
    leftJoinOnPushMult ([] : List Nat) (fun _ => 1) (fun _ => Val3.fls)
      (fun o => Val3.eqOpt o (some 5)) = 1 := by
  constructor <;> rfl

/-- SQL 3-valued `x NOT IN (ys)`: conjunction of `NOT (x = y)` across all `y ∈ ys`. -/
def sqlNotIn {α : Type} [DecidableEq α] (x : Option α) : List (Option α) → Val3
  | []      => Val3.tru
  | y :: ys => Val3.kAnd (Val3.kNot (Val3.eqOpt x y)) (sqlNotIn x ys)

/-- SQL 2-valued `NOT EXISTS (SELECT 1 FROM S WHERE S.y = x)`:
    `fls` if some `y ∈ ys` matches `x` (`eqOpt x y = tru`), else `tru` (never `unk`). -/
def sqlNotExists {α : Type} [DecidableEq α] (x : Option α) : List (Option α) → Val3
  | []      => Val3.tru
  | y :: ys => if Val3.isTrue (Val3.eqOpt x y) then Val3.fls else sqlNotExists x ys

/-- `NOT IN` equals `NOT EXISTS` in exact 3VL whenever `x` and every `y ∈ ys` are `NOT NULL`. -/
theorem notIn_eq_notExists_of_notNull {α : Type} [DecidableEq α]
    (xv : α) (ys : List (Option α)) (hNotNull : ∀ y ∈ ys, y ≠ none) :
    sqlNotIn (some xv) ys = sqlNotExists (some xv) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : y ≠ none := hNotNull y (List.Mem.head ys)
    have hrest : ∀ z ∈ ys, z ≠ none := fun z hz => hNotNull z (List.Mem.tail y hz)
    cases y with
    | none => exact absurd rfl hy
    | some yv =>
      simp only [sqlNotIn, sqlNotExists, Val3.eqOpt]
      cases decEq xv yv with
      | isTrue hEq =>
        simp only [hEq, ↓reduceIte, Val3.kNot, Val3.isTrue]
        cases sqlNotIn (some yv) ys <;> rfl
      | isFalse hNe =>
        simp only [hNe, ↓reduceIte, Val3.kNot, Val3.isTrue, Bool.false_eq_true, ih hrest]
        cases sqlNotExists (some xv) ys <;> rfl

/-- `NOT EXISTS` returns `tru` whenever no element of `ys` equals `x`. -/
theorem sqlNotExists_tru_of_no_match {α : Type} [DecidableEq α]
    (x : Option α) (ys : List (Option α))
    (hNoMatch : ∀ y ∈ ys, Val3.eqOpt x y ≠ Val3.tru) :
    sqlNotExists x ys = Val3.tru := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [sqlNotExists]
    have hne : Val3.eqOpt x y ≠ Val3.tru := hNoMatch y (List.Mem.head ys)
    cases h : Val3.eqOpt x y with
    | tru => exact absurd h hne
    | fls =>
      simp only [Val3.isTrue, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun z hz => hNoMatch z (List.Mem.tail y hz))
    | unk =>
      simp only [Val3.isTrue, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun z hz => hNoMatch z (List.Mem.tail y hz))

/-- Helper: when no `y ∈ ys` equals `x`, `sqlNotIn x ys` is never `fls`. -/
private theorem sqlNotIn_ne_fls_of_no_match {α : Type} [DecidableEq α]
    (x : Option α) (ys : List (Option α))
    (hNoMatch : ∀ y ∈ ys, Val3.eqOpt x y ≠ Val3.tru) :
    sqlNotIn x ys ≠ Val3.fls := by
  induction ys with
  | nil => intro h; cases h
  | cons y ys ih =>
    simp only [sqlNotIn]
    have hne := hNoMatch y (List.Mem.head ys)
    have hrest := ih (fun z hz => hNoMatch z (List.Mem.tail y hz))
    cases h : Val3.eqOpt x y with
    | tru => exact absurd h hne
    | fls =>
      simp only [Val3.kNot]
      cases hr : sqlNotIn x ys with
      | fls => exact absurd hr hrest
      | tru => intro hc; cases hc
      | unk => intro hc; cases hc
    | unk =>
      simp only [Val3.kNot]
      cases hr : sqlNotIn x ys with
      | fls => exact absurd hr hrest
      | tru => intro hc; cases hc
      | unk => intro hc; cases hc

/-- `BUG3` Closed Universally (NULL Poison in `NOT IN`):
    If `none ∈ ys` and no `y ∈ ys` equals `x`, then `sqlNotIn x ys = unk` (`ind3 = 0`)
    whereas `sqlNotExists x ys = tru` (`ind3 = 1`). -/
theorem notIn_null_poison_BUG3 {α : Type} [DecidableEq α]
    (x : Option α) (ys : List (Option α))
    (hNull : none ∈ ys)
    (hNoMatch : ∀ y ∈ ys, Val3.eqOpt x y ≠ Val3.tru) :
    sqlNotIn x ys = Val3.unk ∧
    Val3.ind3 (sqlNotIn x ys) = 0 ∧
    Val3.ind3 (sqlNotExists x ys) = 1 := by
  have hUnk : sqlNotIn x ys = Val3.unk := by
    induction ys with
    | nil => cases hNull
    | cons y ys ih =>
      simp only [sqlNotIn]
      cases hNull with
      | head =>
        have hEqNull : Val3.eqOpt x none = Val3.unk := by cases x <;> rfl
        rw [hEqNull]
        have hrest := sqlNotIn_ne_fls_of_no_match x ys (fun z hz => hNoMatch z (List.Mem.tail none hz))
        cases hr : sqlNotIn x ys with
        | fls => exact absurd hr hrest
        | tru => rfl
        | unk => rfl
      | tail _ hmem =>
        have hsub := ih hmem (fun z hz => hNoMatch z (List.Mem.tail y hz))
        rw [hsub]
        have hne := hNoMatch y (List.Mem.head ys)
        cases h : Val3.eqOpt x y with
        | tru => exact absurd h hne
        | fls => rfl
        | unk => rfl
  have hNE := sqlNotExists_tru_of_no_match x ys hNoMatch
  exact ⟨hUnk, by rw [hUnk]; rfl, by rw [hNE]; rfl⟩

/-- Exact `iff` characterization for unmatched non-NULL probe `some xv`:
    `ind3 (NOT IN) = ind3 (NOT EXISTS) ↔ ∀ y ∈ ys, y ≠ none`. -/
theorem notIn_ind3_eq_notExists_iff_notNull {α : Type} [DecidableEq α]
    (xv : α) (ys : List (Option α))
    (hNoMatch : ∀ y ∈ ys, Val3.eqOpt (some xv) y ≠ Val3.tru) :
    Val3.ind3 (sqlNotIn (some xv) ys) = Val3.ind3 (sqlNotExists (some xv) ys) ↔
      (∀ y ∈ ys, y ≠ none) := by
  constructor
  · intro hEq y hy hIsNone
    subst hIsNone
    have hPoison := notIn_null_poison_BUG3 (some xv) ys hy hNoMatch
    rw [hPoison.2.1, hPoison.2.2] at hEq
    exact Nat.zero_ne_one hEq
  · intro hNN
    rw [notIn_eq_notExists_of_notNull xv ys hNN]

/-- `COUNT(*)` over a list of rows (represented by a projected nullable column). -/
def countStar {α : Type} (rows : List (Option α)) : Nat :=
  rows.length

/-- `COUNT(col)` counts strictly non-NULL entries. -/
def countCol {α : Type} (rows : List (Option α)) : Nat :=
  listSum rows (fun o => Val3.ind3 (Val3.isNotNullOpt o))

private theorem countCol_cons_none {α : Type} (os : List (Option α)) :
    countCol (none :: os) = countCol os := by
  simp [countCol, listSum, Val3.isNotNullOpt, Val3.ind3]

private theorem countCol_cons_some {α : Type} (v : α) (os : List (Option α)) :
    countCol (some v :: os) = countCol os + 1 := by
  simp only [countCol, listSum, Val3.isNotNullOpt, Val3.ind3]
  exact Nat.add_comm 1 _

/-- `COUNT(col) ≤ COUNT(*)` always. -/
theorem countCol_le_countStar {α : Type} (rows : List (Option α)) :
    countCol rows ≤ countStar rows := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons o os ih =>
    cases o with
    | none =>
      rw [countCol_cons_none]
      unfold countStar at ih ⊢
      exact Nat.le_trans ih (Nat.le_succ os.length)
    | some v =>
      rw [countCol_cons_some]
      unfold countStar at ih ⊢
      exact Nat.succ_le_succ ih

/-- Exact `iff`: `COUNT(*) = COUNT(col) ↔` column is provably `NOT NULL` on all rows. -/
theorem countStar_eq_countCol_iff_notNull {α : Type} (rows : List (Option α)) :
    countStar rows = countCol rows ↔ (∀ o ∈ rows, o ≠ none) := by
  induction rows with
  | nil =>
    constructor
    · intro _ o ho; cases ho
    · intro _; rfl
  | cons o os ih =>
    constructor
    · intro hEq x hx
      cases o with
      | none =>
        have hle := countCol_le_countStar os
        rw [countCol_cons_none] at hEq
        unfold countStar at hEq hle
        simp only [List.length] at hEq
        rw [← hEq] at hle
        exact absurd hle (Nat.not_succ_le_self os.length)
      | some v =>
        cases hx with
        | head => intro hContra; cases hContra
        | tail _ hmem =>
          rw [countCol_cons_some] at hEq
          unfold countStar at hEq
          simp only [List.length] at hEq
          have hSub : countStar os = countCol os := Nat.succ.inj hEq
          exact (ih.mp hSub) x hmem
    · intro hall
      have ho : o ≠ none := hall o (List.Mem.head os)
      cases o with
      | none => exact absurd rfl ho
      | some v =>
        have hSub : countStar os = countCol os :=
          ih.mpr (fun x hx => hall x (List.Mem.tail (some v) hx))
        rw [countCol_cons_some]
        unfold countStar at hSub ⊢
        simp only [List.length, hSub]

/-- `NULL = NULL` evaluates to `UNKNOWN` in SQL 3VL (never `TRUE`). -/
theorem null_eq_null_is_unk {α : Type} [DecidableEq α] :
    Val3.eqOpt (none : Option α) none = Val3.unk := rfl

/-- `NULL = NULL` has Iverson indicator `0`. -/
theorem null_eq_null_ind3_zero {α : Type} [DecidableEq α] :
    Val3.ind3 (Val3.eqOpt (none : Option α) none) = 0 := rfl

/-- `NULL` join key never matches any row in `S` (even `NULL` keys in `S`). -/
theorem joinMult_null_key_zero {β K : Type} [DecidableEq K]
    (sRows : List β) (sBag : β → Nat) (keyS : β → Option K) :
    joinMult sRows sBag keyS none = 0 := by
  unfold joinMult
  apply (listSum_eq_zero_iff sRows _).mpr
  intro s _
  cases keyS s <;> rfl

end SQLCert
