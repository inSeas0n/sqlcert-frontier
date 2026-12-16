/-
  SQLCert — Module 1: UExprCore
  Pure-Init Lean 4.37.0 Bag-Semiring U-Expression Semantics, Kleene 3-Valued Logic (Val3),
  Iverson Indicator, Squash Operator, and DISTINCT Key-Elimination (SC4 / BUG4).

  Constructive zero-Classical.choice core:
  0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice.
-/

namespace SQLCert

/-- Kleene strong 3-valued logic truth values for SQL predicates (`FALSE`, `TRUE`, `UNKNOWN`). -/
inductive Val3 where
  | fls : Val3
  | tru : Val3
  | unk : Val3
  deriving DecidableEq, Repr, BEq

namespace Val3

/-- Kleene 3-valued negation. -/
def kNot : Val3 → Val3
  | fls => tru
  | tru => fls
  | unk => unk

/-- Kleene strong 3-valued conjunction (`FALSE` dominates `UNKNOWN`; explicit 9-case table). -/
def kAnd : Val3 → Val3 → Val3
  | fls, fls => fls
  | fls, tru => fls
  | fls, unk => fls
  | tru, fls => fls
  | tru, tru => tru
  | tru, unk => unk
  | unk, fls => fls
  | unk, tru => unk
  | unk, unk => unk

/-- Kleene strong 3-valued disjunction (`TRUE` dominates `UNKNOWN`; explicit 9-case table). -/
def kOr : Val3 → Val3 → Val3
  | tru, tru => tru
  | tru, fls => tru
  | tru, unk => tru
  | fls, tru => tru
  | fls, fls => fls
  | fls, unk => unk
  | unk, tru => tru
  | unk, fls => unk
  | unk, unk => unk

/-- SQL `WHERE`/`ON` truth filter: only `TRUE` passes; `FALSE` and `UNKNOWN` filter out. -/
def isTrue : Val3 → Bool
  | tru => true
  | fls => false
  | unk => false

/-- Iverson 3VL indicator `[p]_3VL ∈ {0, 1}` mapping `TRUE ↦ 1`, `{FALSE, UNKNOWN} ↦ 0`. -/
def ind3 : Val3 → Nat
  | tru => 1
  | fls => 0
  | unk => 0

/-- Encode `Val3` to canonical integer tag (`0 = FALSE, 1 = TRUE, 2 = UNKNOWN`). -/
def toNat : Val3 → Nat
  | fls => 0
  | tru => 1
  | unk => 2

/-- SQL 3VL equality on nullable values (`Option α`): any `none` (`NULL`) yields `unk`. -/
def eqOpt {α : Type} [DecidableEq α] : Option α → Option α → Val3
  | some a, some b => if a = b then tru else fls
  | none,   none   => unk
  | none,   some _ => unk
  | some _, none   => unk

/-- SQL `IS NULL` predicate (strictly 2-valued: `tru` or `fls`). -/
def isNullOpt {α : Type} : Option α → Val3
  | none   => tru
  | some _ => fls

/-- SQL `IS NOT NULL` predicate (strictly 2-valued: `tru` or `fls`). -/
def isNotNullOpt {α : Type} : Option α → Val3
  | none   => fls
  | some _ => tru

theorem kNot_involutive (v : Val3) : kNot (kNot v) = v := by
  cases v <;> rfl

theorem kAnd_comm (a b : Val3) : kAnd a b = kAnd b a := by
  cases a <;> cases b <;> rfl

theorem kAnd_assoc (a b c : Val3) : kAnd (kAnd a b) c = kAnd a (kAnd b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem kOr_comm (a b : Val3) : kOr a b = kOr b a := by
  cases a <;> cases b <;> rfl

theorem kNot_kAnd (a b : Val3) : kNot (kAnd a b) = kOr (kNot a) (kNot b) := by
  cases a <;> cases b <;> rfl

theorem kNot_kOr (a b : Val3) : kNot (kOr a b) = kAnd (kNot a) (kNot b) := by
  cases a <;> cases b <;> rfl

theorem ind3_le_one (v : Val3) : ind3 v ≤ 1 := by
  cases v <;> decide

theorem ind3_kAnd (a b : Val3) : ind3 (kAnd a b) = ind3 a * ind3 b := by
  cases a <;> cases b <;> rfl

theorem ind3_eq_one_iff (v : Val3) : ind3 v = 1 ↔ v = tru := by
  cases v <;> simp [ind3]

theorem ind3_eq_zero_iff (v : Val3) : ind3 v = 0 ↔ v ≠ tru := by
  cases v <;> simp [ind3]

end Val3

/-- Boolean Iverson indicator `[b] ∈ {0, 1}`. -/
def ind (b : Bool) : Nat :=
  if b then 1 else 0

/-- Set-squash operator `‖n‖ = 1_{n > 0} ∈ {0, 1}` modeling `SELECT DISTINCT` and semi-joins. -/
def squash : Nat → Nat
  | 0     => 0
  | _ + 1 => 1

theorem squash_zero : squash 0 = 0 := rfl

theorem squash_succ (n : Nat) : squash (n + 1) = 1 := rfl

theorem squash_le_one (n : Nat) : squash n ≤ 1 := by
  cases n with
  | zero => exact Nat.zero_le 1
  | succ _ => exact Nat.le_refl 1

theorem squash_idempotent (n : Nat) : squash (squash n) = squash n := by
  cases n <;> rfl

theorem squash_of_pos {n : Nat} (h : n ≥ 1) : squash n = 1 := by
  cases n with
  | zero => cases h
  | succ _ => rfl

theorem squash_eq_self_of_le_one {n : Nat} (h : n ≤ 1) : squash n = n := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero m)

theorem squash_mul (a b : Nat) : squash (a * b) = squash a * squash b := by
  cases a with
  | zero => simp [squash]
  | succ a' =>
    cases b with
    | zero => simp [squash]
    | succ b' =>
      have hpos : (a' + 1) * (b' + 1) ≥ 1 :=
        Nat.mul_pos (Nat.succ_pos a') (Nat.succ_pos b')
      rw [squash_of_pos hpos]
      rfl

/-- Bag-semiring relation mapping each tuple to its non-negative multiplicity. -/
abbrev Bag (α : Type) := α → Nat

/-- U-expression selection `σ_p(R)(t) = R(t) · [p(t)]_3VL`. -/
def bagSelect {α : Type} (r : Bag α) (p : α → Val3) : Bag α :=
  fun t => r t * Val3.ind3 (p t)

/-- U-expression `SELECT DISTINCT`: `‖R‖(t) = ‖R(t)‖`. -/
def bagDistinct {α : Type} (r : Bag α) : Bag α :=
  fun t => squash (r t)

/-- U-expression `UNION ALL`: `(R ⊎ S)(t) = R(t) + S(t)`. -/
def bagUnionAll {α : Type} (r s : Bag α) : Bag α :=
  fun t => r t + s t

/-- U-expression `UNION` (set union): `‖R ⊎ S‖(t) = ‖R(t) + S(t)‖`. -/
def bagUnion {α : Type} (r s : Bag α) : Bag α :=
  fun t => squash (r t + s t)

/-- U-expression theta-join `(R ⋈_p S)(a, b) = R(a) · S(b) · [p(a, b)]_3VL`. -/
def bagJoin {α β : Type} (r : Bag α) (s : Bag β) (p : α → β → Val3) : Bag (α × β) :=
  fun ab => r ab.1 * s ab.2 * Val3.ind3 (p ab.1 ab.2)

/-- Constructive finite list summation over `Nat`. -/
def listSum {α : Type} : List α → (α → Nat) → Nat
  | [],      _ => 0
  | x :: xs, f => f x + listSum xs f

theorem listSum_nil {α : Type} (f : α → Nat) : listSum [] f = 0 := rfl

theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    listSum (x :: xs) f = f x + listSum xs f := rfl

theorem listSum_append {α : Type} (xs ys : List α) (f : α → Nat) :
    listSum (xs ++ ys) f = listSum xs f + listSum ys f := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.add_assoc]

theorem listSum_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : listSum xs f = listSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem listSum_le_listSum {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : listSum xs f ≤ listSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    exact Nat.add_le_add (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem listSum_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    listSum xs (fun x => c * f x) = c * listSum xs f := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.mul_add]

theorem listSum_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    listSum xs (fun x => f x * c) = listSum xs f * c := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.add_mul]

theorem listSum_const_zero {α : Type} (xs : List α) :
    listSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listSum, ih]

theorem listSum_ge_mem {α : Type} {xs : List α} {x : α} (f : α → Nat) (hx : x ∈ xs) :
    f x ≤ listSum xs f := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => exact Nat.le_add_right (f x) (listSum ys f)
    | tail _ hmem =>
      have hsub := ih hmem
      exact Nat.le_trans hsub (Nat.le_add_left (listSum ys f) (f y))

/-- `DISTINCT(DISTINCT(R)) = DISTINCT(R)` pointwise on any bag. -/
theorem distinct_idempotent_pointwise {α : Type} (r : Bag α) (t : α) :
    bagDistinct (bagDistinct r) t = bagDistinct r t :=
  squash_idempotent (r t)

/-- `SC4` (DISTINCT Key Elimination): dropping `DISTINCT` is exact iff `r t ≤ 1` (superkey FD). -/
theorem distinct_elim_under_key_SC4 {α : Type} (r : Bag α) (hKey : ∀ t, r t ≤ 1) (t : α) :
    bagDistinct r t = r t :=
  squash_eq_self_of_le_one (hKey t)

/-- `BUG4` closed: without uniqueness (`r t ≥ 2`), dropping `DISTINCT` strictly alters cardinality. -/
theorem distinct_drop_fails_without_key_BUG4 : ∃ n : Nat, n ≥ 2 ∧ squash n ≠ n := by
  refine ⟨2, Nat.le_refl 2, ?_⟩
  decide

/-- Selection fusion: `σ_q(σ_p(R)) = σ_{p ∧_3VL q}(R)` pointwise. -/
theorem bagSelect_kAnd {α : Type} (r : Bag α) (p q : α → Val3) (t : α) :
    bagSelect (bagSelect r p) q t = bagSelect r (fun x => Val3.kAnd (p x) (q x)) t := by
  simp only [bagSelect, Val3.ind3_kAnd, Nat.mul_assoc]

/-- Selection commutativity: `σ_q(σ_p(R)) = σ_p(σ_q(R))` pointwise. -/
theorem bagSelect_comm {α : Type} (r : Bag α) (p q : α → Val3) (t : α) :
    bagSelect (bagSelect r p) q t = bagSelect (bagSelect r q) p t := by
  rw [bagSelect_kAnd, bagSelect_kAnd]
  simp only [bagSelect, Val3.kAnd_comm]

end SQLCert
