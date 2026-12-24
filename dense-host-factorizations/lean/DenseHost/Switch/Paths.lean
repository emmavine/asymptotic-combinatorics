module

public import DenseHost.OpNorm

@[expose] public section

/-!
# Sums over paths with prescribed steps

`pe X n i x z y` is the weight of the path `x → z 0 → ⋯ → z (n-1) → y` whose steps carry the matrices `X i`, `X (i+1)`, ....
The sum over all inner vertices is an entry of the product `mprod X i (n+1)`; prescribing one or two inner vertices cuts
the product in two or three pieces.
-/

namespace DenseHost.Switch

open Finset Matrix
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `X_i X_{i+1} ⋯ X_{i+n-1}`. -/
def mprod (X : ℕ → Matrix V V ℝ) : ℕ → ℕ → Matrix V V ℝ
  | _, 0 => 1
  | i, n + 1 => X i * mprod X (i + 1) n

lemma mprod_zero (X : ℕ → Matrix V V ℝ) (i : ℕ) : mprod X i 0 = 1 := rfl
lemma mprod_succ (X : ℕ → Matrix V V ℝ) (i n : ℕ) : mprod X i (n + 1) = X i * mprod X (i + 1) n := rfl
lemma mprod_one (X : ℕ → Matrix V V ℝ) (i : ℕ) : mprod X i 1 = X i := by simp [mprod]

lemma mprod_add (X : ℕ → Matrix V V ℝ) : ∀ (m n i : ℕ), mprod X i (m + n) = mprod X i m * mprod X (i + m) n := by
  intro m
  induction m with
  | zero => intro n i; simp [mprod]
  | succ m ih =>
    intro n i
    rw [show m + 1 + n = (m + n) + 1 by omega, mprod_succ, ih, mprod_succ, Matrix.mul_assoc,
      show i + 1 + m = i + (m + 1) by omega]

/-- The weight of the path `x → z 0 → ⋯ → z (n-1) → y`. -/
def pe (X : ℕ → Matrix V V ℝ) : (n : ℕ) → ℕ → V → (Fin n → V) → V → ℝ
  | 0, i, x, _, y => X i x y
  | n + 1, i, x, z, y => X i x (z 0) * pe X n (i + 1) (z 0) (Fin.tail z) y

lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → V) → ℝ) :
    ∑ z, f z = ∑ v, ∑ z : Fin n → V, f (Fin.cons v z) := by
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  rfl

lemma pe_cons (X : ℕ → Matrix V V ℝ) (n i : ℕ) (x v y : V) (z : Fin n → V) :
    pe X (n + 1) i x (Fin.cons v z) y = X i x v * pe X n (i + 1) v z y := by
  simp [pe]

lemma pe_nonneg {X : ℕ → Matrix V V ℝ} (hX : ∀ i u v, 0 ≤ X i u v) :
    ∀ (n i : ℕ) (x : V) (z : Fin n → V) (y : V), 0 ≤ pe X n i x z y := by
  intro n
  induction n with
  | zero => intro i x z y; exact hX _ _ _
  | succ n ih => intro i x z y; exact mul_nonneg (hX _ _ _) (ih _ _ _ _)

/-- All paths. -/
lemma sum_pe (X : ℕ → Matrix V V ℝ) : ∀ (n i : ℕ) (x y : V), ∑ z, pe X n i x z y = mprod X i (n + 1) x y := by
  intro n
  induction n with
  | zero => intro i x y; simp [pe, mprod_one]
  | succ n ih =>
    intro i x y
    rw [sum_cons]
    simp only [pe_cons, ← mul_sum, ih]
    rw [mprod_succ X i (n + 1), Matrix.mul_apply]

/-- Paths with one prescribed inner vertex. -/
lemma sum_pe_one (X : ℕ → Matrix V V ℝ) : ∀ (n i : ℕ) (q : Fin n) (x y u : V),
    ∑ z, (if z q = u then pe X n i x z y else 0) =
      mprod X i (q + 1) x u * mprod X (i + (q + 1)) (n - q) u y := by
  intro n
  induction n with
  | zero => intro i q; exact q.elim0
  | succ n ih =>
    intro i q x y u
    rw [sum_cons]
    induction q using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, pe_cons, Fin.val_zero, zero_add, mprod_one, Nat.sub_zero]
      rw [sum_eq_single u]
      · simp only [if_true, ← mul_sum, sum_pe]
      · intro v _ hv; simp [hv]
      · simp
    | succ q =>
      simp only [Fin.cons_succ, pe_cons, Fin.val_succ]
      have h : ∀ v, ∑ z : Fin n → V, (if z q = u then X i x v * pe X n (i + 1) v z y else 0) =
          X i x v * (mprod X (i + 1) (q + 1) v u * mprod X (i + 1 + (q + 1)) (n - q) u y) := by
        intro v
        rw [← ih, mul_sum]
        exact sum_congr rfl fun z _ => by split_ifs <;> simp
      simp only [h]
      rw [mprod_succ X i (q + 1), Matrix.mul_apply, sum_mul, show i + 1 + (q.val + 1) = i + (q.val + 1 + 1) by omega,
        show n + 1 - (q.val + 1) = n - q.val by omega]
      exact sum_congr rfl fun v _ => by ring

/-- Paths with two prescribed inner vertices. -/
lemma sum_pe_two (X : ℕ → Matrix V V ℝ) : ∀ (n i : ℕ) (p q : Fin n) (_ : p < q) (x y u v : V),
    ∑ z, (if z p = u ∧ z q = v then pe X n i x z y else 0) =
      mprod X i (p + 1) x u * mprod X (i + (p + 1)) (q - p) u v * mprod X (i + (q + 1)) (n - q) v y := by
  intro n
  induction n with
  | zero => intro i q; exact q.elim0
  | succ n ih =>
    intro i p q hpq x y u v
    rw [sum_cons]
    induction q using Fin.cases with
    | zero => exact absurd hpq (Fin.not_lt_zero _)
    | succ q =>
      induction p using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ, pe_cons, Fin.val_zero, zero_add, mprod_one, Nat.sub_zero, Fin.val_succ]
        rw [sum_eq_single u]
        · have h : ∀ z : Fin n → V, (if z q = v then X i x u * pe X n (i + 1) u z y else 0) =
              X i x u * (if z q = v then pe X n (i + 1) u z y else 0) := by
            intro z; by_cases h : z q = v <;> simp [h]
          simp only [true_and, h, ← mul_sum, sum_pe_one]
          rw [show i + 1 + (q.val + 1) = i + (q.val + 1 + 1) by omega, show n + 1 - (q.val + 1) = n - q.val by omega]
          ring
        · intro w _ hw; simp [hw]
        · simp
      | succ p =>
        have hpq' : p < q := Fin.succ_lt_succ_iff.1 hpq
        simp only [Fin.cons_succ, pe_cons, Fin.val_succ]
        have h : ∀ w, ∑ z : Fin n → V, (if z p = u ∧ z q = v then X i x w * pe X n (i + 1) w z y else 0) =
            X i x w * (mprod X (i + 1) (p + 1) w u * mprod X (i + 1 + (p + 1)) (q - p) u v *
              mprod X (i + 1 + (q + 1)) (n - q) v y) := by
          intro w
          rw [← ih (i + 1) p q hpq', mul_sum]
          exact sum_congr rfl fun z _ => by split_ifs <;> simp
        simp only [h]
        rw [mprod_succ X i (p + 1), Matrix.mul_apply, sum_mul, sum_mul,
          show i + 1 + (q.val + 1) = i + (q.val + 1 + 1) by omega, show n + 1 - (q.val + 1) = n - q.val by omega,
          show i + 1 + (p.val + 1) = i + (p.val + 1 + 1) by omega,
          show q.val + 1 - (p.val + 1) = q.val - p.val by omega]
        exact sum_congr rfl fun v _ => by ring

/-! ## Doubly stochastic steps -/

/-- Nonnegative entries, rows and columns of sum one. -/
structure DS (P : Matrix V V ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ P u v
  row : ∀ u, ∑ v, P u v = 1
  col : ∀ v, ∑ u, P u v = 1

lemma DS.one : DS (1 : Matrix V V ℝ) :=
  ⟨fun u v => by rw [Matrix.one_apply]; split_ifs <;> norm_num, fun u => by simp [Matrix.one_apply],
    fun v => by simp [Matrix.one_apply]⟩

lemma DS.mul {P Q : Matrix V V ℝ} (hP : DS P) (hQ : DS Q) : DS (P * Q) := by
  refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
  · rw [Matrix.mul_apply]; exact sum_nonneg fun w _ => mul_nonneg (hP.nonneg _ _) (hQ.nonneg _ _)
  · simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, hQ.row, mul_one, hP.row]
  · simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul, hP.col, one_mul, hQ.col]

lemma DS.mprod {X : ℕ → Matrix V V ℝ} (hX : ∀ i, DS (X i)) : ∀ n i, DS (mprod X i n) := by
  intro n
  induction n with
  | zero => intro i; exact DS.one
  | succ n ih => intro i; exact (hX i).mul (ih _)

lemma DS.le_one {P : Matrix V V ℝ} (hP : DS P) (u v : V) : P u v ≤ 1 := by
  rw [← hP.row u]
  exact single_le_sum (f := fun v => P u v) (fun w _ => hP.nonneg u w) (mem_univ v)

/-- A factor with entries `≤ β` bounds the entries of the product. -/
lemma mul_entry_le_left {P Q : Matrix V V ℝ} (hQ : DS Q) {β : ℝ} (h : ∀ u v, P u v ≤ β) (u v : V) :
    (P * Q) u v ≤ β := by
  rw [Matrix.mul_apply]
  calc ∑ w, P u w * Q w v ≤ ∑ w, β * Q w v := sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (h u w) (hQ.nonneg _ _)
    _ = β := by rw [← mul_sum, hQ.col, mul_one]

lemma mul_entry_le_right {P Q : Matrix V V ℝ} (hP : DS P) {β : ℝ} (h : ∀ u v, Q u v ≤ β) (u v : V) :
    (P * Q) u v ≤ β := by
  rw [Matrix.mul_apply]
  calc ∑ w, P u w * Q w v ≤ ∑ w, P u w * β := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w v) (hP.nonneg _ _)
    _ = β := by rw [← sum_mul, hP.row, one_mul]

/-- If one of the steps `i, …, i+n-1` has entries `≤ β`, so has the product. -/
lemma mprod_entry_le {X : ℕ → Matrix V V ℝ} (hX : ∀ i, DS (X i)) {β : ℝ} :
    ∀ (n i r : ℕ) (_ : i ≤ r) (_ : r < i + n) (_ : ∀ u v, X r u v ≤ β) (u v : V), mprod X i n u v ≤ β := by
  intro n
  induction n with
  | zero => intro i r h1 h2; omega
  | succ n ih =>
    intro i r h1 h2 h u v
    rw [mprod_succ]
    rcases eq_or_lt_of_le h1 with rfl | h3
    · exact mul_entry_le_left (DS.mprod hX n _) h u v
    · exact mul_entry_le_right (hX i) (fun u v => ih (i + 1) r h3 (by omega) h u v) u v

end

end DenseHost.Switch
