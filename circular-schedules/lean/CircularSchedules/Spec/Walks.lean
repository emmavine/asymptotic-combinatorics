module

public import Mathlib

/-!
# Closed walks

`cyc A w` is the weight of the closed walk `w 0, w 1, ..., w m, w 0`. The total weight is `tr A^(m+1)`, and the closed walks with
two given equal vertices have total weight `∑_u (A^a)_uu (A^b)_uu`, `a + b = m + 1`.
-/

@[expose] public section

namespace CircularSchedules.Spec
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)

/-- Weight of the walk `u, w 0, ..., w (m-1), z`. -/
def pth : (m : ℕ) → V → (Fin m → V) → V → ℝ
  | 0, u, _, z => A u z
  | m + 1, u, w, z => A u (w 0) * pth m (w 0) (Fin.tail w) z

lemma sum_fin_succ {m : ℕ} (f : (Fin (m + 1) → V) → ℝ) : ∑ w, f w = ∑ x, ∑ w : Fin m → V, f (Fin.cons x w) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => V).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma sum_pth : ∀ (m : ℕ) (u z : V), ∑ w, pth A m u w z = (A ^ (m + 1)) u z := by
  intro m
  induction m with
  | zero => intro u z; simp [pth]
  | succ m ih =>
    intro u z
    rw [sum_fin_succ, pow_succ', Matrix.mul_apply]
    refine sum_congr rfl fun x _ => ?_
    simp only [pth, Fin.cons_zero, Fin.tail_cons]
    rw [← mul_sum, ih]

lemma sum_pth_at : ∀ (m : ℕ) (k : Fin m) (u v z : V),
    ∑ w, (if w k = v then pth A m u w z else 0) = (A ^ ((k : ℕ) + 1)) u v * (A ^ (m - k)) v z := by
  intro m
  induction m with
  | zero => intro k; exact k.elim0
  | succ m ih =>
    intro k u v z
    rw [sum_fin_succ]
    induction k using Fin.cases with
    | zero =>
      simp only [pth, Fin.cons_zero, Fin.tail_cons, Fin.val_zero, zero_add, pow_one, Nat.sub_zero]
      rw [sum_eq_single v]
      · simp only [if_true]; rw [← mul_sum, sum_pth]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (mem_univ v) h
    | succ k =>
      simp only [pth, Fin.cons_succ, Fin.tail_cons, Fin.val_succ, Fin.cons_zero, Nat.add_sub_add_right]
      rw [pow_succ' A ((k : ℕ) + 1), Matrix.mul_apply, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_assoc, ← ih k x v z, mul_sum]
      exact sum_congr rfl fun w _ => by split_ifs <;> simp

/-- Weight of a closed walk. -/
def cyc {m : ℕ} (w : Fin (m + 1) → V) : ℝ := ∏ i, A (w i) (w (i + 1))

lemma cyc_cons {m : ℕ} (u : V) (w : Fin m → V) : cyc A (Fin.cons (α := fun _ => V) u w) = pth A m u w u := by
  have key : ∀ (m : ℕ) (w : Fin (m + 1) → V) (z : V),
      (∏ i : Fin m, A (w i.castSucc) (w i.succ)) * A (w (Fin.last m)) z = pth A m (w 0) (Fin.tail w) z := by
    intro m
    induction m with
    | zero => intro w z; simp [pth]
    | succ m ih =>
      intro w z
      rw [Fin.prod_univ_succ, mul_assoc]
      have := ih (Fin.tail w) z
      simp only [Fin.tail] at this
      simp only [pth, Fin.tail]
      rw [← this]
      rfl
  unfold cyc
  rw [Fin.prod_univ_castSucc, Fin.last_add_one]
  have := key m (Fin.cons (α := fun _ => V) u w) u
  rw [Fin.tail_cons, Fin.cons_zero] at this
  rw [Fin.cons_zero, ← this]
  simp only [Fin.coeSucc_eq_succ]

lemma sum_cyc (m : ℕ) : ∑ w : Fin (m + 1) → V, cyc A w = (A ^ (m + 1)).trace := by
  rw [sum_fin_succ]
  simp only [cyc_cons, sum_pth, Matrix.trace, Matrix.diag]

lemma sum_cyc_zero {m : ℕ} (k : Fin m) : ∑ w : Fin (m + 1) → V, (if w k.succ = w 0 then cyc A w else 0) =
    ∑ u, (A ^ ((k : ℕ) + 1)) u u * (A ^ (m - k)) u u := by
  rw [sum_fin_succ]
  simp only [cyc_cons, Fin.cons_succ, Fin.cons_zero, sum_pth_at]

lemma cyc_rot {m : ℕ} (i : Fin (m + 1)) (w : Fin (m + 1) → V) : cyc A (fun x => w (x + i)) = cyc A w := by
  unfold cyc
  rw [← Equiv.prod_comp (Equiv.addRight i) fun x => A (w x) (w (x + 1))]
  exact prod_congr rfl fun x _ => by simp only [Equiv.coe_addRight]; rw [add_right_comm]

/-- Closed walks with two given equal vertices. -/
lemma sum_cyc_eq {m : ℕ} {i j : Fin (m + 1)} (h : i ≠ j) : ∃ k : Fin m,
    ∑ w : Fin (m + 1) → V, (if w i = w j then cyc A w else 0) = ∑ u, (A ^ ((k : ℕ) + 1)) u u * (A ^ (m - k)) u u := by
  obtain ⟨k, hk⟩ : ∃ k : Fin m, k.succ = i - j := ⟨(i - j).pred (sub_ne_zero.2 h), Fin.succ_pred _ _⟩
  refine ⟨k, ?_⟩
  rw [← sum_cyc_zero]
  symm
  rw [← (Equiv.arrowCongr (Equiv.addRight j).symm (Equiv.refl V)).sum_comp]
  refine sum_congr rfl fun w _ => ?_
  have e : (Equiv.arrowCongr (Equiv.addRight j).symm (Equiv.refl V)) w = fun x => w (x + j) := rfl
  rw [e, cyc_rot, hk]
  simp only [sub_add_cancel, zero_add]

/-- **Walks with a repetition.** -/
theorem trace_le {m : ℕ} (h0 : ∀ u v, 0 ≤ A u v) {B : ℝ}
    (hB : ∀ k : Fin m, ∑ u, (A ^ ((k : ℕ) + 1)) u u * (A ^ (m - k)) u u ≤ B) (hB0 : 0 ≤ B) :
    (A ^ (m + 1)).trace ≤ ∑ w : Fin (m + 1) → V, (if Function.Injective w then cyc A w else 0) + (m + 1 : ℝ) ^ 2 * B := by
  classical
  have c0 : ∀ w : Fin (m + 1) → V, 0 ≤ cyc A w := fun w => prod_nonneg fun _ _ => h0 _ _
  have pt : ∀ w : Fin (m + 1) → V, cyc A w ≤ (if Function.Injective w then cyc A w else 0) +
      ∑ p : Fin (m + 1) × Fin (m + 1), if p.1 ≠ p.2 then (if w p.1 = w p.2 then cyc A w else 0) else 0 := by
    intro w
    have s0 : ∀ p : Fin (m + 1) × Fin (m + 1), 0 ≤ if p.1 ≠ p.2 then (if w p.1 = w p.2 then cyc A w else 0) else 0 :=
      fun p => by split_ifs <;> first | exact c0 w | exact le_rfl
    by_cases hw : Function.Injective w
    · rw [if_pos hw]; exact le_add_of_nonneg_right (sum_nonneg fun p _ => s0 p)
    · rw [if_neg hw, zero_add]
      unfold Function.Injective at hw
      push Not at hw
      obtain ⟨i, j, h1, h2⟩ := hw
      refine le_trans (le_of_eq ?_) (single_le_sum (fun p _ => s0 p) (mem_univ (i, j)))
      simp [h1, h2]
  rw [← sum_cyc]
  refine (sum_le_sum fun w _ => pt w).trans ?_
  rw [sum_add_distrib]
  refine add_le_add_right ?_ _
  rw [sum_comm]
  calc _ ≤ ∑ _p : Fin (m + 1) × Fin (m + 1), B := sum_le_sum fun p _ => by
        by_cases h : p.1 = p.2
        · simp [h, hB0]
        · simp only [ne_eq, h, not_false_eq_true, if_true]
          obtain ⟨k, hk⟩ := sum_cyc_eq A h
          rw [hk]; exact hB k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end CircularSchedules.Spec
