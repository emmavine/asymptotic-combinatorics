module

/- Adapted from ProperPlex/Classes/Compare.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Action

/-! # Comparison of the action with the energy of the free coordinates -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection

variable {V E : Type} {m : ℕ} {b : Fin m} {A : E → Finset V} {D : Finset E}
    {p : E → Fin m → ℝ} {α : ℝ}

/-- The sum over all colours equals the sum over free colours. -/
theorem sumEnergy_cells (A : E → Finset V) (D : Finset E) (θ : Angles b V) :
    sumEnergy A D θ = ∑ e ∈ D, ∑ i, turnDist (cell A θ e i) ^ 2 := by
  unfold sumEnergy restrictedEnergy
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ b]
  simp only [cell_b, turnDist_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, cell_free]

theorem d_sq_lower (A : E → Finset V) (θ : Angles b V) (e : E) (i : Fin m) :
    32 * turnDist (cell A θ e i) ^ 2 ≤ d A θ e i b ^ 2 := by
  rw [← sq_abs (d A θ e i b), d_abs, cell_b, sub_zero, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [Real.pi_gt_three]

theorem d_sq_upper (A : E → Finset V) (θ : Angles b V) (e : E) (i j : Fin m) :
    d A θ e i j ^ 2 ≤ 128 * (turnDist (cell A θ e i) ^ 2 + turnDist (cell A θ e j) ^ 2) := by
  rw [← sq_abs, d_abs, mul_pow]
  have hpi : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
  exact (mul_le_mul hpi (turnDist_sub_sq_le _ _) (sq_nonneg _) (by norm_num)).trans_eq (by ring)

theorem action_lower (ha : 0 < α) (hp : ∀ e i, 0 ≤ p e i)
    (hl : ∀ e ∈ D, ∀ i, α / 4 ≤ p e i) (A : E → Finset V) (θ : Angles b V) :
    α ^ 2 * sumEnergy A D θ ≤ action A D p θ := by
  rw [sumEnergy_cells, action, le_div_iff₀ (by norm_num), mul_sum, sum_mul]
  refine sum_le_sum fun e he => ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hpair := mul_le_mul (hl e he i) (hl e he b) (by positivity) (hp e i)
  calc
    _ = α / 4 * (α / 4) * (32 * turnDist (cell A θ e i) ^ 2) := by ring
    _ ≤ p e i * p e b * d A θ e i b ^ 2 :=
      mul_le_mul hpair (d_sq_lower _ _ _ _) (by positivity) (mul_nonneg (hp e i) (hp e b))
    _ ≤ _ := single_le_sum (f := fun j => p e i * p e j * d A θ e i j ^ 2)
      (fun j _ => mul_nonneg (mul_nonneg (hp e i) (hp e j)) (sq_nonneg _)) (mem_univ b)

theorem weighted_pair_sum (p f : Fin m → ℝ) (ht : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (f i + f j)) = 2 * ∑ i, p i * f i := by
  simp_rw [mul_add, sum_add_distrib]
  rw [sum_comm (f := fun i j => p i * p j * f j)]
  simp only [← sum_mul, ← mul_sum, ht, mul_one, one_mul, two_mul]

theorem action_upper (hp : ∀ e i, 0 ≤ p e i) (ht : ∀ e, ∑ i, p e i = 1)
    (A : E → Finset V) (D : Finset E) (θ : Angles b V) :
    action A D p θ ≤ 128 * sumEnergy A D θ := by
  rw [action, sumEnergy_cells, div_le_iff₀ (by norm_num), mul_sum, sum_mul]
  refine sum_le_sum fun e _ => ?_
  let f (i : Fin m) := turnDist (cell A θ e i) ^ 2
  have hw : (∑ i, p e i * f i) ≤ ∑ i, f i := by
    refine sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    exact (single_le_sum (f := p e) (fun j _ => hp e j) (mem_univ i)).trans_eq (ht e)
  calc
    _ ≤ 128 * ∑ i, ∑ j, p e i * p e j * (f i + f j) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_left_comm (128 : ℝ)]
      exact mul_le_mul_of_nonneg_left (d_sq_upper _ _ _ _ _) (mul_nonneg (hp e i) (hp e j))
    _ ≤ _ := by
      rw [weighted_pair_sum _ _ (ht e)]
      unfold f at *
      linarith only [hw]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {n r ρ : ℕ} {k : Fin m → ℕ} {G : Finset E}

theorem action_bounds (ha : 0 < α) (h : Law A n r ρ α k b D G p) (θ : Angles b V) :
    α ^ 2 * sumEnergy A D θ ≤ action A D p θ ∧ action A D p θ ≤ 128 * sumEnergy A D θ :=
  ⟨action_lower ha h.nonneg h.lower A θ, action_upper h.nonneg h.total A D θ⟩

end ProperPlex.Fourier

end
