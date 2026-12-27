module

public import HamRows.Steps

/-!
# Hadamard's inequality for small entries, and a convergent series
-/

@[expose] public section

namespace HamRows.Det

open Finset
open scoped Classical

/-- Hadamard's inequality for `Fin k`. -/
theorem hadamard_fin {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) {b : ℝ} (h : ∀ i j, |M i j| ≤ b) : |M.det| ≤ (√k * b) ^ k := by
  have fact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) := ⟨by simp⟩
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun j => WithLp.toLp 2 fun i => M i j
  have h1 := e.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust _ e rfl, Module.Basis.det_apply] at h1
  have h2 : e.toBasis.toMatrix v = M := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp [e, v]
  rw [h2] at h1
  have each : ∀ j, ‖v j‖ ≤ √k * b := by
    intro j
    have b0 : 0 ≤ b := (abs_nonneg _).trans (h j j)
    rw [EuclideanSpace.norm_eq]
    calc √(∑ i, ‖(v j).ofLp i‖ ^ 2) ≤ √(k * b ^ 2) := by
          refine Real.sqrt_le_sqrt ((sum_le_sum fun i _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])))
          exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = √k * b := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq b0]
  calc |M.det| ≤ ∏ j, ‖v j‖ := h1
    _ ≤ ∏ _j : Fin k, √k * b := by gcongr with j; exact each j
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem hadamard {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) {b : ℝ} (h : ∀ i j, |M i j| ≤ b) :
    |M.det| ≤ (√(Fintype.card X) * b) ^ Fintype.card X := by
  let e := Fintype.equivFin X
  rw [← Matrix.det_submatrix_equiv_self e.symm M]
  exact hadamard_fin _ fun i j => h _ _

/-- `k³ M^k √k^k / k!`. -/
noncomputable def tm (M : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ 3 * M ^ k * √k ^ k / k.factorial

theorem tm_nonneg {M : ℝ} (hM : 0 ≤ M) (k : ℕ) : 0 ≤ tm M k := by unfold tm; positivity

theorem summable_tm {M : ℝ} (hM : 0 ≤ M) : Summable (tm M) := by
  have g : Summable fun k : ℕ => (k : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k := summable_pow_mul_geometric_of_norm_lt_one 3 (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat g ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈(2 * M * Real.exp 1) ^ 2⌉₊ + 1)] with k hk
  have k1 : 1 ≤ k := by omega
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have s0 : 0 < √k := Real.sqrt_pos.2 k0
  rw [Real.norm_of_nonneg (tm_nonneg hM k)]
  have big : 2 * M * Real.exp 1 ≤ √k := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (by omega : ⌈(2 * M * Real.exp 1) ^ 2⌉₊ ≤ k)
  -- `√k ^ k / k! ≤ (e / √k) ^ k`
  have f : √k ^ k / k.factorial ≤ (Real.exp 1 / √k) ^ k := by
    have a := Real.pow_div_factorial_le_exp (k : ℝ) k0.le k
    have b : (k : ℝ) ^ k = √k ^ k * √k ^ k := by rw [← mul_pow, Real.mul_self_sqrt k0.le]
    rw [div_pow, le_div_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one]
    refine le_trans (le_of_eq ?_) a
    rw [b]; ring
  have r : M * (Real.exp 1 / √k) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ s0]; linarith
  calc tm M k = (k : ℝ) ^ 3 * (M ^ k * (√k ^ k / k.factorial)) := by unfold tm; ring
    _ ≤ (k : ℝ) ^ 3 * (M ^ k * (Real.exp 1 / √k) ^ k) := by gcongr
    _ = (k : ℝ) ^ 3 * (M * (Real.exp 1 / √k)) ^ k := by rw [mul_pow M]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r k) (by positivity)

end HamRows.Det
