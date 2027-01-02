module

public import Mathlib

@[expose] public section

/-!
# Families of maximal determinant in the unit ball of a norm

In the ball of a norm `N` on `ℝ ^ p` there is a family of `p` vectors with the largest determinant. The coordinates of `x` in
this family are at most `N x`. If the norm decreases to `N'` and some `x` has `2 p * N' x < N x`, the largest determinant at least
doubles. The determinants are bounded below and above, so this happens a controlled number of times.
-/

namespace Duplex.Lattice
open Finset

noncomputable section

variable {p : ℕ} {N N' : Seminorm ℝ (Fin p → ℝ)} {ν M : ℝ} {b b' : Fin p → Fin p → ℝ}

/-- The absolute value of the determinant of the rows. -/
def vol (b : Fin p → Fin p → ℝ) : ℝ := |(Matrix.of b).det|

/-- A family of the unit ball with the largest determinant. -/
structure MaxBase (N : Seminorm ℝ (Fin p → ℝ)) (b : Fin p → Fin p → ℝ) : Prop where
  le : ∀ j, N (b j) ≤ 1
  maximal : ∀ b', (∀ j, N (b' j) ≤ 1) → vol b' ≤ vol b

theorem exists_maxBase (hν : 0 < ν) (h1 : ∀ x, ν * ‖x‖ ≤ N x) (hM : 0 ≤ M) (h2 : ∀ x, N x ≤ M * ‖x‖) : ∃ b, MaxBase N b := by
  have hc : Continuous N := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub N x y).trans (h2 _)
  let S : Set (Fin p → Fin p → ℝ) := {b | ∀ j, N (b j) ≤ 1}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [S, Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_le (hc.comp (continuous_apply j)) continuous_const
    · refine (Metric.isBounded_closedBall (x := 0) (r := ν⁻¹)).subset fun b hb => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [← one_div, le_div_iff₀ hν, mul_comm]
      exact (h1 _).trans (hb j)
  have hd : Continuous (vol : (Fin p → Fin p → ℝ) → ℝ) := by
    unfold vol
    exact (Continuous.matrix_det continuous_id).abs
  obtain ⟨b, hb, hm⟩ := hS.exists_isMaxOn ⟨0, fun j => by simp⟩ hd.continuousOn
  exact ⟨b, hb, fun b' hb' => hm hb'⟩

theorem sum_le {E ι : Type} [AddCommGroup E] [Module ℝ E] (N : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s f

theorem scale_sum {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] {x : E} {c : ι → ℝ} {b : ι → E} (t : ℝ)
    (h : x = ∑ i, c i • b i) : ∑ i, (t • c) i • b i = t • x := by
  rw [h, smul_sum]
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_assoc]

namespace MaxBase

theorem ge (h : MaxBase N b) (hM : 0 < M) (h2 : ∀ x, N x ≤ M * ‖x‖) : (M⁻¹) ^ p ≤ vol b := by
  refine le_trans (le_of_eq ?_) (h.maximal (fun j => M⁻¹ • Pi.single j 1) fun j => ?_)
  · have h3 : Matrix.of (fun j : Fin p => M⁻¹ • (Pi.single j 1 : Fin p → ℝ)) = M⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [vol, h3, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_of_nonneg (by positivity)]
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ hM, mul_one]
    refine (h2 _).trans (mul_le_of_le_one_right hM.le ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]

theorem vol_le (h : MaxBase N b) (hν : 0 < ν) (h1 : ∀ x, ν * ‖x‖ ≤ N x) : vol b ≤ p.factorial * (ν⁻¹) ^ p := by
  have h3 := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (abs : ℝ → ℝ)) (A := Matrix.of b) (x := ν⁻¹) fun i j => by
    change |b i j| ≤ ν⁻¹
    have h4 := (h1 (b i)).trans (h.le i)
    have h5 := norm_le_pi_norm (b i) j
    rw [Real.norm_eq_abs] at h5
    rw [← one_div, le_div_iff₀ hν]
    nlinarith
  rw [Fintype.card_fin, nsmul_eq_mul] at h3
  exact h3

theorem vol_update (b : Fin p → Fin p → ℝ) (c : Fin p → ℝ) (j : Fin p) :
    vol (Function.update b j (∑ i, c i • b i)) = |c j| * vol b := by
  have h3 := Matrix.det_updateRow_sum (Matrix.of b) j c
  rw [vol, vol, ← abs_mul, ← smul_eq_mul, ← h3]
  rfl

/-- **The coordinates are at most the norm.** -/
theorem coords (h : MaxBase N b) (hν : 0 < ν) (h1 : ∀ x, ν * ‖x‖ ≤ N x) (h0 : 0 < vol b) (x : Fin p → ℝ) :
    ∃ c : Fin p → ℝ, x = ∑ j, c j • b j ∧ ∀ j, |c j| ≤ N x := by
  have hu : IsUnit (Matrix.of b).det := isUnit_iff_ne_zero.mpr (abs_pos.mp h0)
  refine ⟨Matrix.vecMul x (Matrix.of b)⁻¹, ?_, fun j => ?_⟩
  · have h3 : Matrix.vecMul (Matrix.vecMul x (Matrix.of b)⁻¹) (Matrix.of b) = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    rw [Matrix.vecMul_eq_sum] at h3
    exact h3.symm
  set c := Matrix.vecMul x (Matrix.of b)⁻¹ with hc
  have h3 : x = ∑ j, c j • b j := by
    have h3 : Matrix.vecMul c (Matrix.of b) = x := by
      rw [hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    rw [Matrix.vecMul_eq_sum] at h3
    exact h3.symm
  by_cases hx : x = 0
  · have : c = 0 := by rw [hc, hx, Matrix.zero_vecMul]
    rw [this, Pi.zero_apply, abs_zero]
    exact apply_nonneg _ _
  have hN : 0 < N x := lt_of_lt_of_le (mul_pos hν (norm_pos_iff.mpr hx)) (h1 x)
  have h4 := h.maximal (Function.update b j (∑ i, ((N x)⁻¹ • c) i • b i)) fun i => by
    by_cases hi : i = j
    · subst hi
      have h5 := scale_sum (N x)⁻¹ h3
      rw [Function.update_self, h5, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hN.ne']
    · rw [Function.update_of_ne hi]
      exact h.le i
  rw [vol_update, mul_le_iff_le_one_left h0, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < (N x)⁻¹),
    inv_mul_le_iff₀ hN, mul_one] at h4
  exact h4

/-- **The largest determinant doubles.** -/
theorem double (h : MaxBase N b) (h' : MaxBase N' b') (hle : ∀ x, N' x ≤ N x) (hν : 0 < ν) (h1 : ∀ x, ν * ‖x‖ ≤ N x)
    (h1' : ∀ x, ν * ‖x‖ ≤ N' x) (h0 : 0 < vol b) {x : Fin p → ℝ} (hx : 2 * p * N' x < N x) : 2 * vol b ≤ vol b' := by
  obtain ⟨c, h3, -⟩ := h.coords hν h1 h0 x
  have h4 : N x ≤ ∑ j, |c j| := by
    conv_lhs => rw [h3]
    refine (sum_le N _ _).trans (sum_le_sum fun j _ => ?_)
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (h.le j)
  obtain ⟨j, hj⟩ : ∃ j, 2 * N' x < |c j| := by
    by_contra! hc
    have h5 := sum_le_sum fun j (_ : j ∈ univ) => hc j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    linarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hN : 0 < N' x := lt_of_lt_of_le (mul_pos hν (norm_pos_iff.mpr hx0)) (h1' x)
  have h5 := h'.maximal (Function.update b j (∑ i, ((N' x)⁻¹ • c) i • b i)) fun i => by
    by_cases hi : i = j
    · subst hi
      have h5 := scale_sum (N' x)⁻¹ h3
      rw [Function.update_self, h5, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hN.ne']
    · rw [Function.update_of_ne hi]
      exact (hle _).trans (h.le i)
  rw [vol_update, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < (N' x)⁻¹)] at h5
  refine le_trans (mul_le_mul_of_nonneg_right ?_ h0.le) h5
  rw [← div_eq_inv_mul, le_div_iff₀ hN]
  exact hj.le

end MaxBase

end

end Duplex.Lattice
