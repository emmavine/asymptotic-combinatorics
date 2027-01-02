module

public import Duplex.Points.Main

@[expose] public section

/-!
# The constant point

The constant point is stationary of value one for every regular law.
-/

namespace Duplex.Points
open Finset Duplex.Signs Duplex.Gains Duplex.Scales
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d : ℝ}

/-- The constant point. -/
theorem constant_near (hm : 0 < m) (h : Regular g d μ) (t : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) : Near t ζ μ 1 1 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨⟨fun i => by simp, one_pos, fun i a => ?_⟩, by linarith, fun i => ?_⟩
  · have h1 : ∑ e : Triple m with e i = a, (μ e : ℂ) = 1 / m := by rw [← Complex.ofReal_sum, h.uniform]; push_cast; rfl
    simp only [Pi.one_apply, prod_const_one, mul_one, map_one, h1, Complex.ofReal_one]
    field_simp
  · simp only [Pi.one_apply, norm_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (m : ℝ))]

end

end Duplex.Points
