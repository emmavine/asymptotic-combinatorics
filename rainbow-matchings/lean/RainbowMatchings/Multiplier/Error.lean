module

public import RainbowMatchings.Multiplier.Truncation

@[expose] public section

/-! Uniform control for each term in the linear window. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace OrderPoly

theorem propagate {x y a b z K : ℝ} {j : ℕ}
    (hx : |x| ≤ K * 4^j) (ha : 1/2 ≤ a) (hb : |b| ≤ 1) (hz : |z| ≤ K * 2^j)
    (hk : 0 ≤ K) (he : a*y = b*x-z) : |y| ≤ K * 4^(j+1) := by
  have hd : 1/2 * |y| ≤ |b*x-z| := by
    rw [← he,abs_mul,abs_of_nonneg (by linarith : 0 ≤ a)]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hc : |b*x| ≤ K * 4^j := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans hx
  have hu : K * 2^j ≤ K * 4^j := by gcongr; norm_num
  have ht := hd.trans ((abs_sub _ _).trans (add_le_add hc (hz.trans hu)))
  rw [pow_succ]
  linarith

theorem uniform_error (h : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {n j : ℕ}, 1 ≤ n → 16*j ≤ n →
      |D n j - partialSum h j (n:ℝ)⁻¹| ≤ (U / (n:ℝ)^(h+1)) * 4^j := by
  obtain ⟨U,hU,hu⟩ := last_coefficients h
  refine ⟨U,hU,?_⟩
  intro n j hn hj
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hp : (0:ℝ) ≤ (n:ℝ)⁻¹ := by positivity
  induction j with
  | zero =>
    rw [origin,show D n 0 = 1 by simp [D],sub_self,abs_zero]
    positivity
  | succ j ih =>
    let t := (n:ℝ)⁻¹
    have hab : |1-t| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht)]; linarith
    have hh := hu j t hp ht
    let z := t^(h+1) * (p (h+1) j - p (h+1) (j+1) + t * (B j * p h (j+1)))
    have hz : |z| ≤ U / (n:ℝ)^(h+1) * 2^j := by
      unfold z
      rw [abs_mul,abs_of_nonneg (pow_nonneg hp _)]
      refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hp _)).trans ?_
      rw [inv_pow,div_eq_mul_inv]
      exact le_of_eq (by ring)
    apply propagate (ih (by omega)) (safe n j hj) hab hz (by positivity)
    unfold z t
    linear_combination exact_step n j hj - defect h j (n:ℝ)⁻¹

end OrderPoly

end

end RainbowMatchings
