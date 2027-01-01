module

public import SpectralFactors.Nibble.Skeleton

@[expose] public section

/-! An explicit absolute exponent for the two error terms. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

open Filter

lemma scales_of_large_root {d D : ℕ}
    (hd : 1 ≤ d) (hlarge : d ≤ 2 * D) (hsub : D ≤ d)
    {x : ℝ} (hx : 10000 ≤ x) (hroot : x ^ 800 = d) :
    Scale d D ((x ^ 4)⁻¹) ∧ 3 * (x ^ 4)⁻¹ ≤ (x ^ 2)⁻¹ ∧
      20 * (x ^ 4)⁻¹ + 3 * (x ^ 4)⁻¹ * log D ≤ (x ^ 2)⁻¹ := by
  have hp : 0 < x := by linarith
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hl : log D ≤ 800 * x := by
    have hlog := Real.log_le_log hD (show (D : ℝ) ≤ d by exact_mod_cast hsub)
    rw [← hroot, Real.log_pow] at hlog
    push_cast at hlog
    linarith [Real.log_le_sub_one_of_pos hp]
  refine ⟨⟨by positivity, ?_, ?_, hlarge, hsub⟩, ?_, ?_⟩
  · have h : 10000 ≤ x ^ 4 := hx.trans (le_self_pow₀ (by linarith) (by decide))
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  · rw [inv_pow, ← pow_mul, ← hroot]
    exact inv_mul_cancel₀ (pow_ne_zero _ hp.ne')
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem parameters : Parameters := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1 / 800 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 10000))
  refine ⟨1 / 400, by norm_num, max 1 d₀, ?_⟩
  intro d hd D hlarge hsub
  let x := (d : ℝ) ^ ((1 : ℝ) / 800)
  have hx : 10000 ≤ x := hd₀ d ((le_max_right _ _).trans hd)
  have hroot : x ^ 800 = d := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    norm_num
  have he : (d : ℝ) ^ (-(1 / 400 : ℝ)) = (x ^ 2)⁻¹ := by
    unfold x
    rw [Real.rpow_neg (Nat.cast_nonneg d), ← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    norm_num
  rw [he]
  exact ⟨_,scales_of_large_root ((le_max_left _ _).trans hd) hlarge hsub hx hroot⟩

end

end SpectralFactors.Nibble
