module

/- Adapted from ProperPlex/Cubic/Mixed.lean of the library ProperPlex. -/

public import Splitting.Port.Cubic.Budget

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Fourier

theorem fifth_le {H T B : ℝ} (hh : 0 ≤ H) (ht : 0 ≤ T) (hs : H ≤ B) (hb : B ≤ 1) :
    12 * (H + T)^5 ≤ 384 * (H^2 * B + T^5) := by
  have ha : H^3 ≤ B := (show H^3 ≤ H from by simpa using pow_le_pow_of_le_one hh (hs.trans hb) (by decide : 1 ≤ 3)).trans hs
  have hu : H^5 ≤ H^2 * B :=
    (le_of_eq (by ring : H^5 = H^2 * H^3)).trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  have hv := hh.trans hs
  rcases le_total H T with h|h
  · have hx := pow_le_pow_left₀ (add_nonneg hh ht) (by linarith : H+T ≤ 2*T) 5
    linarith only [hx,mul_nonneg (sq_nonneg H) hv]
  · have hx := pow_le_pow_left₀ (add_nonneg hh ht) (by linarith : H+T ≤ 2*H) 5
    linarith only [hx,hu,pow_nonneg ht 5]

theorem mixed_le {H T B : ℝ} (hh : 0 ≤ H) (ht : 0 ≤ T) (hs : H ≤ B)
    (hu : T ≤ B) (hb : B ≤ 1) :
    8 * mixedError H T ≤ 24 * (H^2 * B) + 8 * H * T^3 := by
  have h₁ := (mul_le_of_le_one_right hh (hs.trans hb)).trans hs
  have h₂ := (mul_le_of_le_one_right hh (hu.trans hb)).trans hs
  have h₃ := (mul_le_of_le_one_right ht (hu.trans hb)).trans hu
  unfold mixedError
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg H),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg H),mul_le_mul_of_nonneg_left h₃ (sq_nonneg H)]

end

end ProperPlex.Central
