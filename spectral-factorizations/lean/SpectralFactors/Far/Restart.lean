module

public import SpectralFactors.Far.Powers

@[expose] public section

/-! The reopening density and the cost of the edge-overlap tests. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

namespace Scale

variable {d D s : ℕ} {x v : ℝ} (b : Scale d x v)
include b

lemma lower_s (hs : (d:ℝ) ≤ 2*s*x^2) : x^16000 ≤ s := by
  have hx := b.pos
  have hh := (b.step (by norm_num : (2:ℝ) ≤ 100000)
    (by decide : 16002 < 20000)).trans (b.degree.trans hs)
  apply le_of_mul_le_mul_right _ (show 0 < 2*x^2 by positivity)
  linarith only [hh]

lemma restart (hD : D ≤ d) (hs : (d:ℝ) ≤ 2*s*x^2) (hcap : 2*(s:ℝ) ≤ d) :
    Reopen.Setup d D s (x^510) (s/x^4) (s/x^508) (1/x^500) (v*d) := by
  have hx := b.pos
  have hq := b.lower_s hs
  have hp : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hq
  have hwide : 128*x^4 ≤ x^510*(1/x^500) := by
    have hh := b.step (by norm_num : (128:ℝ) ≤ 100000) (by decide : 504 < 510)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hh]
  have h₀ : 1/x^500 ≤ 1 :=
    (b.small (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 500)).trans (by norm_num)
  have hc := b.rules (l:=510) (g:=4) (e:=508) (by decide) (by decide) (by decide)
    hcap ((b.mono (by decide : 510*30 ≤ 16000)).trans hq) (by decide) (by decide)
    (by positivity) h₀ hwide
  refine ⟨hD,hc,?_,?_,?_,?_⟩
  · have hh := b.step (by norm_num : (2:ℝ) ≤ 100000) (by decide : 510 < 1200)
    calc
      _ ≤ (1/x^1200)*(2*s*x^2) := by
        exact (mul_le_mul_of_nonneg_right b.defect (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hs (by positivity))
      _ ≤ _ := by
        rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right hh hp.le]
  · have hh := b.step (by norm_num : (128:ℝ) ≤ 100000) (by decide : 504 < 508)
    have he : (1/x^500)*((s:ℝ)/x^4)/128 = s/(128*x^504) := by
      field_simp
    rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh hp.le]
  · have hh := b.mono (by decide : 1000 ≤ 1200)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg d)
    rw [div_pow,one_pow,← pow_mul]
    exact b.defect.trans (one_div_le_one_div_of_le (by positivity) hh)
  have hd : (0:ℝ) < d := by exact_mod_cast b.d_pos
  have hh := (b.step (by norm_num : (4:ℝ) ≤ 100000)
    (by decide : 2001 < 20000)).trans b.degree
  calc
    _ ≤ 4*x*d := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b.clock (by norm_num)) hd.le
    _ ≤ _ := by
      rw [div_pow,one_pow,one_div,inv_mul_eq_div,div_pow,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hh hd.le]

lemma remaining (hs : (d:ℝ) ≤ 2*s*x^2) :
    8*(1/x^500)*d ≤ (s:ℝ)/x^4 - s/x^4/2 := by
  have hx := b.pos
  have hq := b.lower_s hs
  have hp : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hq
  apply (mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*(1/x^500) by positivity)).trans
  rw [show (s:ℝ)/x^4-s/x^4/2 = s/(2*x^4) by ring]
  field_simp
  linarith only [b.large,b.grow (by decide : 0 < 494)]

end Scale
end

end SpectralFactors.Far
