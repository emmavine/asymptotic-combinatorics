module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

theorem power_le (hn : 0 < n) {i j : ℕ} (h : i ≤ j) :
    scale n ^ i ≤ scale n ^ j := pow_le_pow_right₀ (scale_ge hn) h

theorem power_lower (hn : 0 < n) {i : ℕ} (h : 1 ≤ i) :
    scale n ≤ scale n ^ i := by simpa using power_le hn h

theorem formula_small (hn : 0 < n) (K C T : ℝ) :
    T * small n K C * cut n ^ 2 = 4 * T * K * C / scale n ^ 21 := by
  have hp := scale_pos hn
  rw [square_cut, small]
  field_simp

theorem weights (hK : 1 ≤ K) (hC : 1 ≤ C) (hT : 1 ≤ T) :
    0 < factor K C T ∧ 4 * K * C ≤ factor K C T ∧ 2 * K ≤ 4 * K * C := by
  have hl : 4 * K * C ≤ 4 * T * K * C := by
    conv_lhs => rw [← mul_one (4 : ℝ)]
    gcongr
  unfold factor
  exact ⟨by positivity,by linarith,by nlinarith⟩

theorem widths (hK : 1 ≤ K) (hC : 1 ≤ C) (hT : 1 ≤ T) (hn : 0 < n)
    (h₁ : K ≤ scale n) (h₂ : 8 * factor K C T ≤ scale n) :
    Widths n K C T := by
  have hp := scale_pos hn
  have hq := scale_ge hn
  have hs : 1 ≤ size n := one_le_pow₀ hq
  have hc : 1 ≤ cut n := one_le_pow₀ hq
  have hw := weights hK hC hT
  have hm : K * size n * cut n / Real.sqrt n ≤ 1 := by
    rw [← scale_sqrt,div_le_iff₀ (by positivity),one_mul]
    calc
      _ ≤ scale n * size n * cut n := by gcongr
      _ = scale n ^ 12 := by unfold size cut; ring
      _ ≤ _ := power_le hn (by decide)
  refine ⟨hn,hK,hC,hT,hs,hc,?_,?_,hm.trans (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← scale_full n]
    unfold size cut
    exact (show (scale n ^ 7) ^ 2 * (scale n ^ 4) ^ 2 = scale n ^ 22 by ring).le.trans
      (power_le hn (by decide))
  · apply le_trans _ (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)),one_mul,← scale_full n]
    calc
      _ ≤ scale n * size n ^ 3 * cut n := by gcongr
      _ = scale n ^ 20 := by unfold size cut; ring
      _ ≤ _ := power_le hn (by decide)
  · unfold small
    positivity
  · rw [small,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hw.2.1,power_lower hn (show 1 ≤ 35 by decide)]
  · rw [formula_small hn,div_le_iff₀ (by positivity),one_mul]
    have h := power_lower hn (show 1 ≤ 21 by decide)
    unfold factor at h₂
    linarith
  · rw [← scale_sqrt,small,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = K * C * scale n ^ 80 := by unfold size cut; ring
      _ ≤ _ := by linarith [show 0 ≤ K * C * scale n ^ 80 by positivity]
  · rw [← scale_sqrt,small,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = 4 * K * C * scale n ^ 61 := by unfold size cut; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (power_le hn (by decide)) (by positivity)
  · rw [← scale_sqrt,small,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = 2 * K * scale n ^ 46 := by unfold size cut; ring
      _ ≤ _ := mul_le_mul hw.2.2 (power_le hn (by decide)) (by positivity) (by positivity)
  · rw [allowance,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [power_lower hn (show 1 ≤ 21 by decide)]
  · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hn')

end
end BlockLaws.Resolution
