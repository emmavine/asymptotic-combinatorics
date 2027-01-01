module

public import SpectralFactors.Far.Skeleton
public import SpectralFactors.Far.Powers

@[expose] public section

/-! The threshold is uniform in the number of vertices. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

open Filter

lemma clock_growth {d : ℕ} {b : ℝ} (hd : 1 ≤ (d:ℝ)) (hb : 0 < b) (hb' : b ≤ 1)
    (hy : 200/b ≤ (d:ℝ)^(b/2)) : Budget.time d ≤ (d:ℝ)^b := by
  have hp := zero_lt_one.trans_le hd
  have hq := Real.rpow_pos_of_pos hp (b/2)
  have he : ((d:ℝ)^(b/2))^2 = (d:ℝ)^b := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have h₁ := Real.log_le_log (Budget.base_pos d)
    (show Budget.base d ≤ 2*d by unfold Budget.base; linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos hq
  rw [Real.log_rpow hp] at h₂
  rw [div_le_iff₀ hb] at hy
  rw [← he,Budget.time]
  apply le_of_mul_le_mul_left _ hb
  have h₃ : log (Budget.base d) ≤ 1+log d :=
    by linarith only [h₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left h₃ hb.le,h₂,hb',mul_le_mul_of_nonneg_left hy hq.le]

theorem threshold : Threshold := by
  intro a c ha hc
  let b := min (1/20000) (min (a/8) (c/1200))
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b ≤ 1/20000 := min_le_left _ _
  have h₂ : b ≤ a/8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : b ≤ c/1200 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,hb,?_⟩
  intro s₀
  have ht := (tendsto_rpow_atTop (show 0 < b/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1
    (ht.eventually (eventually_ge_atTop (max 100000 (max (s₀:ℝ) (200/b)))))
  refine ⟨max 1 d₀,?_⟩
  intro d hd
  have hp : (1:ℝ) ≤ d := by exact_mod_cast (le_max_left _ _).trans hd
  have hq : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hy : max 100000 (max (s₀:ℝ) (200/b)) ≤ (d:ℝ)^(b/2) :=
    hd₀ d ((le_max_right _ _).trans hd)
  have hx := hy.trans (Real.rpow_le_rpow_of_exponent_le hp (half_le_self hb.le))
  refine ⟨⟨(le_max_left _ _).trans hx,?_,clock_growth hp hb (by linarith only [h₁])
    ((le_max_right _ _).trans ((le_max_right _ _).trans hy)),?_⟩,
    (le_max_left _ _).trans ((le_max_right _ _).trans hx),?_⟩
  · rw [← Real.rpow_mul_natCast hq]
    apply le_trans _ (Real.rpow_one (d:ℝ)).le
    apply Real.rpow_le_rpow_of_exponent_le hp
    push_cast
    linarith only [h₁]
  · rw [Real.rpow_neg hq,← one_div,← Real.rpow_mul_natCast hq]
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hp) _)
    apply Real.rpow_le_rpow_of_exponent_le hp
    push_cast
    linarith only [h₃]
  rw [← Real.rpow_mul_natCast hq]
  apply Real.rpow_le_rpow_of_exponent_le hp
  push_cast
  linarith only [h₂]

theorem residual : Residual := by
  intro d D s x v a b q ha he
  have hx := b.pos
  have hh := he.trans (Real.rpow_le_rpow (Nat.cast_nonneg d) q.lower ha.le)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg s),mul_comm _ a,
    Real.rpow_mul_natCast (Nat.cast_nonneg s)] at hh
  have hu : x^4 ≤ (s:ℝ)^a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul]
    exact hh
  rw [Real.rpow_neg (Nat.cast_nonneg s),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hu) (by norm_num)
end

end SpectralFactors.Far
