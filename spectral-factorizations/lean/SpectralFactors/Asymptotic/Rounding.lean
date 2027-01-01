module

public import SpectralFactors.Asymptotic.Skeleton

@[expose] public section

/-! The ceiling lies between the two powers needed by the two graph regimes. -/

namespace SpectralFactors.Asymptotic

open Finset Real
open scoped Classical

noncomputable section

open Filter

variable {a b : ℝ} {d : ℕ}

lemma ceil_power (hp : (0:ℝ) < d) (hx : 1000000 ≤ (d:ℝ)^a) :
    (⌈(d:ℝ)^a⌉₊:ℝ) ≤ (d:ℝ)^(2*a) := by
  rw [two_mul,Real.rpow_add hp]
  apply (Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hp a).le).le.trans
  have hh := mul_le_mul_of_nonneg_right
    (by linarith only [hx] : 2 ≤ (d:ℝ)^a) (Real.rpow_pos_of_pos hp a).le
  linarith only [hh,hx]

lemma rounded (hd : 1 ≤ d) (ha : 0 < a) (ha' : a ≤ 1/100000) (hab : 2*a ≤ b)
    (hx : 1000000 ≤ (d:ℝ)^a) (ht : Budget.time d ≤ (d:ℝ)^(a/2)) :
    Window d a b := by
  let R := ⌈(d:ℝ)^a⌉₊
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le h₁
  have hy : (d:ℝ)^a ≤ R := Nat.le_ceil _
  have hz : (R:ℝ) ≤ (d:ℝ)^(2*a) := ceil_power hp hx
  have hb : (R:ℝ) ≤ (d:ℝ)^b :=
    hz.trans (Real.rpow_le_rpow_of_exponent_le h₁ hab)
  have hc : (R:ℝ)^40000 ≤ d := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg R) hz 40000).trans
    rw [← Real.rpow_mul_natCast hp.le]
    apply le_trans _ (Real.rpow_one (d:ℝ)).le
    apply Real.rpow_le_rpow_of_exponent_le h₁
    push_cast
    linarith only [ha']
  have hu : Scale.unit R ≤ (d:ℝ)^(-a) := by
    rw [Real.rpow_neg hp.le,← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp a) hy
  have hR : 0 < (R:ℝ) := (Real.rpow_pos_of_pos hp a).trans_le hy
  have hl : (d:ℝ)^(-b) ≤ Scale.unit R := by
    rw [Real.rpow_neg hp.le,← one_div]
    exact one_div_le_one_div_of_le hR hb
  have htime := ht.trans ((Real.rpow_le_rpow_of_exponent_le h₁
    (half_le_self ha.le)).trans hy)
  refine ⟨hd,⟨hx.trans hy,hc,htime⟩,hl,hu,?_⟩
  have h₀ : 0 ≤ Budget.time d := zero_le_one.trans (Budget.time_ge hd)
  calc
    _ = Scale.unit R * Budget.time d := by unfold Budget.time R; ring
    _ ≤ (d:ℝ)^(-a)*(d:ℝ)^(a/2) := mul_le_mul hu ht h₀ (Real.rpow_pos_of_pos hp _).le
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

theorem threshold : Threshold := by
  intro a b ha ha' hb
  have ht := (tendsto_rpow_atTop (show 0 < a/2/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1
    (ht.eventually (eventually_ge_atTop (max 1000000 (200/(a/2)))))
  refine ⟨max 1 d₀,?_⟩
  intro d hd
  have hd' := (le_max_left _ _).trans hd
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hy : max 1000000 (200/(a/2)) ≤ (d:ℝ)^(a/2/2) :=
    hd₀ d ((le_max_right _ _).trans hd)
  have hh := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [ha] : a/2/2 ≤ a)
  exact rounded hd' ha ha' hb ((le_max_left _ _).trans (hy.trans hh))
    (Far.clock_growth h₁ (by positivity) (by linarith only [ha']) ((le_max_right _ _).trans hy))
end

end SpectralFactors.Asymptotic
