module

public import PerfectCovers.Binary.Skeleton

@[expose] public section

/-! A uniform asymptotic formula for the binary modification. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ}

theorem normalized_error {x E δ p : ℝ} {S : ℂ} (hδ : 0 < δ)
    (hel : 1/2 ≤ E) (heu : E ≤ 1)
    (hx : ‖(x:ℂ) - (E:ℂ) * S‖ ≤ δ/4*n) (hs : ‖S - n*(p:ℂ)‖ ≤ δ/4*n) :
    |x - E * (n*p)| ≤ δ * E * n := by
  have hp : 0 ≤ E := by linarith
  have he : ‖(E:ℂ) * S - E * (n*(p:ℂ))‖ ≤ δ/4*n := by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) heu).trans hs
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((E:ℂ) * S) _).trans ((add_le_add hx he).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

theorem restore_factor {δ p x : ℝ} (hn : 0 < n)
    (h : |x / latinFactor n n - Real.exp (-(1:ℝ)/2) * (n*p)| ≤
      δ * Real.exp (-(1:ℝ)/2) * n) :
    |x - p * latinTop n| ≤ δ * latinTop n := by
  have hfac := Nat.factorial_pos n
  have hp : 0 < latinFactor n n := by
    unfold latinFactor NearTransversals.falling
    rw [Nat.descFactorial_self]
    positivity
  have hh := mul_le_mul_of_nonneg_right h (abs_nonneg (latinFactor n n))
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne',abs_of_pos hp] at hh
  rw [latinTop,show p * (n * Real.exp (-(1:ℝ)/2) * latinFactor n n) =
    Real.exp (-(1:ℝ)/2) * (n*p) * latinFactor n n by ring]
  exact hh.trans_eq (by ring)

theorem approximation_of_sum (hl : LatinLaw) (hc : SumBound)
    (hf : FullFormula) (hd : FineSeparation) : Approximation := by
  obtain ⟨ε₁,h₁,hf⟩ := hf
  obtain ⟨ε₂,h₂,hd⟩ := hd
  intro δ hδ
  let ε := min (min ε₁ ε₂) (min (1/2) (δ/64))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : ε ≤ δ/64 := (min_le_right _ _).trans (min_le_right _ _)
  have he₄ : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨N,hN,h⟩ := hf ε he he₁ (δ/4) (by positivity)
  refine ⟨ε,he,N,hN,?_⟩
  intro n hn q ho a S hS
  have hn' : 0 < n := hN.trans hn
  obtain ⟨⟨B,hB⟩,hF⟩ := h n hn _ (hl n q a S)
  have hs := (hd ε he he₂ n hn').1 _ (graph_polystochastic (hl n q a S))
  have hh := hc n hn' q ho a S ε he he₄ hS B hB (hs.2.1 B hB)
  have hle : 16*ε*n ≤ δ/4*n := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact restore_factor hn' (normalized_error hδ
    (by linarith [Real.add_one_le_exp (-(1:ℝ)/2)])
    (Real.exp_le_one_iff.mpr (by norm_num)) (hF B hB) (hh.trans hle))

end

end PerfectCovers.Binary
