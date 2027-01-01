module

public import PlexMaximum.Recovery.Split

@[expose] public section

/-! Removing repeated cells without a positivity assumption on the stationary sum. -/

namespace PlexMaximum.Recovery

open LatinPlexes LatinPlexes.Tensor
open scoped Classical

noncomputable section

variable {r : ℕ}

theorem power_of_copy (hr : 1 ≤ r) (hf : CopyFormula r) : PowerFormula r := by
  obtain ⟨ε₀,h₀,H⟩ := hf
  refine ⟨ε₀,h₀,fun ε he hε ξ hξ => ?_⟩
  let c := correction r
  let k := Real.exp (beta r)
  have hc : 0 < c := Upper.correction_pos r
  have hk : 0 < k := Real.exp_pos _
  let θ := ξ*c/(k+1+c)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ*(k+1+c) ≤ ξ*c := (div_mul_cancel₀ _ (by positivity : k+1+c ≠ 0)).le
  let σ : ℝ := min (1/2) (ξ/4)
  have hs : 0 < σ := by unfold σ; positivity
  obtain ⟨δ,hd,M,hM⟩ := Assembly.reduce Mean.transfer unweight hr 0 hs
  obtain ⟨K,hK,hu⟩ := universal_upper r hr 1 zero_lt_one
  let η := min (k*θ) (min θ (δ*θ))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN,hf⟩ := H ε he hε _ hη
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/θ)
  refine ⟨max N (max K (max M J)), hN.trans (le_max_left _ _),fun n h L hL => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₄
  have hn := hN.trans h₁
  have hn' : 0 ≤ (n:ℝ) := by positivity
  obtain ⟨hA,hB⟩ := hf n h₁ L hL
  refine ⟨hA,fun A ha => ?_⟩
  let a := (mass r L A).re
  have hh : AdditiveTest L r a (η*n) := hB A ha
  have hp := scale_pos hn hr
  rcases le_or_gt a (θ*n) with hl | hl
  · have h₇ : η ≤ k*θ := min_le_left _ _
    have h₈ : η ≤ min θ (δ*θ) := min_le_right _ _
    refine small_case hc hk hn' (by positivity) (at_zero hn hr hL hh)
      ?_ (mul_le_mul_of_nonneg_right (h₈.trans (min_le_left _ _)) hn') ht' hl
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₇ hn'
  · have ho : 1 ≤ a := by
      have hh' : 1/θ ≤ (n:ℝ) := hJ.le.trans (Nat.cast_le.mpr h₆)
      rw [mul_comm] at hl
      exact ((div_le_iff₀ ht).mp hh').trans hl.le
    have hu' : (full L r:ℝ) / fullScale n r ≤ 2*n := by
      apply (div_le_iff₀ hp).mpr
      simpa only [one_add_one_eq_two] using hu n h₃ L hL
    have hp' : 0 < a := zero_lt_one.trans_le ho
    have hv : η*n ≤ δ*a := by
      have hη' : η ≤ δ*θ := (min_le_right _ _).trans (min_le_right _ _)
      refine (mul_le_mul_of_nonneg_right hη' hn').trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hl.le hd.le
    have hm := hM n h₅ hn L hL a ho (relative_test hp' hv hh)
    exact large_case hu' hn' hp' (min_le_left _ _) (min_le_right _ _) (norm_ratio hn hr hm)

end

end PlexMaximum.Recovery
