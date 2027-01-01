module

public import SpectralFactors.Flow.Weight

@[expose] public section

/-! Absorb the signed discrepancy on the smaller side of each cut. -/

namespace SpectralFactors.Flow

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {J : Edges V} {U A S : Finset V} {g : V → ℤ} {z β b : ℝ}

lemma discrepancy (he : Expands J U b) (hβ : 0 ≤ β) {f : V → ℝ}
    (ht : ∑ x ∈ U, f x = 0) (hf : ∀ x ∈ U, |f x| ≤ β * b) (hs : S ⊆ U) :
    |∑ x ∈ S, f x| ≤ β * (cut J S).card := by
  have bound (T : Finset V) (hT : T ⊆ U) :
      |∑ x ∈ T, f x| ≤ β * (b * T.card) := by
    calc
      _ ≤ ∑ x ∈ T, |f x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ T, β * b := sum_le_sum fun x hx => hf x (hT hx)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  apply le_trans _ (mul_le_mul_of_nonneg_left (he S hs) hβ)
  rcases le_total S.card (U \ S).card with h | h
  · rw [min_eq_left h]
    exact bound S hs
  rw [min_eq_right h]
  have hsum : ∑ x ∈ U \ S, f x = -(∑ x ∈ S, f x) := by
    rw [eq_neg_iff_add_eq_zero,sum_sdiff hs,ht]
  rw [← abs_neg,← hsum]
  exact bound _ sdiff_subset

lemma demand_error (J : Edges V) (A : Finset V) (g : V → ℤ) (z : ℝ) (x : V) :
    |(demand J A g x : ℝ) - rate J A z x| = |(g x : ℝ) - z * deg J x| := by
  by_cases h : x ∈ A
  · simp [demand,rate,weight,h,mul_comm]
  simp only [demand,rate,weight,if_neg h,Int.cast_sub,Int.cast_natCast]
  rw [← abs_neg ((g x : ℝ) - z * deg J x)]
  congr 1
  ring

theorem capacity : CapacityBound := by
  intro V J U A g z β b hs hu hA he _ hβ h₁ h₂ hsum herr
  have ht := demand_total hs hu hA hsum
  refine ⟨ht,?_⟩
  intro S hS
  have h₀ : ∑ x ∈ U, ((demand J A g x : ℝ) - rate J A z x) = 0 := by
    rw [sum_sub_distrib,← Int.cast_sum,ht,Int.cast_natCast,rate_total hs hu hA,sub_self]
  have h := discrepancy he hβ h₀ (fun x hx => by rw [demand_error]; exact herr x hx) hS
  rw [sum_sub_distrib,← Int.cast_sum] at h
  have hk : (((induced J S).card : ℤ) : ℝ) ≤ ((∑ x ∈ S, demand J A g x : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    linarith only [(abs_le.mp h).1,rate_slack hs hA hβ h₁ h₂ S]
  exact_mod_cast hk
end

end SpectralFactors.Flow
