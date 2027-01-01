module

public import SpectralFactors.Spectrum.Ordered

@[expose] public section

/-! Passing from the second eigenvalue to the Rayleigh inequality. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Matrix

namespace Spectrum

variable {V : Type} [Fintype V] {G : Edges V} {d : ℕ} {u : ℝ}

/-- A bound on the ordered eigenvalue implies the upper Rayleigh inequality. -/
theorem rayleigh [Nonempty V] (hg : Simple G) (hr : Regular G d)
    (hd : 0 < d) (hu : 0 < u) (hs : SecondGap G d u) : UpperGap G d u := by
  obtain ⟨h,hn,hb⟩ := hs
  have ht : (1-u)*(d:ℝ) < d := by
    have hh : 0 < (d:ℝ) := by exact_mod_cast hd
    nlinarith only [mul_pos hu hh]
  intro f hf
  have hh : ∑ x, f x ^ 2 = f ⬝ᵥ f := by simp only [dotProduct,sq]
  rw [← energy,hh,← parseval h f (adjacency G *ᵥ f),← parseval h f f,mul_sum]
  apply sum_le_sum
  intro i _
  rw [coefficient h,mul_left_comm]
  by_cases hi : h.eigenvalues i ≤ (1-u)*d
  · exact mul_le_mul_of_nonneg_right hi (mul_self_nonneg _)
  · rw [top_zero h hg hr hb ht i (lt_of_not_ge hi) f hf]
    simp

end Spectrum

end

end SpectralFactors
