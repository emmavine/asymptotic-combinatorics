module

public import ArrayPermanents.Triples.Transfer
public import ArrayPermanents.Law.Basic
public import NearTransversals.LatinEstimates

@[expose] public section

/-! The weighted estimate for three parts, including the last partial size. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 raw weightedMain kappa latinFactor)

theorem normalized_three {n : ℕ} (a : Array3 n) (k : ℕ) :
    normalized (raw a) k = NearTransversals.permanent a k / latinFactor n k := by
  rw [normalized, raw_permanent, latinFactor, NearTransversals.falling, div_div_eq_mul_div]
  ring

theorem partial_three : PartialThree := by
  obtain ⟨C,hC,N,hN,h⟩ := NearTransversals.weighted_all_sizes
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn w hw k hk
  let a := uncurry3 w
  have hw' : Polystochastic (raw a) := by simpa [a] using hw
  have ht := h n hn a (raw_valid.mp hw') k hk trivial
  have hp := NearTransversals.latinFactor_pos hk
  unfold NearTransversals.RelativeEstimate weightedMain at ht
  have hq : 0 ≤ kappa a := by rw [← raw_density]; exact hw'.density_nonneg
  have hE : Real.exp (-(kappa a * (k:ℝ)^2) / (2 * (n:ℝ)^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  rw [← raw_uncurry3 w,normalized_three,raw_density]
  change |NearTransversals.permanent a k / latinFactor n k -
    Real.exp (-(kappa a * (k:ℝ)^2) / (2 * (n:ℝ)^2))| ≤ _
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le hE)
    (by positivity))

end

end ArrayPermanents
