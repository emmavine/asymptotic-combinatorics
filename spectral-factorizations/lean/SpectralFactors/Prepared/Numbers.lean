module

public import SpectralFactors.Scale.Variance
public import SpectralFactors.Heavy.Total

@[expose] public section

/-! Checking all variances at the chosen scales. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse Scale

namespace Prepared

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {R d k : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {x y : V} {P : FinProd} {G H : Edges V} {e : Finset V}
variable {w : V → V → X → X → ℝ} {l h D N : ℝ}

variable (z : Large R d)
include z

lemma price : (R:ℝ)^300*(4*tile R) ≤ (R:ℝ)^900 := by
  rw [tile_cast,mul_left_comm,← pow_add]
  exact z.scale (by norm_num) (by decide)

lemma volume (hn : (R:ℝ)^900 ≤ N) :
    8*Spread.clock d N*weight R^2*(4*tile R)*N ≤ (tolerance R*N)^2 := by
  refine z.cost (by positivity) ((price z).trans hn) ?_
  have hh : (1:ℝ) ≤ d := by exact_mod_cast z.large
  exact z.tile_fit.trans (le_self_pow₀ hh (by decide))

lemma pool (hn : peak R * D ≤ N) (hd : D ≤ d) (hp : 0 ≤ D) :
    8*Spread.clock d N*weight R^2*(4*tile R*D)*N ≤ (tolerance R*N)^2 := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast z.large
  apply z.cost (by positivity)
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (price z) hp).trans hn
  · exact (mul_le_mul z.tile_fit hd hp (by positivity)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hh (by decide))

lemma sparse_pool (hn : 0 ≤ N) :
    8*Spread.clock d N*weight R^2*(4*tile R*min (d:ℝ) (N / peak R))*N ≤
      (tolerance R*N)^2 := by
  have hp := z.peak_pos
  refine pool z ?_ (min_le_left _ _) (by positivity)
  rw [mul_comm (peak R)]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

lemma local_variance :
    8*time d*weight R^2*(4*tile R)*d ≤ (tolerance R*d)^2 :=
  z.local_cost (by positivity) ((price z).trans (z.degree (by decide)))

lemma line_variance (hi : Fintype.card I = Scale.rows R) :
    8*time d*weight R^2*Fintype.card I ≤ (tolerance R*Fintype.card I)^2 := by
  rw [hi,rows_cast]
  have hh := z.local_cost (F:=1) (by norm_num)
    (N:=(R:ℝ)^320) (by rw [mul_one]; exact z.monotone (by decide))
  simpa only [mul_one] using hh

lemma mean_error (hn : 0 ≤ N) :
    tolerance R*N + (192*slack R*weight R)*N ≤ precision R*N := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right z.noise hn

lemma mean_error_one (hn : 0 ≤ N) :
    tolerance R*N + (48*slack R*weight R)*N ≤ precision R*N := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right z.noise_one hn

end Prepared

end

end SpectralFactors
