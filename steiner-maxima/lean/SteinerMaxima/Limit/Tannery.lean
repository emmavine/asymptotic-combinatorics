module

public import SteinerMaxima.Limit.Product
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! Passing to the series without taking a limit of the leading phase. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

theorem signal_sum (hd : 3 ≤ d) (hd' : d ≤ 4) :
    HasSum (signal d) (Series.factor d:ℂ) := by
  refine (Complex.hasSum_ofReal.mpr (Series.factor_sum hd hd')).congr_fun ?_
  intro j
  rw [Complex.ofReal_mul]
  rfl

def bound (d j : ℕ) := big * (1/2)^j + ‖signal d j‖*2^8

lemma bound_sum (hd : 3 ≤ d) (hd' : d ≤ 4) :
    Summable (bound d) :=
  (geom.summable.mul_left big).add ((signal_sum hd hd').summable.norm.mul_right (2^8))

lemma under (p : Sample d α K) (j : ℕ) : ‖gap p j‖ ≤ bound d j := by
  refine (norm_sub_le _ _).trans (add_le_add (sample_term p j) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (sample_scale p) (norm_nonneg _)

def difference (p : Sample d α K) :=
  total p.u p.t p.τ p.H p.k ⌊α*p.size⌋₊ - (Series.factor d:ℂ) * scale p.u p.τ p.H p.k

theorem limit_sum (hd : 3 ≤ d) (hd' : d ≤ 4) (ha : 0 < α) (hK : 0 ≤ K) :
    Tendsto difference (far d α K) (𝓝 0) := by
  have he := tendsto_tsum_of_dominated_convergence (𝓕:=far d α K)
    (f:=gap) (g:=fun _ => 0) (bound_sum hd hd') (product ha hK) (Eventually.of_forall under)
  rw [tsum_zero] at he
  refine he.congr' (Eventually.of_forall fun p => ?_)
  exact ((Decay.finite p.u p.t p.τ p.H p.k ⌊α*p.size⌋₊).sub
    ((signal_sum hd hd').mul_right (scale p.u p.τ p.H p.k))).tsum_eq

theorem close_uniform (hd : 3 ≤ d) (hd' : d ≤ 4) (ha : 0 < α) (hK : 0 ≤ K)
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ p : Sample d α K, N ≤ p.size → ‖difference p‖ ≤ e := by
  have hs := Metric.tendsto_nhds.mp (limit_sum hd hd' ha hK) e he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_comap.mp hs)
  exact ⟨N,fun p hp => by simpa using (hN p.size hp p rfl).le⟩

end Limit

end

end SteinerMaxima
