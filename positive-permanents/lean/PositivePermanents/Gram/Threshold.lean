module

public import PositivePermanents.Skeleton

@[expose] public section

/-! Choosing a small fixed fraction of the order. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

namespace Gram

variable {d n : ℕ} {w v : Weights d n} {u : Point d n} {A : Finset (Point d n)}
  {F D α t : ℝ} {Q : ℕ}

open Filter Topology

def slack (d : ℕ) (α t : ℝ) : ℝ :=
  1 - ((1/(1-t))^d-1+t)/α

theorem choose_level (hd : 0 < d) (hα : 0 < α) (hD : D < Q+1) (F : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < slack d α t ∧
      D < (Q+1)*(slack d α t ^ 2 - D*(F*t)^d) := by
  have hc : ContinuousAt (slack d α) 0 := by
    unfold slack
    fun_prop (disch := norm_num)
  have he : ContinuousAt (fun t => (Q+1)*(slack d α t ^ 2 - D*(F*t)^d)) 0 := by
    fun_prop
  have hu : 0 < slack d α 0 := by simp [slack]
  have hv : D < (Q+1)*(slack d α 0 ^ 2 - D*(F*0)^d) := by
    simpa [slack,zero_pow hd.ne'] using hD
  have hg : ∀ᶠ t : ℝ in 𝓝 0, t < 1 ∧ 0 < slack d α t ∧
      D < (Q+1)*(slack d α t ^ 2 - D*(F*t)^d) :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ t : ℝ in 𝓝 0, t < 1).and
      ((hc.eventually (lt_mem_nhds hu)).and (he.eventually (lt_mem_nhds hv)))
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 := self_mem_nhdsWithin
  exact (hi.and (hg.filter_mono nhdsWithin_le_nhds)).exists

theorem card_bound {b k s y : ℝ} (hb : 0 < b) (hD : 0 < D)
    (hy : D < (Q+1)*(s^2-D*y))
    (hk : (k*(b*s))^2 ≤ D*b^2*(k+k^2*y)) : k < Q+1 := by
  by_contra! h
  have hp : (0:ℝ) < k := lt_of_lt_of_le (by positivity) h
  have ha : 0 < s^2-D*y := pos_of_mul_pos_right (hD.trans hy) (by positivity)
  have he := hy.trans_le (mul_le_mul_of_nonneg_right h ha.le)
  have hw := mul_lt_mul_of_pos_left he (by positivity : 0 < k*b^2)
  linarith only [hk,hw]

end Gram

end

end PositivePermanents
