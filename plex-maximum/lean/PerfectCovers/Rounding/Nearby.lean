module

public import PerfectCovers.Rounding.Metric
public import PerfectCovers.Rounding.Faithful
public import PerfectCovers.Groups.Stationary

@[expose] public section

/-! A low-cost flat point has a nearby stationary representative. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

open NearTransversals.Words PerfectCovers.Groups

theorem slack_mean (L : Square n) (w : Point n) :
    slack L w / (n:ℝ)^2 = ∑ v, probability (graph L) v * ‖boxProd w v - 1‖^2 := by
  rw [Stability.graph_mean,slack,Fintype.sum_prod_type]
  simp only [productAt,Fin.prod_univ_three]
  rfl

theorem slack_eq (hn : 0 < n) (hL : IsLatin L) (hw : flat w) :
    slack L w / (n:ℝ)^2 = 2 - 2*(form (graph L) (direction w)).re := by
  have he (v : Box n) :
      probability (graph L) v * ‖boxProd w v - 1‖^2 =
        2*probability (graph L) v - 2*((probability (graph L) v:ℂ)*boxProd w v).re := by
    have hu : ‖boxProd w v‖ = 1 := by
      rw [boxProd,norm_prod]
      exact prod_eq_one fun _ _ => hw _
    rw [Full.sq_diff,hu,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [slack_mean,form_scaled hn,scale_direction hn,cubic,Complex.re_sum]
  simp only [he,sum_sub_distrib,← mul_sum,(graph_polystochastic hL).prob_total hn,mul_one]

theorem high_direction (hn : 0 < n) (hL : IsLatin L) (hR : 0 ≤ R) (hw : faithful L R w) :
    High (graph L) (R/n) (direction w) := by
  refine ⟨unit_direction hn hw.1,?_⟩
  have he := div_le_div_of_nonneg_right hw.2 (sq_nonneg (n:ℝ))
  have hr : R*n/(n:ℝ)^2 = R/n := by field_simp
  rw [slack_eq hn hL hw.1,hr] at he
  exact le_trans (by linarith [show 0 ≤ R/n by positivity]) (Complex.re_le_norm _)

theorem nearby (hn : 0 < n) (hL : IsLatin L)
    (ha : Representatives (graph L) ε AllBlocks A)
    (hs : SeparationFacts (graph L) ε AllBlocks) (hR : 0 < R) (he : R/n ≤ ε)
    (hw : faithful L R w) : ∃ p ∈ A, Rays (100*R) (scaled p) w := by
  have hr : 0 ≤ R/n := by positivity
  have hd := high_direction hn hL hR.le hw
  obtain ⟨u,_,hu,hc⟩ := hs.2.2.2.2 _ hr he _ trivial hd
  obtain ⟨p,hp,heq⟩ := ha.complete _ hu trivial
  have hv := (ha.good _ hp).1.1.1
  refine ⟨p,hp,?_⟩
  rw [← scale_direction hn w,rays_iff hv hd.1]
  intro i
  have ht := distance_triangle hv hu.1.1 hd.1 i
  rw [distance_of_equivalent hv hu.1.1 heq i,zero_add] at ht
  have hb := pow_le_pow_left₀ (distance_nonneg _ _ _) (ht.trans (hc i)) 2
  rw [mul_pow,Real.sq_sqrt hr] at hb
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
  field_simp
  ring

end

end PerfectCovers.Half.Round
