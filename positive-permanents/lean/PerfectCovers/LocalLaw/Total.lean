module

public import PerfectCovers.LocalLaw.Scale
public import PerfectCovers.LocalLaw.Overlap

@[expose] public section

/-! The exponential parameters of the two ordinary products are close. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

variable {B : ℕ} {η : ℝ} {E : Finset (Coord n)} {r : ℂ} {z : Point n}

theorem split_sum (E : Finset (Coord n)) (v : Point n) (hL : IsLatin L) (hv : flat v)
    (hn : 0 < n) :
    ‖(∑ p, diff L v p)/(n:ℂ) - (∑ w ∈ E, star L v w) -
      ∑ p ∈ ordinary L E, diff L v p/(n:ℂ)‖ ≤ 2*(E.card:ℝ)^2/√n := by
  simp only [star,← sum_div,← sub_div]
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div₀ (by positivity) (Local.overlap_bound hL (diff L v) (diff_bound L hv) E)
    (by positivity) (inv_order hn).2

theorem small_sum (s : Scale n B C η) (hL : IsLatin L) (he : E.card ≤ B)
    (h : Estimates L (frequency a χ) a r z C) :
    ‖(n:ℂ)*(r-1) + (∑ w ∈ Eᶜ, z w) -
      ∑ p ∈ ordinary L E, diff L (frequency a χ) p / (n:ℂ)‖ ≤ η := by
  let v := frequency a χ
  let x := (∑ p, diff L v p)/(n:ℂ)
  let d := ∑ w ∈ E, star L v w
  let y := ∑ p ∈ ordinary L E, diff L v p/(n:ℂ)
  have he' : (E.card:ℝ) ≤ B := by exact_mod_cast he
  have hh : ‖x - d - y‖ ≤ η/3 := by
    refine (split_sum E v hL (frequency_flat a χ) s.hn).trans ?_
    exact le_trans (by gcongr) s.multiple
  have ht : ‖(n:ℂ)*(r-1)-x‖ ≤ η/3 := by
    refine h.avg.trans (le_trans ?_ s.scalar)
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (sqrt_nonneg _)
  have hg : ‖(∑ w ∈ E, z w)-d‖ ≤ η/3 := by
    unfold d
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans (s.star_errors hL he h)
  have hz : (∑ w ∈ Eᶜ, z w) = -(∑ w ∈ E, z w) :=
    eq_neg_of_add_eq_zero_left ((sum_compl_add_sum E z).trans h.zero)
  change ‖(n:ℂ)*(r-1) + (∑ w ∈ Eᶜ, z w) - y‖ ≤ η
  rw [hz,show (n:ℂ)*(r-1) + -(∑ w ∈ E, z w) - y =
    ((n:ℂ)*(r-1)-x) - ((∑ w ∈ E, z w)-d) + (x-d-y) by ring]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ht hg)) hh).trans_eq (by ring))

end Local

end

end PerfectCovers
