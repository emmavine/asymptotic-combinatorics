module

public import PerfectCovers.LocalLaw.Norms

@[expose] public section

/-! Degree sums and the absolute variation of the finite factors. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

theorem bad_degree (L : Square n) (a : Coord n → G) :
    ∑ w, ((badStar L a w).card:ℝ) = 3*(badCells L a).card := by
  let f := fun p => if defect L a p ≠ 0 then (1:ℝ) else 0
  have he (v) : ((badStar L a v).card:ℝ) = ∑ p ∈ cells L v, f p := by
    unfold f
    rw [← sum_filter]
    simp [badStar]
  have hs : ∑ p, f p = ((badCells L a).card:ℝ) := by
    unfold f
    rw [← sum_filter]
    simp [badCells]
  rw [Fintype.sum_prod_type]
  simp only [he,sum_part,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem bad_le (hL : IsLatin L) (a : Coord n → G) (w : Coord n) :
    ((badStar L a w).card:ℝ) ≤ n := by
  have he : (badStar L a w).card ≤ (cells L w).card := card_filter_le _ _
  exact_mod_cast he.trans_eq (card_cells hL w)

theorem star_le (hn : 0 < n) (L : Square n) (a : Coord n → G) (χ : AddChar G ℂ) (w : Coord n) :
    (n:ℝ) * ‖star L (frequency a χ) w‖ ≤ 2*(badStar L a w).card := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Complex.norm_natCast,← norm_mul,star,mul_div_cancel₀ _ hp]
  exact (norm_sum_le _ _).trans (diff_l1 L a χ _)

theorem star_l1 (hn : 0 < n) (χ : AddChar G ℂ) (hb : ((badCells L a).card:ℝ) ≤ C*n) :
    ∑ w, ‖star L (frequency a χ) w‖ ≤ 6*C := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : 0 < (n:ℝ))
  rw [mul_sum]
  refine (sum_le_sum (fun w _ => star_le hn L a χ w)).trans ?_
  rw [← mul_sum,bad_degree]
  linarith

theorem cell_l1 (hn : 0 < n) (χ : AddChar G ℂ) (hb : ((badCells L a).card:ℝ) ≤ C*n)
    (S : Finset (Cell n)) :
    ∑ p ∈ S, ‖diff L (frequency a χ) p / (n:ℂ)‖ ≤ 2*C := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans ?_
  simp only [norm_div,Complex.norm_natCast,← sum_div]
  rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))]
  exact (diff_l1 L a χ univ).trans ((mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Local

end

end PerfectCovers
