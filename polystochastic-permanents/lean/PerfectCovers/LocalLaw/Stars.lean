module

public import PerfectCovers.LocalLaw.Average

@[expose] public section

/-! An estimate in terms of the number of defects in a single star. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

theorem single_star (h : Input L U (frequency a χ) C t) (w : Coord n)
    {i : Fin 3} (hne : w.1 ≠ i) :
    ‖∑ p ∈ cells L w, productAt L (frequency a χ) p * row L (error U (frequency a χ)) i p‖ ≤
      C + 2*C*√(badStar L a w).card := by
  let v := frequency a χ
  let e := error U v
  let S := cells L w
  have hc : 0 ≤ C := by linarith [h.cap]
  have hs : ‖∑ p ∈ S, diff L v p * row L e i p‖ ≤ 2*C*√(badStar L a w).card := by
    refine (norm_sum_le _ _).trans ?_
    have he := cs S (fun p => ‖diff L v p‖) (fun p => ‖row L e i p‖)
      (diff_l2 L a χ S) (star_squares h w hne)
    rw [sqrt_mul (by norm_num),show √4 = 2 by norm_num] at he
    simp only [norm_mul]
    exact he.trans ((mul_le_mul_of_nonneg_left (sqrt_cap h.cap) (by positivity)).trans_eq
      (by unfold S; rw [badStar]; ring))
  have he : ∑ p ∈ S, productAt L v p * row L e i p =
      (∑ p ∈ S, row L e i p) + ∑ p ∈ S, diff L v p * row L e i p := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold diff
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (star_bias h w hne) hs)

theorem double_star (h : Input L U v C t) (w : Coord n)
    {i j : Fin 3} (hi : w.1 ≠ i) (hj : w.1 ≠ j) :
    ‖∑ p ∈ cells L w, productAt L v p * (row L (error U v) i p * row L (error U v) j p)‖ ≤
      C := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,unit_product L h.circle,one_mul]
  have hc : 0 ≤ C := by linarith [h.cap]
  exact (cs _ _ _ (star_squares h w hi) (star_squares h w hj)).trans_eq (Real.mul_self_sqrt hc)

theorem star_sum (hL : IsLatin L) (hn : 0 < n) (v : Point n) (w : Coord n) :
    (n:ℂ)*(1+star L v w) = ∑ p ∈ cells L w, productAt L v p := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [star,mul_add,mul_one,mul_div_cancel₀ _ hn']
  simp [diff,sum_sub_distrib,card_cells hL]

theorem star_drift (h : Input L U (frequency a χ) C t) (w : Coord n) :
    (n:ℝ)*‖main U (frequency a χ) t * (1+ratio U (frequency a χ) w) -
      (1+star L (frequency a χ) w)‖ ≤ 3*C+4*C*√(badStar L a w).card := by
  let v := frequency a χ
  let e := error U v
  let i := w.1+1
  let j := w.1+2
  have hi : w.1 ≠ i := by unfold i; generalize w.1 = k; fin_cases k <;> decide
  have hj : w.1 ≠ j := by unfold j; generalize w.1 = k; fin_cases k <;> decide
  let f := fun (k : Fin 3) => ∑ p ∈ cells L w, productAt L v p * row L e k p
  let g := ∑ p ∈ cells L w, productAt L v p * (row L e i p * row L e j p)
  have he : (n:ℂ)*(main U v t*(1+ratio U v w)-(1+star L v w)) = g - (f i+f j) := by
    rw [mul_sub,← mul_assoc,← h.equation w.1 w.2,star_sum h.latin h.peak.size]
    unfold g f
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold e i j v
    ring
  have hf := (norm_sub_le g (f i+f j)).trans (add_le_add (double_star h w hi hj)
    ((norm_add_le _ _).trans (add_le_add (single_star h w hi) (single_star h w hj))))
  rw [← he,norm_mul,Complex.norm_natCast] at hf
  exact hf.trans_eq (by ring)

end Local

end

end PerfectCovers
