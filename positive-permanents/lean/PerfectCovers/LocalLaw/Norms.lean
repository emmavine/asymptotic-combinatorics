module

public import PerfectCovers.LocalLaw.Factorization

@[expose] public section

/-! Quadratic bounds over cells and over a star. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

theorem unit_product (L : Square n) (hv : flat v) (p : Cell n) : ‖productAt L v p‖ = 1 := by
  have he (i) : ‖v (vertex L p i)‖ = 1 := hv _
  simp [productAt,norm_prod,he]

theorem diff_bound (L : Square n) (hv : flat v) (p : Cell n) : ‖diff L v p‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by rw [unit_product L hv,norm_one]; norm_num)

theorem cs {α : Type*} (S : Finset α) (r s : α → ℝ) {a b : ℝ}
    (hr : ∑ i ∈ S, (r i)^2 ≤ a) (hs : ∑ i ∈ S, (s i)^2 ≤ b) :
    ∑ i ∈ S, r i * s i ≤ √a * √b := by
  have ha := (sum_nonneg (s := S) (f := fun i => (r i)^2) fun _ _ => sq_nonneg _).trans hr
  rw [← sqrt_mul ha]
  exact le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq S r s).trans
    (mul_le_mul hr hs (by positivity) ha))

theorem diff_off {p : Cell n} (hp : defect L a p = 0) :
    diff L (frequency a χ) p = 0 := by
  rw [diff,char_prod,hp,χ.map_zero_eq_one,sub_self]

theorem diff_l1 (L : Square n) (a : Coord n → G) (χ : AddChar G ℂ) (S : Finset (Cell n)) :
    ∑ p ∈ S, ‖diff L (frequency a χ) p‖ ≤ 2*((S.filter fun p => defect L a p ≠ 0).card:ℝ) := by
  calc
    _ ≤ ∑ p ∈ S, if defect L a p ≠ 0 then (2:ℝ) else 0 := by
      refine sum_le_sum fun p _ => ?_
      split
      · exact diff_bound L (frequency_flat a χ) _
      · rename_i h
        rw [diff_off (not_ne_iff.mp h),norm_zero]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem diff_l2 (L : Square n) (a : Coord n → G) (χ : AddChar G ℂ) (S : Finset (Cell n)) :
    ∑ p ∈ S, ‖diff L (frequency a χ) p‖^2 ≤
      4*((S.filter fun p => defect L a p ≠ 0).card:ℝ) := by
  calc
    _ ≤ ∑ p ∈ S, 2*‖diff L (frequency a χ) p‖ := by
      refine sum_le_sum fun p _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (diff_bound L (frequency_flat a χ) _) (norm_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; linarith [diff_l1 L a χ S]

theorem row_squares (h : Input L U v C t) (i : Fin 3) :
    ∑ p, ‖row L (error U v) i p‖^2 ≤ n*C := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, i ≠ j := ⟨i+1,by fin_cases i <;> decide⟩
  have he := sum_pair h.latin hj (fun x _ => ‖error U v (i,x)‖^2)
  change ∑ p, ‖row L (error U v) i p‖^2 = _ at he
  rw [he]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.squares i) (Nat.cast_nonneg _)

theorem product_squares (h : Input L U v C t) {i j : Fin 3} (hne : i ≠ j) :
    ∑ p, ‖row L (error U v) i p * row L (error U v) j p‖^2 ≤ C^2 := by
  have he := sum_pair h.latin hne (fun x y =>
    ‖error U v (i,x)‖^2 * ‖error U v (j,y)‖^2)
  simp only [norm_mul,mul_pow]
  refine he.trans_le ?_
  simp only [← mul_sum, ← sum_mul]
  rw [sq C]
  exact mul_le_mul (h.squares i) (h.squares j) (by positivity) (by linarith [h.cap])

theorem product_bias (h : Input L U v C t) {i j : Fin 3} (hne : i ≠ j) :
    ‖∑ p, row L (error U v) i p * row L (error U v) j p‖ ≤ C^2 := by
  have he := sum_pair h.latin hne (fun x y => error U v (i,x) * error U v (j,y))
  simp only [← mul_sum, ← sum_mul] at he
  refine (congrArg norm he).trans_le ?_
  rw [norm_mul, sq]
  exact mul_le_mul (h.bias i) (h.bias j) (norm_nonneg _) (by linarith [h.cap])

theorem star_squares (h : Input L U v C t) (w : Coord n) {i : Fin 3} (hne : w.1 ≠ i) :
    ∑ p ∈ cells L w, ‖row L (error U v) i p‖^2 ≤ C :=
  (sum_star h.latin w i hne (fun x => ‖error U v (i,x)‖^2)).trans_le (h.squares i)

theorem star_bias (h : Input L U v C t) (w : Coord n) {i : Fin 3} (hne : w.1 ≠ i) :
    ‖∑ p ∈ cells L w, row L (error U v) i p‖ ≤ C :=
  (congrArg norm (sum_star h.latin w i hne (fun x => error U v (i,x)))).trans_le (h.bias i)

end Local

end

end PerfectCovers
