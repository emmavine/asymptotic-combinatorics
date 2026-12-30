module

public import PerfectCovers.LocalLaw.Norms
public import PerfectCovers.LocalLaw.Cancellation

@[expose] public section

/-! The leading scalar is the average of the defect character up to order n to the negative three halves. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

theorem sqrt_cap (hc : 1 ≤ C) : √C ≤ C := by
  apply sqrt_le_iff.mpr
  exact ⟨by linarith, by nlinarith⟩

theorem triple_bound (h : Input L U v C t) :
    ‖triple L v (error U v)‖ ≤ C^2 * √n := by
  have hc : 0 ≤ C := by linarith [h.cap]
  refine (norm_sum_le _ _).trans ?_
  have ht := cs univ (fun p => ‖row L (error U v) 0 p * row L (error U v) 1 p‖)
    (fun p => ‖row L (error U v) 2 p‖)
    (product_squares h (by decide)) (row_squares h 2)
  rw [Real.sqrt_sq hc,Real.sqrt_mul (Nat.cast_nonneg _)] at ht
  simp only [norm_mul,unit_product L h.circle,one_mul] at ht ⊢
  exact ht.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_cap h.cap) (sqrt_nonneg _)) hc).trans_eq (by ring))

theorem pair_bound (h : Input L U (frequency a χ) C t)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) {i j : Fin 3} (hne : i ≠ j) :
    ‖pair L (frequency a χ) (error U (frequency a χ)) i j‖ ≤ 3*C^2 * √n := by
  let v := frequency a χ
  let e := error U v
  let b := fun p => row L e i p * row L e j p
  have hc : 0 ≤ C := by linarith [h.cap]
  have hd : ∑ p, ‖diff L v p‖^2 ≤ 4*(C*n) :=
    (diff_l2 L a χ univ).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hs : ‖∑ p, diff L v p * b p‖ ≤ 2*C^2 * √n := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    have he := cs univ (fun p => ‖diff L v p‖) (fun p => ‖b p‖) hd (product_squares h hne)
    rw [sqrt_mul (by norm_num),sqrt_mul hc,Real.sqrt_sq hc,show √4 = 2 by norm_num] at he
    exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sqrt_cap h.cap) (sqrt_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
      hc).trans_eq (by ring))
  have hn : (1:ℝ) ≤ √n := by
    exact Real.le_sqrt_of_sq_le (by simpa using
      (show (1:ℝ) ≤ n by exact_mod_cast h.peak.size))
  have ha : ‖∑ p, b p‖ ≤ C^2 := product_bias h hne
  have he : pair L v e i j = (∑ p, b p) + ∑ p, diff L v p * b p := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold b diff
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  linarith only [hs,ha,mul_le_mul_of_nonneg_left hn (sq_nonneg C)]

theorem residual (h : Input L U (frequency a χ) C t)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) :
    ‖∑ p, diff L (frequency a χ) p -
      (n:ℂ)^2 * (main U (frequency a χ) t - 1)‖ ≤ 11*C^2*√n := by
  rw [diff_cancel h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (triple_bound h)
    (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  linarith only [pair_bound h hb (show (0:Fin 3) ≠ 1 by decide),pair_bound h hb (show (1:Fin 3) ≠ 2 by decide),
    pair_bound h hb (show (2:Fin 3) ≠ 0 by decide)]

theorem average (h : Input L U (frequency a χ) C t)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) :
    ‖(n:ℂ)*(main U (frequency a χ) t - 1) - (∑ p, diff L (frequency a χ) p)/(n:ℂ)‖ ≤
      11*C^2/√n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.peak.size
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast h.peak.size.ne'
  rw [norm_sub_rev, div_sub' hn', ← mul_assoc, ← sq, norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ hn]
  exact (residual h hb).trans_eq (by
    conv_rhs => rhs; rw [← Real.sq_sqrt hn.le]
    have := Real.sqrt_pos.mpr hn
    field_simp)

theorem main_bound (h : Input L U (frequency a χ) C t)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) :
    ‖main U (frequency a χ) t - 1‖ ≤ 13*C^2/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.peak.size
  have hr : 1 ≤ √n := Real.le_sqrt_of_sq_le (by simpa using
    (show (1:ℝ) ≤ n by exact_mod_cast h.peak.size))
  have hs : ‖(∑ p, diff L (frequency a χ) p)/(n:ℂ)‖ ≤ 2*C := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn]
    exact (norm_sum_le _ _).trans ((diff_l1 L a χ univ).trans
      ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add (average h hb) hs)
  rw [norm_mul,Complex.norm_natCast] at ht
  rw [le_div_iff₀ hn,mul_comm _ (n:ℝ)]
  nlinarith only [ht,div_le_self (by positivity : 0 ≤ 11*C^2) hr,h.cap]

end Local

end

end PerfectCovers
