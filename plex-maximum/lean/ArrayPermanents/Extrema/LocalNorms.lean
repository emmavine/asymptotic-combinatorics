module

public import ArrayPermanents.Extrema.Stationary
public import ArrayPermanents.Extrema.TwoLetters
public import PerfectCovers.LocalLaw.Norms

@[expose] public section

/-! Weighted second moments on the array and on a star. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

open Real

variable {i j : Fin d} {S : Finset (Cell d n)}

theorem cs (hw : Polystochastic w) (f g : Cell d n → ℝ) {a b : ℝ}
    (hf : ∑ x ∈ S, toss w x * (f x)^2 ≤ a) (hg : ∑ x ∈ S, toss w x * (g x)^2 ≤ b) :
    ∑ x ∈ S, toss w x * (f x * g x) ≤ √a * √b := by
  let r := fun x => √(toss w x) * f x
  let s := fun x => √(toss w x) * g x
  have he (x : Cell d n) : r x * s x = toss w x * (f x*g x) := by
    unfold r s
    rw [mul_mul_mul_comm,← sq,sq_sqrt (toss_nonneg hw x)]
  simp_rw [← he]
  exact PerfectCovers.Local.cs S r s
    (by simpa only [r,mul_pow,sq_sqrt (toss_nonneg hw _)] using hf)
    (by simpa only [s,mul_pow,sq_sqrt (toss_nonneg hw _)] using hg)

theorem drift_norm (hv : flat v) (x : Cell d n) : ‖drift v x‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [monomial_flat hv,norm_one]; norm_num)

theorem drift_l1 (hw : Polystochastic w) (a : Labels d n G) (χ : AddChar G ℂ)
    (S : Finset (Cell d n)) :
    ∑ x ∈ S, toss w x * ‖drift (phase a χ) x‖ ≤
      2 * ∑ x ∈ S, toss w x * outside a x := by
  rw [mul_sum]
  exact sum_le_sum fun x _ => by
    rw [drift,monomial,phase_defect,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (phase_distance a χ x) (toss_nonneg hw _)

theorem drift_l2 (hw : Polystochastic w) (a : Labels d n G) (χ : AddChar G ℂ)
    (S : Finset (Cell d n)) :
    ∑ x ∈ S, toss w x * ‖drift (phase a χ) x‖^2 ≤
      4 * ∑ x ∈ S, toss w x * outside a x := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (toss_nonneg hw _)
  have he : ‖drift (phase a χ) x‖ ≤ 2*outside a x := by
    rw [drift,monomial,phase_defect]
    exact phase_distance a χ x
  nlinarith [drift_norm (phase_flat a χ) x,norm_nonneg (drift (phase a χ) x)]

theorem rate_le (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (p : Coord d n) : rate w a p ≤ 1 := by
  exact (sum_le_sum (s:=star p) fun x _ => mul_le_of_le_one_right
    (toss_nonneg hw x) (show outside a x ≤ 1 by unfold outside; split <;> norm_num)).trans_eq
      (star_total hd hn hw p)

namespace Input

variable (h : Input w U v C)
include h

theorem single (i : Fin d) :
    ∑ x, toss w x * ‖row (error U v) i x‖^2 ≤ C :=
  (toss_coordinate (by have := h.degree; omega) h.peak.size h.valid i
    (fun t => ‖error U v (i,t)‖^2)).trans_le (h.squares i)

theorem pair_square (hij : i ≠ j) :
    ∑ x, toss w x * (‖row (error U v) i x‖*‖row (error U v) j x‖)^2 ≤ C^2 / n := by
  simp only [mul_pow,row]
  rw [toss_pair h.degree h.peak.size h.valid hij (fun t => ‖error U v (i,t)‖^2)
    (fun t => ‖error U v (j,t)‖^2),sq C]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (h.squares i) (h.squares j) (by positivity) (by linarith [h.cap]))
    (Nat.cast_nonneg _)

theorem pair_bias (hij : i ≠ j) :
    ‖moment w univ (fun x => row (error U v) i x * row (error U v) j x)‖ ≤ C^2/n := by
  unfold row
  rw [moment,toss_pair_complex h.degree h.peak.size h.valid hij
    (fun t => error U v (i,t)) (fun t => error U v (j,t)),
    norm_div,Complex.norm_natCast,norm_mul,sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (h.bias i) (h.bias j) (norm_nonneg _) (by linarith [h.cap])) (Nat.cast_nonneg _)

theorem star_square (p : Coord d n) (hi : p.1 ≠ i) :
    ∑ x ∈ star p, toss w x * ‖row (error U v) i x‖^2 ≤ C/n := by
  unfold row
  rw [toss_star h.degree h.peak.size h.valid p hi (fun t => ‖error U v (i,t)‖^2)]
  exact div_le_div_of_nonneg_right (h.squares i) (Nat.cast_nonneg _)

theorem star_bias (p : Coord d n) (hi : p.1 ≠ i) :
    ‖moment w (star p) (row (error U v) i)‖ ≤ C/n := by
  unfold row
  rw [moment,toss_star_complex h.degree h.peak.size h.valid p hi (fun t => error U v (i,t)),
    norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (h.bias i) (Nat.cast_nonneg _)

end Input

end Local

end

end ArrayPermanents.Extrema
