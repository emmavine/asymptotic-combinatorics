module

public import ArrayPermanents.Packing.Cover

@[expose] public section

/-! Conditioning a proper marginal on one letter. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

theorem lift_square (hu : unit u) (i : Fin d) :
    ∑ t, ‖lift u (i,t)‖^2 = (n:ℝ) := by
  simp only [lift,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt (Nat.cast_nonneg _),← mul_sum]
  change (n:ℝ) * energy (u i) = _
  rw [hu i,mul_one]

theorem slice_square (h : Polystochastic w) (hn : 0 < n) (hu : unit u)
    (i : Fin d) (t : Fin n) (S : Finset (Fin d)) (hi : i ∉ S)
    (hp : insert i S ≠ univ) :
    (∑ x ∈ univ.filter (fun x : Cell d n => x i = t),
      (n:ℝ)*prob w x * (∏ j ∈ S, ‖lift u (j,x j)‖)^2) = 1 := by
  let f (j : Fin d) (b : Fin n) := if j = i then if b = t then (1:ℝ) else 0
    else ‖lift u (j,b)‖^2
  have he (j : Fin d) (hj : j ∈ S) : (∑ b, f j b)/(n:ℝ) = 1 := by
    have hj' : j ≠ i := ne_of_mem_of_not_mem hj hi
    simp only [f,if_neg hj',lift_square hu]
    exact div_self (by positivity)
  have hc := h.prod_real hn hp f
  rw [prod_insert hi,prod_eq_one he,mul_one] at hc
  have hh (x : Cell d n) :
      prob w x * (∏ j ∈ insert i S, f j (x j)) =
        if x i = t then prob w x * (∏ j ∈ S, ‖lift u (j,x j)‖)^2 else 0 := by
    rw [prod_insert hi,← prod_pow,prod_congr rfl
      (show ∀ j ∈ S, f j (x j) = ‖lift u (j,x j)‖^2 from
        fun j hj => if_neg (ne_of_mem_of_not_mem hj hi))]
    by_cases hxt : x i = t <;> simp [f,hxt]
  simp_rw [hh] at hc
  rw [← sum_filter] at hc
  simp only [f,if_true,sum_ite_eq',mem_univ] at hc
  simp only [mul_assoc,← mul_sum,hc]
  field_simp

theorem Winner.coord (hu : Winner w ε u) (hd : 2 ≤ d) (hn : 0 < n)
    (i : Fin d) (t : Fin n) :
    (∑ x ∈ univ.filter (fun x : Cell d n => x i = t),
      ((n:ℂ)*(prob w x:ℂ)) * (∏ j ∈ univ.erase i, lift u (j,x j))) =
        (‖form w u‖:ℂ)*conj (lift u (i,t)) := by
  have he := congrFun (hu.gradient hd hn i) t
  have hh := congrArg (fun c => (√(n:ℝ):ℂ) * conj c) he
  simp only [grad,starRingEnd_self_apply,mul_sum,Pi.smul_apply,smul_eq_mul,
    map_mul,Complex.conj_ofReal] at hh
  rw [lift,map_mul,Complex.conj_ofReal,mul_left_comm (‖form w u‖:ℂ),← hh]
  refine sum_congr rfl fun x _ => ?_
  rw [← Laws.root_sq n]
  ring

end Bundles

end

end ArrayPermanents
