module

public import ArrayPermanents.Capacity.Tensor

@[expose] public section

/-! Quantitative bounds for the size of the selected family. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

variable {J N t c : ℝ}

theorem three_algebra (hj : 0 ≤ J) (hn : 0 ≤ N) (hm : J ≤ 2*N)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hh : (J*(1-t))^2 ≤ c*N*(J+J^2*(7*t)^3)) :
    J ≤ c*N+1089*(1+N*t)^2 := by
  rcases hj.eq_or_lt with he | hp
  · rw [← he]; positivity
  have ha : J*(1-t)^2 ≤ c*N*(1+J*(7*t)^3) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    convert hh using 1 <;> ring
  have hb : c*N*(J*(7*t)^3) ≤ 686*(N*t)^2 := by
    calc
      _ = c*N*J*343*t^2*t := by ring
      _ ≤ 1*N*(2*N)*343*t^2*1 := by gcongr
      _ = _ := by ring
  have hx := mul_le_mul_of_nonneg_right hm ht
  linarith only [ha,hb,hx,mul_nonneg hj (sq_nonneg t),mul_nonneg hn ht,sq_nonneg (N*t)]

theorem one_algebra (hj : 0 ≤ J) (hn : 0 ≤ N) (hm : J ≤ 2*N) (ht : 0 ≤ t)
    (hh : J^2 ≤ N*(J+J^2*(7*t)^2)) :
    J ≤ N+1089*(1+N*t)^2 := by
  rcases hj.eq_or_lt with he | hp
  · rw [← he]; positivity
  have ha : J ≤ N*(1+J*(7*t)^2) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    convert hh using 1 <;> ring
  have hb : N*(J*(7*t)^2) ≤ 98*(N*t)^2 := by
    calc
      _ ≤ N*((2*N)*(7*t)^2) := by gcongr
      _ = _ := by ring
  linarith only [ha,hb,mul_nonneg hn ht,sq_nonneg (N*t)]

open NearTransversals.Geometry (gram gram_rank)

variable {I : Type*} [Fintype I] {U : I → Bundle d n} {b : ℝ}

theorem one_rank (i : Fin d) (hu : ∀ a, unit (U a))
    (hs : ∀ a c, a ≠ c → ∀ j, corr (U a) (U c) j ≤ b) :
    (Fintype.card I:ℝ)^2 ≤ (n:ℝ)*((Fintype.card I:ℝ) + (Fintype.card I:ℝ)^2 * b^2) := by
  have ha (a c : I) : ‖herm (U a i) (U c i)‖^2 ≤
      (if a = c then (1:ℝ) else 0) + b^2 := by
    split_ifs with he
    · subst c
      rw [herm_self,hu a i,Complex.ofReal_one,norm_one,one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (hs a c he i) 2
  have hr := gram_rank (fun a => U a i) (fun a => hu a i)
  rw [Fintype.card_fin] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) (fun c _ => ha a c))).trans_eq ?_
  simp [sum_add_distrib]
  ring

end Bundles

end

end ArrayPermanents
