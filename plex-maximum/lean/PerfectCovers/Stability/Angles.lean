module

public import PerfectCovers.Stability.Unit

@[expose] public section

/-! The sum of coordinate corrections and all off-diagonal overlaps are bounded. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

variable {u v : Point n}

theorem peak_scale (hn : 0 < n) (hu : Peak (graph L) (κ/n) u) :
    (1-‖form (graph L) u‖)*n ≤ κ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ hn').mp (by linarith [hu.1.2])

theorem level (hn : 0 < n) (hk : κ ≤ n/4) (hu : Peak (graph L) (κ/n) u) :
    3/4 ≤ ‖form (graph L) u‖ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hn'
  linarith [peak_scale hn hu]

theorem cost_unit (hn : 0 < n) (hL : IsLatin L) (hk : κ ≤ n/4)
    (hu : Peak (graph L) (κ/n) u) (b : Fin 3) :
    ∑ y, ‖unit (scaled u (b,y)) - scaled u (b,y)‖ ≤ 8*κ := by
  have hm := (hu.2.frame hn).defect_sum (graph_polystochastic hL) (level hn hk hu) b
  refine (sum_le_sum (fun y _ => unit_defect (scaled u (b,y)))).trans (hm.trans ?_)
  linarith [peak_scale hn hu]

theorem overlap_scaled (hn : 0 < n) (ha : Apart (κ/n) u v) (b : Fin 3) :
    ‖∑ y, conj (scaled u (b,y))*scaled v (b,y)‖ ≤ 12*κ := by
  have he : ∑ y, conj (scaled u (b,y))*scaled v (b,y) = (n:ℂ)*overlap u v b := by
    rw [overlap,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [scaled,scaled,map_mul,Complex.conj_ofReal,← sqrt_sq_complex]
    ring
  rw [he,norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (ha b) (Nat.cast_nonneg n)).trans_eq
    (by have hp : (0:ℝ) < n := by exact_mod_cast hn
        field_simp)

theorem overlap_unit (hn : 0 < n) (hL : IsLatin L) (hk : κ ≤ n/4)
    (hu : Peak (graph L) (κ/n) u) (hv : Peak (graph L) (κ/n) v)
    (ha : Apart (κ/n) u v) (b : Fin 3) :
    ‖∑ y, conj (unit (scaled u (b,y)))*unit (scaled v (b,y))‖ ≤ 36*κ := by
  let f := fun y => scaled u (b,y)
  let g := fun y => scaled v (b,y)
  let A := fun y => conj (unit (f y)) * unit (g y)
  let B := fun y => conj (f y) * g y
  have he (y) : ‖A y-B y‖ ≤ ‖unit (f y)-f y‖ + 2*‖unit (g y)-g y‖ := by
    have hc : ‖f y‖ ≤ 2 :=
      ((hu.2.frame hn).amplitude (graph_polystochastic hL) (level hn hk hu) b).bounded y
    have hi := norm_sub_le_norm_sub_add_norm_sub (A y) (conj (f y)*unit (g y)) (B y)
    unfold A B at hi ⊢
    rw [← sub_mul,← mul_sub,← map_sub, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_conj,norm_unit,mul_one] at hi
    exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  have hh : ‖∑ y, A y - ∑ y, B y‖ ≤ 8*κ + 2*(8*κ) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => he y).trans ?_)
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (cost_unit hn hL hk hu b)
      (mul_le_mul_of_nonneg_left (cost_unit hn hL hk hv b) (by norm_num))
  have hb : ‖∑ y, B y‖ ≤ 12*κ := overlap_scaled hn ha b
  change ‖∑ y, A y‖ ≤ _
  linarith [norm_le_norm_sub_add (∑ y, A y) (∑ y, B y)]

end Stability

end

end PerfectCovers
