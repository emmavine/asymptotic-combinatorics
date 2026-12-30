module

public import PerfectCovers.Stability.Skeleton

@[expose] public section

/-! One column of the Gram matrix suffices to separate every pair of columns. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

variable {I : Type} [Fintype I] (P : Phases I n)

def column (y z : Fin n) : ℂ := ∑ i, conj (P.g i y)*P.g i z

theorem column_self (y : Fin n) : ‖column P y y‖ = Fintype.card I := by
  simp [column,Complex.conj_mul',P.g_unit]

theorem column_expand (y : Fin n) :
    (↑(∑ z, ‖column P y z‖^2) : ℂ) =
      ∑ i, ∑ j, (P.g i y * conj (P.g j y)) * ∑ z, conj (P.g i z) * P.g j z := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul',column,
    map_sum,map_mul,starRingEnd_self_apply,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  ring

theorem column_total (hk : 0 ≤ κ) (ha : Accurate L P κ) (y : Fin n) :
    ∑ z, ‖column P y z‖^2 ≤
      Fintype.card I * (n:ℝ) + 36*κ*(Fintype.card I:ℝ)^2 := by
  have he : ‖(↑(∑ z, ‖column P y z‖^2) : ℂ)‖ = ∑ z, ‖column P y z‖^2 :=
    by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← he,column_expand]
  calc
    _ ≤ ∑ i : I, ∑ j : I, ((if i = j then (n:ℝ) else 0) + 36*κ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      rw [norm_mul, norm_mul, Complex.norm_conj,P.g_unit,P.g_unit,one_mul,one_mul]
      split
      · rename_i h
        subst j
        have hb : ‖∑ z, conj (P.g i z)* P.g i z‖ ≤ (n:ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          simp [norm_mul,P.g_unit]
        exact hb.trans (le_add_of_nonneg_right (by positivity))
      · rename_i h
        rw [zero_add]
        exact ha.corr _ _ h
    _ = _ := by simp [sum_add_distrib]; ring

theorem column_small (hk : 0 ≤ κ) (hs : κ ≤ 1/1000000) (ha : Accurate L P κ)
    (y z : Fin n) (hyz : y ≠ z) : ‖column P y z‖ ≤ (Fintype.card I:ℝ)/2 := by
  have he : ‖column P y y‖^2 + ‖column P y z‖^2 ≤ ∑ t, ‖column P y t‖^2 := by
    have hu := sum_le_sum_of_subset_of_nonneg (f := fun t => ‖column P y t‖^2)
      (subset_univ {y,z}) (fun t _ _ => sq_nonneg _)
    simpa [hyz] using hu
  rw [column_self] at he
  have hcard : (9:ℝ)*n ≤ 10*Fintype.card I := by exact_mod_cast ha.size
  have hl := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (Fintype.card I:ℝ))
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (Fintype.card I:ℝ))
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hl,hh,he,column_total P hk ha y,sq_nonneg (Fintype.card I:ℝ)]

theorem pair_gap (y z : Fin n) :
    ∑ i, ‖P.g i y - P.g i z‖^2 = 2*Fintype.card I - 2*(column P y z).re := by
  have he (i : I) : ‖P.g i y - P.g i z‖^2 = 2 - 2*(conj (P.g i y)*P.g i z).re := by
    have h := congrArg Complex.re (Complex.conj_mul' (P.g i y - P.g i z))
    rw [map_sub,sub_mul,mul_sub,mul_sub,Complex.conj_mul',Complex.conj_mul',
      P.g_unit,P.g_unit] at h
    have hc : (conj (P.g i z)*P.g i y).re = (conj (P.g i y)*P.g i z).re := by
      rw [← Complex.conj_re (conj (P.g i z)*P.g i y), map_mul,starRingEnd_self_apply,mul_comm]
    simp only [Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_pow,one_pow,
      Complex.ofReal_one, Complex.one_re,hc] at h
    linarith
  simp only [he,sum_sub_distrib,← mul_sum,column,Complex.re_sum,sum_const,card_univ,
    nsmul_eq_mul]
  ring

theorem separate (hk : 0 ≤ κ) (hs : κ ≤ 1/1000000) (ha : Accurate L P κ) :
    Separated P := by
  intro y z hyz
  rw [pair_gap]
  linarith [Complex.re_le_norm (column P y z),column_small P hk hs ha y z hyz]

end Stability

end

end PerfectCovers
