module

public import RainbowMatchings.Orders.Statement

@[expose] public section

/-! Identifying the coefficients from the exact initial equations. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Orders

open PowerSeries

theorem log_identity {f : PowerSeries ℝ} (hf : constantCoeff f = 1) :
    derivative (logOf f) * f = derivative f := by
  have ha : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have ho : subst (f-1) (1 : PowerSeries ℝ) = 1 := by
    rw [← coe_substAlgHom ha (R := ℝ),map_one]
  have hw := congrArg (subst (f-1)) (derivative_log_mul_one_add_X (A:=ℝ))
  rw [subst_mul ha, subst_add ha, ho, subst_X ha, show 1+(f-1)=f by abel] at hw
  rw [logOf_eq, derivative_subst ha, map_sub, derivative_one, sub_zero,
    mul_right_comm, hw, one_mul]

theorem log_equation {f : PowerSeries ℝ} (hf : constantCoeff f = 1) (j : ℕ) :
    ((j:ℝ)+1) * coeff (j+1) f =
      ∑ i ∈ range (j+1), (((i:ℝ)+1) * coeff (i+1) (logOf f)) * coeff (j-i) f := by
  have he := congrArg (coeff j) (log_identity hf)
  rw [coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  rw [mul_comm,← he]
  exact sum_congr rfl fun i _ => by rw [coeff_derivative,mul_comm (coeff (i+1) (logOf f))]

variable {n : ℕ} {s : Fin n} {χ : Coloring n} {K : ℕ} {a : ℕ → ℝ}

theorem recovered (hb : b s χ 0 = 1) (hK : K+1 ≤ n/2)
    (he : ∀ j ≤ K, ((j:ℝ)+1) * b s χ (j+1) = ∑ i ∈ range (j+1), a i * b s χ (j-i)) :
    ∀ j ≤ K, ((j:ℝ)+1) * logWeight s χ (j+1) = a j := by
  have hd (i : ℕ) (hi : i ≤ n/2) : coeff i (packingSeries s χ) = b s χ i := by
    rw [packingSeries,coeff_mk,if_pos hi]
  have hf : constantCoeff (packingSeries s χ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hd _ (Nat.zero_le _), hb]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hu := log_equation hf j
    rw [hd _ (by omega), he j hj,sum_range_succ,sum_range_succ,tsub_self,
      hd _ (Nat.zero_le _),hb,mul_one,mul_one] at hu
    have ht : ∑ i ∈ range j, (((i:ℝ)+1) * coeff (i+1) (logOf (packingSeries s χ))) *
        coeff (j-i) (packingSeries s χ) = ∑ i ∈ range j, a i * b s χ (j-i) := by
      refine sum_congr rfl fun i hi => ?_
      have hh := mem_range.mp hi
      rw [hd _ (by omega)]
      exact congrArg (· * b s χ (j-i)) (ih i hh (by omega))
    rw [ht] at hu
    exact (add_left_cancel hu).symm

end Orders

end

end RainbowMatchings
