module

public import NearTransversals.PrincipalCoeffs
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Recurrences for the signed and unsigned binomially weighted coefficients. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]
variable {F : ℂ → ℂ} {e : ℂ} {n k j : ℕ} {a b : ℝ} {μ : Finset L → ℝ}

theorem bin_step (k j : ℕ) :
    ((j:ℂ)+1)*(k.choose (j+1):ℂ) = (k.choose j:ℂ)*(leftOver k j:ℂ) := by
  rw [mul_comm,leftOver,Complex.ofReal_natCast]
  exact_mod_cast Nat.choose_succ_right_eq k j

theorem Probe.binomial (h : Probe F e) (μ : Finset L → ℝ) (k j : ℕ) :
    ((j:ℂ)+2)*observed F μ k (j+2) =
      restricted F μ (diagWeight μ) k (j+1) (leftOver k (j+1)) +
      e * restricted F μ (pairWeight μ) k j (leftOver k (j+1)*leftOver k j) := by
  rw [observed,← mul_assoc,show (j:ℂ)+2 = ((j+1:ℕ):ℂ)+1 by push_cast; ring,
    bin_step,h.recurrence,restricted,restricted,Complex.ofReal_mul]
  linear_combination (leftOver k (j+1):ℂ) * e * componentSum F μ (pairWeight μ) j * bin_step k j

theorem majorant_zero (μ : Finset L → ℝ) (k : ℕ) : majorant μ k 0 = 1 := by
  apply Complex.ofReal_injective
  rw [majorant_cast,observed,probe_abs.zero_order]
  simp

theorem coeff_zero (μ : Finset L → ℝ) (k : ℕ) : coeff μ k 0 = 1 := by
  rw [coeff,observed,probe_id.zero_order]
  simp

theorem coeff_vanish (μ : Finset L → ℝ) (h : k < j) : coeff μ k j = 0 := by
  simp [coeff,observed,Nat.choose_eq_zero_of_lt h]

def linearRate (n k : ℕ) (a : ℝ) := (k:ℝ)*(a/n)
def quadraticRate (n k : ℕ) (b : ℝ) := (k:ℝ)^2*(b/(n:ℝ)^2)

theorem SupportLaw.rates (h : SupportLaw n a b μ) (hk : k ≤ n) :
    0 ≤ linearRate n k a ∧ linearRate n k a ≤ 6 ∧
    0 ≤ quadraticRate n k b ∧ quadraticRate n k b ≤ 6 := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg h.single.lo (Nat.cast_nonneg _)),?_,
    mul_nonneg (sq_nonneg _) (div_nonneg h.double.lo (sq_nonneg _)),?_⟩
  · simpa [linearRate] using ((scale_single hk 0).main_le h.single).trans h.single.hi
  · exact ((scale_double hk 0).main_le h.double).trans h.double.hi

theorem SupportLaw.majorant_one (h : SupportLaw n a b μ) (k : ℕ) :
    majorant μ k 1 = linearRate n k a := by
  apply Complex.ofReal_injective
  rw [majorant_cast,observed,probe_abs.first_order,h.exact_single,Nat.choose_one_right,linearRate,
    Complex.ofReal_mul,Complex.ofReal_natCast]

theorem SupportLaw.coeff_one (h : SupportLaw n a b μ) (k : ℕ) :
    coeff μ k 1 = (linearRate n k a:ℂ) := by
  rw [coeff,observed,probe_id.first_order,h.exact_single,Nat.choose_one_right,linearRate,
    Complex.ofReal_mul,Complex.ofReal_natCast]

theorem majorant_recurrence (μ : Finset L → ℝ) (k j : ℕ) :
    ((j:ℝ)+2)*majorant μ k (j+2) =
      restrictedAbs μ (diagWeight μ) k (j+1) (leftOver k (j+1)) +
      restrictedAbs μ (pairWeight μ) k j (leftOver k (j+1)*leftOver k j) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    majorant_cast,Complex.ofReal_add,restrictedAbs_cast,restrictedAbs_cast,probe_abs.binomial,one_mul]

theorem SupportLaw.majorant_step (h : SupportLaw n a b μ) (hk : k ≤ n) (j : ℕ) :
    ((j:ℝ)+2)*majorant μ k (j+2) ≤ 6 * majorant μ k (j+1) + 6 * majorant μ k j := by
  rw [majorant_recurrence]
  exact add_le_add (h.restricted_le (scale_single hk _) h.single k)
    (h.restricted_le (scale_double hk _) h.double k)

def defect (x y : ℝ) (q : ℕ → ℂ) (j : ℕ) :=
  ((j:ℂ)+2)*q (j+2) - (x:ℂ) * q (j+1) + (y:ℂ) * q j

theorem SupportLaw.defect_le (h : SupportLaw n a b μ) (hk : k ≤ n) (j : ℕ) :
    ‖defect (linearRate n k a) (quadraticRate n k b) (coeff μ k) j‖ ≤
      (342*(j+2:ℝ)/n) * (majorant μ k (j+1) + majorant μ k j) := by
  have ha := h.restricted_error (scale_single hk (j+1)) h.single k
  rw [pow_one,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at ha
  have hb := h.restricted_error (scale_double hk j) h.double k
  have hc : (342*(j+1:ℝ)/n) * majorant μ k j ≤ (342*(j+2:ℝ)/n) * majorant μ k j :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      (h.majorant_nonneg k j)
  rw [defect,linearRate,quadraticRate,mul_add]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add ha (hb.trans hc)))
  congr 1
  unfold coeff
  rw [probe_id.binomial]
  ring

end

end NearTransversals.Reveal
