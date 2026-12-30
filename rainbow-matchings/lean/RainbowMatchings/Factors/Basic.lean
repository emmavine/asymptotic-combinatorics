module

public import RainbowMatchings.Solution.Moments

@[expose] public section

/-! Exact increments of the finite population correction. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equation Solution

namespace Factors

variable {L n j d : ℕ} {a g C R : ℝ} {f : ℕ → ℝ}

def U (j : ℕ) := (3*(j:ℝ)^2-j)/2

theorem U_next (j : ℕ) : U (j+1) = U j + (3*(j:ℝ)+1) := by
  simp only [U,Nat.cast_succ]
  ring

theorem interval (hj : 16*(j+1) ≤ n) :
    3/4 ≤ (1-(2*(j:ℝ)+1)/n) ∧ (1-(2*(j:ℝ)+1)/n) ≤ 1 ∧
    3/4 ≤ (1-(j:ℝ)/((n:ℝ)-1)) ∧ (1-(j:ℝ)/((n:ℝ)-1)) ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast show 0 < n by omega
  have h : 16*((j:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast hj
  have ht : 0 < (n:ℝ)-1 := by linarith
  have h₁ : (2*(j:ℝ)+1)/n ≤ 1/4 := (div_le_iff₀ hn).mpr (by linarith)
  have h₂ : (j:ℝ)/(n-1) ≤ 1/4 := (div_le_iff₀ ht).mpr (by linarith)
  refine ⟨by linarith,sub_le_self _ (by positivity),by linarith,sub_le_self _ (by positivity)⟩

theorem bounds (hj : 16*j ≤ n) : 1 ≤ D n j ∧ D n j ≤ 2^j := by
  induction j with
  | zero => simp [D]
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    obtain ⟨ha,hb,hc,hd⟩ := interval hj
    have hu {r : ℝ} (hl : 3/4 ≤ r) (hr : r ≤ 1) : 1 ≤ r⁻¹ ∧ r⁻¹ ≤ 4/3 := by
      have hw : 0 < r := by linarith
      rw [← one_div,le_div_iff₀ hw,div_le_iff₀ hw]
      constructor <;> linarith
    have HE : D n (k+1) = D n k * ((1-(2*(k:ℝ)+1)/n)⁻¹ * (1-(k:ℝ)/((n:ℝ)-1))⁻¹) :=
      prod_range_succ _ k
    rw [HE,pow_succ]
    have hz := hu ha hb
    have hw := hu hc hd
    refine ⟨one_le_mul_of_one_le_of_one_le h₁ (one_le_mul_of_one_le_of_one_le hz.1 hw.1),?_⟩
    refine mul_le_mul h₂ ?_ (mul_nonneg (by linarith [hz.1]) (by linarith [hw.1])) (by positivity)
    exact (mul_le_mul hz.2 hw.2 (by linarith [hw.1]) (by norm_num)).trans (by norm_num)

theorem increment (hj : 16*(j+1) ≤ n) :
    D n (j+1) - D n j = D n (j+1) * ((3*(j:ℝ)+1)/n - 2*(j:ℝ)^2/(n*(n-1:ℝ))) := by
  obtain ⟨ha,_,hb,_⟩ := interval hj
  have h₁ : 0 < 1-(2*(j:ℝ)+1)/n := by linarith
  have h₂ : 0 < 1-(j:ℝ)/((n:ℝ)-1) := by linarith
  have hn : (2:ℝ) ≤ n := by exact_mod_cast show 2 ≤ n by omega
  have ht : (0:ℝ) < n-1 := by linarith
  have he : (3*(j:ℝ)+1)/n - 2*(j:ℝ)^2/(n*(n-1:ℝ)) =
      1-(1-(2*(j:ℝ)+1)/n)*(1-(j:ℝ)/((n:ℝ)-1)) := by
    field_simp
    ring
  rw [he,D,prod_range_succ,D,mul_sub,mul_one]
  congr 1
  rw [mul_assoc, mul_mul_mul_comm _ _ (1-(2*(j:ℝ)+1)/n),
    inv_mul_cancel₀ h₁.ne', inv_mul_cancel₀ h₂.ne', one_mul,mul_one]

end Factors

end

end RainbowMatchings
