module

public import PerfectCovers.LocalLaw.Statement

@[expose] public section

/-! A finite exponential approximation with no division by a factor. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

open Real

variable {ι : Type*} {S : Finset ι} {f g : ι → ℂ} {b : ι → ℝ} {M η : ℝ}

theorem majorant (hf : ∀ i ∈ S, ‖f i‖ ≤ exp (b i)) :
    ‖∏ i ∈ S, f i‖ ≤ exp (∑ i ∈ S, b i) := by
  rw [norm_prod, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) hf

theorem prod_change (S : Finset ι) (f g : ι → ℂ) (b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ exp (b i)) (hg : ∀ i ∈ S, ‖g i‖ ≤ exp (b i)) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤
      exp (∑ i ∈ S, b i) * ∑ i ∈ S, ‖f i - g i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h₀ (i) (hi : i ∈ S) := hb i (mem_insert_of_mem hi)
    have h₁ (i) (hi : i ∈ S) := hf i (mem_insert_of_mem hi)
    have h₂ (i) (hi : i ∈ S) := hg i (mem_insert_of_mem hi)
    have hk := ih h₀ h₁ h₂
    have hu := one_le_exp_iff.mpr (hb _ (mem_insert_self a S))
    rw [prod_insert ha,prod_insert ha,sum_insert ha,sum_insert ha,exp_add,mul_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (g a * ∏ i ∈ S, f i) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    apply add_le_add
    · rw [mul_comm ‖_ - _‖]
      exact mul_le_mul_of_nonneg_right ((majorant h₁).trans
        (le_mul_of_one_le_left (by positivity) hu)) (norm_nonneg _)
    · rw [mul_assoc]
      exact mul_le_mul (hg _ (mem_insert_self a S)) hk (norm_nonneg _) (exp_pos _).le

theorem one_le_exp_norm (x : ℂ) : ‖1+x‖ ≤ exp ‖x‖ := by
  have he := norm_add_le (1:ℂ) x
  rw [norm_one] at he
  linarith [add_one_le_exp ‖x‖]

theorem prod_small (S : Finset ι) (f : ι → ℂ) (hS : ∑ i ∈ S, ‖f i‖ ≤ M)
    (hp : 0 ≤ η) (hη : η ≤ 1) (hm : ∀ i ∈ S, ‖f i‖ ≤ η) :
    ‖(∏ i ∈ S, (1+f i)) - Complex.exp (∑ i ∈ S, f i)‖ ≤ exp M * (η*M) := by
  rw [Complex.exp_sum]
  have hb : ∀ i ∈ S, 0 ≤ ‖f i‖ := fun _ _ => norm_nonneg _
  refine (prod_change S _ _ _ hb (fun _ _ => one_le_exp_norm _)
    (fun _ _ => Complex.norm_exp_le_exp_norm _)).trans ?_
  refine mul_le_mul (exp_le_exp.mpr hS) ?_ (by positivity) (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS hp)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [norm_sub_rev,← sub_sub]
  exact (Complex.norm_exp_sub_one_sub_id_le ((hm j hj).trans hη)).trans
    ((sq _).trans_le (mul_le_mul_of_nonneg_right (hm _ hj) (norm_nonneg _)))

end Local

end

end PerfectCovers
