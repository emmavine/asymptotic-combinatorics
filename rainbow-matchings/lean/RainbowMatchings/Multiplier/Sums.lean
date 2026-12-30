module

public import RainbowMatchings.Multiplier.Series
public import Mathlib.NumberTheory.BernoulliPolynomials

@[expose] public section

/-! Discrete antiderivatives, with a bound on the degree. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Polynomial

namespace OrderPoly

theorem power_sum (k : ℕ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ k+1 ∧
      ∀ j : ℕ, Q.eval (j:ℝ) = ∑ i ∈ range j, (i:ℝ)^k := by
  let T := Polynomial.bernoulli k.succ
  let f := algebraMap ℚ ℝ
  have ht : T.natDegree ≤ k+1 := by
    unfold T Polynomial.bernoulli
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  refine ⟨C ((k:ℝ)+1)⁻¹ * (T.map f - C (f (_root_.bernoulli k.succ))),?_,?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans ht) (by simp))
  · intro j
    have he : (T.map f).eval (j:ℝ) = f (T.eval (j:ℚ)) := by
      simpa only [map_natCast] using (eval_map_apply (p := T) f (j:ℚ))
    have h := congrArg f (sum_range_pow_eq_bernoulli_sub j k)
    simp only [map_mul,map_add,map_natCast,map_one,map_sum,map_pow,map_sub] at h
    rw [eval_mul,eval_C,eval_sub,eval_C,he]
    change _ * (f ((Polynomial.bernoulli _).eval _) - _) = _
    rw [← h, inv_mul_cancel_left₀ (by positivity : (k:ℝ)+1 ≠ 0)]

theorem discrete (P : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ P.natDegree+1 ∧
      ∀ j : ℕ, Q.eval (j:ℝ) = ∑ i ∈ range j, P.eval (i:ℝ) := by
  choose T ht he using power_sum
  refine ⟨∑ k ∈ range (P.natDegree+1), C (P.coeff k) * T k,?_,?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact (ht k).trans (mem_range.mp hk)
  · intro j
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C,he, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (eval_eq_sum_range _).symm

end OrderPoly

end

end RainbowMatchings
