module

public import RainbowMatchings.Factors.Total

@[expose] public section

/-! Putting the local equation and the change of normalization together. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equation

theorem assemble : Assembly := by
  intro refined h
  obtain ⟨d,hd,C,hC,N,hN⟩ := h
  obtain ⟨M,hM⟩ := Equation.delayed d hd
  refine ⟨d,hd,6000000*C,by linarith,N+M+2,?_⟩
  intro n hn s χ hχ
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n by omega
  have hn0 : 0 < (n:ℝ) := by linarith
  have hw : 16*(n/d) ≤ n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self n d)
  have hc : 0 ≤ C := by linarith
  have hr : 1/(n:ℝ)^2 ≤ 1/n := by
    apply one_div_le_one_div_of_le hn0
    nlinarith
  obtain ⟨hg,hb,hl⟩ := hN n (by omega) s χ hχ
  have hm := hM n (by omega)
  cases refined
  · have H : Data (n/d) 0 (gamma χ) C (1/(n:ℝ)) (b s χ) := by
      refine ⟨hb,fun j hj => (hl j hj).1,?_,fun j hj => (hm j hj).trans hr,hg,hC,
        le_rfl,zero_le_one,by positivity,by rw [zero_pow (by decide : 2 ≠ 0)]; positivity⟩
      intro j hj
      simpa only [defect,step,firstTerm,add_zero,mul_zero,zero_mul,Bool.false_eq_true,
        if_false,pow_one,div_eq_mul_inv,one_mul] using (hl j hj).2
    have hs := Solution.solution H
    have hf := Factors.leading_bound H hw
    simp only [target,Bool.false_eq_true,if_false,zero_mul,add_zero,mul_one,pow_one] at hs ⊢
    refine (abs_sub_le _ (B (n/d) (b s χ) 1) _).trans ((add_le_add hf hs).trans ?_)
    rw [← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · have H : Data (n/d) (1/(n:ℝ)) (gamma χ) C (1/(n:ℝ)^2) (b s χ) := by
      refine ⟨hb,fun j hj => (hl j hj).1,?_,hm,hg,hC,by positivity,
        (div_le_iff₀ hn0).mpr (by linarith),by positivity,by rw [div_pow,one_pow]⟩
      intro j hj
      have he := (hl j hj).2
      simp only [if_true] at he
      rw [defect,show step (1/(n:ℝ)) (gamma χ) (b s χ) j =
          firstTerm (b s χ) j + nextTerm (gamma χ) (b s χ) j / n by
        unfold step firstTerm nextTerm
        ring, ← mul_div_assoc,mul_one]
      exact he
    have hs := Solution.corrected H hr
    have hf := Factors.corrected_bound H hw
    simp only [target,if_true]
    rw [show 1/(n:ℝ) * (-1/3+gamma χ) = (-1/3+gamma χ)/n by ring] at hs
    refine (abs_sub_le _ (B (n/d) (b s χ) 1 + 1/n * Solution.shiftValue (n/d) (b s χ)) _).trans
      ((add_le_add hf hs).trans ?_)
    rw [← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end

end RainbowMatchings
