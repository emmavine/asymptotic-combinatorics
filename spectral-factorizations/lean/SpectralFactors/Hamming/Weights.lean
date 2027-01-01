module

public import SpectralFactors.Statement

@[expose] public section

/-! Product weights on words close to a given center. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Hamming

variable {X Y Z : Type} [Fintype Z] {d : ℕ} {m : ℝ}

def weight (d : ℕ) (g z : Z) := exp (if z ≠ g then -(2*log ((d:ℝ)+1)) else 0)

lemma mass (g : Z) (hz : Fintype.card Z ≤ d + 1) :
    (∑ z, weight d g z) ≤ exp (1/((d:ℝ)+1)) := by
  let B : ℝ := d+1
  have hb : 0 < B := by unfold B; positivity
  have he : exp (-(2*log ((d:ℝ)+1))) = (B^2)⁻¹ := by
    change exp (-(2*log B)) = _
    rw [exp_neg,two_mul,exp_add,exp_log hb,sq]
  have hw (z : Z) : weight d g z ≤ (B^2)⁻¹ + if z = g then 1 else 0 := by
    by_cases h : z = g
    · simp [weight,h]
      positivity
    · simp [weight,h,he]
  refine (sum_le_sum (s:=univ) (fun z _ => hw z)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  simp only [sum_ite_eq',mem_univ,if_true]
  refine le_trans ?_ (add_one_le_exp (1/B))
  have hc : (Fintype.card Z:ℝ) ≤ B := by unfold B; exact_mod_cast hz
  refine add_le_add ?_ le_rfl
  rw [← div_eq_mul_inv]
  field_simp
  simpa using hc

def score (d : ℕ) (g f : X → Z) (E : Finset X) := ∏ x ∈ E, weight d (g x) (f x)

lemma score_pos (g f : X → Z) (E : Finset X) : 0 < score d g f E :=
  prod_pos fun _ _ => exp_pos _

lemma score_lower (g f : X → Z) (E : Finset X)
    (hd : ((E.filter (fun x => f x ≠ g x)).card : ℝ) ≤ m) :
    exp (-(2*m*log ((d:ℝ)+1))) ≤ score d g f E := by
  unfold score weight
  rw [← Real.exp_sum,← sum_filter,sum_const,nsmul_eq_mul,exp_le_exp]
  have hlog : 0 ≤ log ((d:ℝ)+1) := log_nonneg (by simp)
  linarith only [mul_le_mul_of_nonneg_right hd hlog]

lemma score_upper {I : Type} [Fintype I] [DecidableEq I] (g : I → Z)
    (hz : Fintype.card Z ≤ d + 1) :
    (∑ f : I → Z, score d g f univ) ≤ exp ((Fintype.card I:ℝ) / ((d:ℝ)+1)) := by
  unfold score
  rw [← Fintype.prod_sum (κ:=fun _ : I => Z) (fun i z => weight d (g i) z)]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le))
    (fun i _ => mass (g i) hz)).trans_eq ?_
  rw [← Real.exp_sum,sum_const,card_univ,nsmul_eq_mul,mul_one_div]

lemma score_embed (E : Finset X) (g f : X → Z) :
    score d (fun x : E => g x) (fun x => f x) univ = score d g f E := by
  unfold score
  exact prod_attach E (fun x => weight d (g x) (f x))

end Hamming

end

end SpectralFactors
