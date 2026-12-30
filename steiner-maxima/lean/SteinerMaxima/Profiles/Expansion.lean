module

public import SteinerMaxima.Profiles.Contribution

@[expose] public section

/-! Passing from the complex expansion to a real sum with an explicit error budget. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {d n p r k : ℕ} {o : Bool} {E G : System n} {v u : Vec (Fin n)} {ε ξ δ γ τ : ℝ}

def Expansion : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/100 ∧
  ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, 3 ≤ d → d ≤ 4 →
  ∀ E : System n, IsDesign d E →
  ∀ seed, Net (completion d E) ε seed →
  ∃ S, seed ⊆ S ∧ Net (completion d E) ε S ∧ (S.card : ℝ) ≤ (1+ξ)*n ∧
    ∀ H : Finset (Fin n), H.card ≤ 8 → ∀ k : ℕ, d*k + H.card = n →
    |quantity d E H k - ∑ v ∈ S, score (completion d E) H k v| ≤ 3*ξ*n

theorem exp_weight (d : ℕ) :
    Real.exp (((d:ℝ)-1)/2 - if d = 3 then (1:ℝ)/3 else 0) = weight d * Real.exp (beta d) := by
  rw [sub_eq_add_neg,Real.exp_add,mul_comm]
  unfold weight beta
  split <;> simp
  ring

theorem real_expansion (d : ℕ) (E : System n) (H : Finset (Fin n)) (k : ℕ)
    (S : Finset (Vec (Fin n))) :
    ((count E H k : ℂ) / (mainTerm d n H.card k : ℂ) -
        (Real.exp (((d:ℝ)-1)/2 - if d = 3 then (1:ℝ)/3 else 0) : ℂ) *
        ∑ v ∈ S, term (completion d E) H k v).re =
    weight d * (quantity d E H k - ∑ v ∈ S, score (completion d E) H k v) := by
  rw [exp_weight,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_div,
    Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum,quantity,mul_sub]
  simp only [score,← mul_sum]
  have hw := weight_pos d
  rw [mul_comm (weight d) (mainTerm d n H.card k),← div_div,mul_div_cancel₀ _ hw.ne']
  ring

theorem expansion (h : MainSum) : Expansion := by
  intro t ht ht'
  obtain ⟨e,he,he',A,hA⟩ := h t ht ht'
  refine ⟨e,he,he',A,?_⟩
  intro m hm b hl hu F hF U hU
  obtain ⟨S,hsub,hS,hc,hr⟩ := hA m hm b hl hu F hF U hU
  refine ⟨S,hsub,hS,hc,?_⟩
  intro H hH j hj
  have hh : |((count F H j : ℂ) / (mainTerm b m H.card j : ℂ) -
        (Real.exp (((b:ℝ)-1)/2 - if b = 3 then (1:ℝ)/3 else 0) : ℂ) *
        ∑ v ∈ S, term (completion b F) H j v).re| ≤ t*m :=
    (Complex.abs_re_le_norm _).trans (hr H hH j hj)
  rw [real_expansion,abs_mul,abs_of_pos (weight_pos _)] at hh
  linarith [mul_le_mul_of_nonneg_right (weight_bounds b).1
    (abs_nonneg (quantity b F H j - ∑ v ∈ S, score (completion b F) H j v))]

end

end SteinerMaxima.Profiles
