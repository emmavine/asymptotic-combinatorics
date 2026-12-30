module

public import SteinerMaxima.Shift.Tail

@[expose] public section

/-! Summing point, pair and repeat losses. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

variable {t : Table n} {P A : ℝ} {S : Site n}

lemma Mass.total (h : Mass t) (hn : 0 < n) (x : Fin n) :
    ∑ y, ∑ a, ‖t x y a‖ ≤ 100000 := by
  refine (sum_le_sum (s := univ) (fun y _ => h.pair x y)).trans ?_
  simp [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),hn.ne']

lemma Mass.linear (h : Mass t) (x : Fin n) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ y, ∑ a, ‖t x y a‖ * f y ≤ (100000 / (n:ℝ)) * ∑ y, f y := by
  rw [mul_sum]
  exact sum_le_sum fun y _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.pair x y) (hf y)

lemma Mass.second_eq (h : Mass t) (x : Fin n) (f : Fin n → ℝ) :
    ∑ y, ∑ a, ‖t x y a‖ * f (second y a) = ∑ y, ∑ a, ‖t x y a‖ * f y := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, second, sum_add_distrib]
  congr 1
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [h.symm]
  · rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun w _ => by rw [h.symm]

lemma Mass.cross (h : Mass t) (f g : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * (f x * g y) ≤
      (100000 / (n:ℝ)) * ((∑ x, f x) * ∑ y, g y) := by
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun x _ => by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun y _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h.pair x y) (mul_nonneg (hf x) (hg y))

lemma Mass.lateral (h : Mass t) (hn : 0 < n) (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * (f x + f y) ≤
      200000 * ∑ x, f x := by
  simp only [mul_add,sum_add_distrib]
  have h₁ : ∑ x, ∑ y, ∑ a, ‖t x y a‖ * f x ≤ 100000 * ∑ x, f x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      simp only [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h.total hn x) (hf x)
  have h₂ : ∑ x, ∑ y, ∑ a, ‖t x y a‖ * f y ≤ 100000 * ∑ x, f x := by
    refine (sum_le_sum (s:=univ) (fun x _ => h.linear x f hf)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  linarith

end Shift

end

end SteinerMaxima
