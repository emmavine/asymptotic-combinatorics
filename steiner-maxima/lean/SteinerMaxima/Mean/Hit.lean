module

public import SteinerMaxima.Mean.Data

@[expose] public section

/-! Mass of triples with a repetition or a forbidden coordinate. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace Mean

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {W : Weights n} {e c τ : ℝ} {H : Site n}

lemma Law.two_eq (h : Law W e) (hn : 0 < n) :
    ∑ p, val W p * (if p.1 = p.2.1 then (1:ℝ) else 0) ≤ 1/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  simp only [val, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, if_true]
  refine (sum_le_sum (s:=univ) (fun x _ => h.pair x x)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

lemma Law.hit_empty (h : Law W e) (hn : 0 < n) :
    ∑ p, val W p * hit ∅ p ≤ 3/(n:ℝ) := by
  have h₁ := h.two_eq hn
  have h₂ : ∑ p, val W p * (if p.1 = p.2.2 then (1:ℝ) else 0) ≤ 1/(n:ℝ) := by
    refine le_trans (le_of_eq ?_) h₁
    simp only [val, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [h.last x y z]
  have h₃ : ∑ p, val W p * (if p.2.1 = p.2.2 then (1:ℝ) else 0) ≤ 1/(n:ℝ) := by
    refine le_trans (le_of_eq ?_) h₂
    simp only [val, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
      by rw [h.swap x y z]
  refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (show hit ∅ p ≤
    (if p.1 = p.2.1 then 1 else 0) + (if p.1 = p.2.2 then 1 else 0) +
      (if p.2.1 = p.2.2 then 1 else 0) from ?_) (h.pos p)).trans ?_
  · simp [hit,apart]
    split_ifs <;> first | norm_num; done | grind
  simp only [mul_add,sum_add_distrib]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans (le_of_eq (by ring))

lemma Law.hit_bound (h : Law W e) (hn : 0 < n) (H : Site n) :
    ∑ p, val W p * hit H p ≤ (3+3*(H.card:ℝ))/(n:ℝ) := by
  let f := fun x => if x ∈ H then (1:ℝ) else 0
  have he : ∑ x, f x = (H.card:ℝ) := by
    simp [f, ← sum_filter]
  have hp := h.positions f (fun x => by unfold f; split <;> norm_num)
  rw [he] at hp
  have hh (p : Tri n) : hit H p ≤ hit ∅ p + (f p.1+f p.2.1+f p.2.2) := by
    simp [hit, f]
    split_ifs <;> first | norm_num; done | grind
  refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hh p) (h.pos p)).trans ?_
  simp only [mul_add, sum_add_distrib] at hp ⊢
  exact (add_le_add (h.hit_empty hn) hp).trans (le_of_eq (by ring))

end Mean

end

end SteinerMaxima
