module

public import SteinerMaxima.Pinned.Induction

@[expose] public section

/-! The auxiliary law for the cubic term, with zero mass allowed. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace Mean

variable {n : ℕ}

abbrev Tri (n : ℕ) := Fin n × Fin n × Fin n
abbrev Weights (n : ℕ) := Fin n → Fin n → Fin n → ℝ

def val (W : Weights n) (p : Tri n) : ℝ := W p.1 p.2.1 p.2.2
def phase3 (u : Phase n) (p : Tri n) : ℂ := u p.1 * u p.2.1 * u p.2.2
def ker (t : Table n) (p : Tri n) : ℂ := three t p.1 p.2.1 p.2.2

def addTri (p : Tri n) (H : Site n) : Site n := insert p.1 (insert p.2.1 (insert p.2.2 H))

def row3 (p : Tri n) := [p.1, p.2.1, p.2.2]

def apart (p : Tri n) : Prop := p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def hit (H : Site n) (p : Tri n) : ℝ :=
  if apart p ∧ p.1 ∉ H ∧ p.2.1 ∉ H ∧ p.2.2 ∉ H then 0 else 1

structure Law (W : Weights n) (e : ℝ) : Prop where
  pos : ∀ p, 0 ≤ val W p
  swap : ∀ x y z, W x y z = W y x z
  last : ∀ x y z, W x y z = W x z y
  unit : ∑ p, val W p = e
  small : e ≤ 1
  pair : ∀ x y, ∑ z, W x y z ≤ 1/(n:ℝ)^2
  full : ∀ p, (n:ℝ)^2 * val W p ≤ 1
  genuine : ∀ p, apart p → val W p ≠ 0 → 1 - (n:ℝ)^2 * val W p ≤ 2/(n:ℝ)

structure Match (W : Weights n) (e : ℝ) (u : Phase n) (t : Table n) (τ : ℝ) : Prop
    extends Law W e where
  scalar : ∑ p, (val W p : ℂ) * phase3 u p = ((e * (1-τ) : ℝ) : ℂ)
  close : ∀ p, ‖ker t p - (n:ℂ) * (val W p : ℂ)‖ ≤ 10000/(n:ℝ)^2

variable {u : Phase n} {t : Table n} {W : Weights n} {e c τ : ℝ} {H : Site n}

lemma Law.nonneg (h : Law W e) : 0 ≤ e := h.unit ▸ sum_nonneg fun p _ => h.pos p

lemma Law.line (h : Law W e) (x : Fin n) : ∑ y, ∑ z, W x y z ≤ 1/(n:ℝ) := by
  have hn := Nat.zero_lt_of_lt x.isLt
  have hn' : 0 < (n:ℝ) := by positivity
  refine (sum_le_sum (s:=univ) (fun y _ => h.pair x y)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

lemma Law.one (h : Law W e) (f : Fin n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ p, val W p * f p.1 ≤ (∑ x, f x)/(n:ℝ) := by
  simp only [val, Fintype.sum_prod_type, ← sum_mul]
  rw [sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [div_eq_mul_one_div, mul_comm (f x)]
  exact mul_le_mul_of_nonneg_right (h.line x) (hf x)

lemma Law.positions (h : Law W e) (f : Fin n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ p, val W p * (f p.1 + f p.2.1 + f p.2.2) ≤ 3 * ((∑ x, f x)/(n:ℝ)) := by
  have ha := h.one f hf
  have hb : ∑ p, val W p * f p.2.1 ≤ (∑ x, f x)/(n:ℝ) := by
    refine le_trans (le_of_eq ?_) ha
    simp only [val, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
      by rw [h.swap x y z]
  have hc : ∑ p, val W p * f p.2.2 ≤ (∑ x, f x)/(n:ℝ) := by
    refine le_trans (le_of_eq ?_) hb
    simp only [val, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [h.last x y z]
  simp only [mul_add, sum_add_distrib]
  linarith only [ha,hb,hc]

end Mean

end

end SteinerMaxima
