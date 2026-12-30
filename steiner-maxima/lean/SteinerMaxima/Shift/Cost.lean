module

public import SteinerMaxima.Shift.Basic

@[expose] public section

/-! The price of an unrestricted shift and of a fresh letter. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

variable {P A B : ℝ} {H S : Site n} {u : Phase n} {F : Field n} {x : Fin n}

def weight (P : ℝ) (H S : Site n) : ℝ := (2⁻¹:ℝ)^H.card * P^S.card
def cost (P : ℝ) (F : Field n) (H S : Site n) : ℝ := weight P H S * ‖F H S‖
def loss (u : Phase n) (H : Site n) (x : Fin n) : ℝ :=
  |delta u x| + if x ∈ H then 1 else 0

theorem weight_nonneg (hp : 0 ≤ P) (H S : Site n) : 0 ≤ weight P H S := by
  unfold weight
  positivity

theorem cost_nonneg (hp : 0 ≤ P) (F : Field n) (H S : Site n) : 0 ≤ cost P F H S :=
  mul_nonneg (weight_nonneg hp H S) (norm_nonneg _)

theorem loss_nonneg (u : Phase n) (H : Site n) (x : Fin n) : 0 ≤ loss u H x := by
  unfold loss
  split <;> positivity

theorem loss_le (hu : ‖u x‖ ≤ 2) (H : Site n) : loss u H x ≤ 4 := by
  have ha : |delta u x| ≤ 3 := by
    rw [abs_le,delta]
    constructor <;> nlinarith [norm_nonneg (u x)]
  unfold loss
  split <;> linarith

theorem weight_insert (P : ℝ) (S : Site n) (hx : x ∉ H) :
    2 * weight P (insert x H) S = weight P H S := by
  simp only [weight,card_insert_of_notMem hx,pow_succ]
  ring

theorem weight_mark (P : ℝ) (H : Site n) (hx : x ∉ S) :
    weight P H (insert x S) = P * weight P H S := by
  simp only [weight,card_insert_of_notMem hx,pow_succ]
  ring

theorem weight_erase (hp : 1 ≤ P) (H : Site n) (h : x ∈ S) :
    P * weight P H (S.erase x) = weight P H S := by
  rw [← weight_mark _ _ (notMem_erase x S),insert_erase h]

theorem cost_raw (hp : 1 ≤ P) (hu : ‖u x‖ ≤ 2) (a : cost P F H S ≤ A)
    (b : cost P F (insert x H) (S.erase x) ≤ A) : cost P (D u x F) H S ≤ 4*P*A := by
  have hp0 : 0 ≤ P := by linarith
  have hw := weight_nonneg hp0 H S
  have ha := (cost_nonneg hp0 F H S).trans a
  have hn : weight P H S * ‖N x F H S‖ ≤ 2*P*A := by
    rw [N_apply]
    split_ifs with h
    · simp only [norm_zero,mul_zero]
      positivity
    · have hsize : weight P H S ≤ 2*P*weight P (insert x H) (S.erase x) := by
        rw [mul_right_comm,weight_insert P _ h]
        by_cases hx : x ∈ S
        · rw [mul_comm,weight_erase hp _ hx]
        · rw [erase_eq_of_notMem hx]
          exact le_mul_of_one_le_right hw hp
      refine (mul_le_mul_of_nonneg_right hsize (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left b (by positivity)
  have hc : weight P H S * ‖u x * F H S‖ ≤ 2*A := by
    rw [norm_mul,mul_left_comm]
    exact mul_le_mul hu a (cost_nonneg hp0 F H S) (by norm_num)
  rw [cost,D_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
  rw [mul_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) ha]

theorem cost_fresh (hp : 0 < P) (hu : ‖u x‖ ≤ 2) (hf : Fresh u F)
    (hx : x ∉ S) (a : ∀ H' : Site n, H' = H ∨ H' = insert x H → cost P F H' S ≤ A)
    (b : cost P F H (insert x S) ≤ B) :
    cost P (D u x F) H S ≤ 2*loss u H x*A + (2/P)*B := by
  have hw := weight_nonneg hp.le H S
  have ha := (cost_nonneg hp.le F H S).trans (a H (.inl rfl))
  have hb := (cost_nonneg hp.le _ _ _).trans b
  by_cases he : x ∈ H
  · rw [cost,D_apply,N_apply,if_pos he,zero_sub,norm_neg,norm_mul,mul_left_comm]
    have hl : ‖u x‖ ≤ 2 * loss u H x := by
      rw [loss, if_pos he]
      linarith [abs_nonneg (delta u x)]
    exact (mul_le_mul hl (a H (.inl rfl)) (cost_nonneg hp.le F H S)
      (mul_nonneg (by norm_num) (loss_nonneg _ _ _))).trans (le_add_of_nonneg_right (by positivity))
  rw [cost,hf.eval he hx]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
  rw [mul_add,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply add_le_add
  · calc
      _ = 2 * loss u H x * cost P F (insert x H) S := by
        rw [cost, loss, if_neg he,add_zero]
        nth_rw 1 [← weight_insert P S he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (a _ (.inr rfl))
        (mul_nonneg (by norm_num) (loss_nonneg _ _ _))
  · calc
      _ ≤ weight P H S * (2 * ‖F H (insert x S)‖) := by gcongr
      _ = 2 / P * cost P F H (insert x S) := by
        rw [cost,weight_mark P H hx]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

end Shift

end

end SteinerMaxima
