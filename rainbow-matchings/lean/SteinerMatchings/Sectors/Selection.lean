module

public import SteinerMatchings.Directions.Cover
public import NearTransversals.SingleDegree

@[expose] public section

/-! Layers of the test with any set of forbidden points. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}

def chooseTerm (D : Finset (Fin n)) (x y : Fin n → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∏ i ∈ Dᶜ, (Real.sqrt n : ℂ) * (if i ∈ S then x i else y i)

def kept (D : Finset (Fin n)) (x y : Fin n → ℂ) (l : ℕ) :=
  ∑ S ∈ Dᶜ.powerset with S.card ≤ l, chooseTerm D x y S

theorem chooseTerm_eq (x y : Fin n → ℂ) {S : Finset (Fin n)} (hs : S ⊆ Dᶜ) :
    chooseTerm D x y S = (∏ i ∈ S, (Real.sqrt n : ℂ) * x i) *
      ∏ i ∈ Dᶜ \ S, (Real.sqrt n : ℂ) * y i := by
  have he := prod_piecewise Dᶜ S (fun i => (Real.sqrt n : ℂ) * x i)
    (fun i => (Real.sqrt n : ℂ) * y i)
  simpa only [piecewise, inter_eq_right.mpr hs, chooseTerm, mul_ite] using he

theorem scale (x y : Fin n → ℂ) {S : Finset (Fin n)} (hs : S ⊆ Dᶜ) (a b : ℂ) :
    chooseTerm D (a • x) (b • y) S = a^S.card * b^(Dᶜ.card-S.card) * chooseTerm D x y S := by
  have hl (z : Fin n → ℂ) (t : Finset (Fin n)) (c : ℂ) :
      ∏ i ∈ t, (Real.sqrt n : ℂ) * (c • z) i =
        c^t.card * ∏ i ∈ t, (Real.sqrt n : ℂ) * z i := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [chooseTerm_eq _ _ hs,chooseTerm_eq _ _ hs,hl,hl,card_sdiff_of_subset hs]
  ring

theorem expand (x y : Fin n → ℂ) :
    Laws.test D (x+y) = ∑ S ∈ Dᶜ.powerset, chooseTerm D x y S := by
  simp only [Laws.test,Pi.add_apply,mul_add,Finset.prod_add]
  exact sum_congr rfl fun S hS => (chooseTerm_eq _ _ (mem_powerset.mp hS)).symm

theorem left (x y : Fin n → ℂ) (a : ℂ) :
    ∑ S ∈ Dᶜ.powerset, a^S.card * chooseTerm D x y S =
      Laws.test D (a • x + y) := by
  rw [expand]
  exact sum_congr rfl fun S hS => by simpa using (scale x y (mem_powerset.mp hS) a 1).symm

theorem right (x y : Fin n → ℂ) (a : ℂ) :
    ∑ S ∈ Dᶜ.powerset, a^(Dᶜ.card-S.card) * chooseTerm D x y S =
      Laws.test D (x + a • y) := by
  rw [expand]
  exact sum_congr rfl fun S hS => by simpa using (scale x y (mem_powerset.mp hS) 1 a).symm

def extra (D : Finset (Fin n)) := exp (D.card/2)

theorem test_bound (D : Finset (Fin n)) (x : Vec (Fin n)) :
    ‖Laws.test D x‖ ≤ extra D * exp (n * (energy x-1) / 2) := by
  have he : ∑ i ∈ Dᶜ, ‖x i‖^2 ≤ energy x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hc : Dᶜ.card + D.card = n := by simp
  have hr : (Dᶜ.card:ℝ) + D.card = n := by exact_mod_cast hc
  rw [← sq_le_sq₀ (norm_nonneg _) (by unfold extra; positivity),Laws.test,norm_prod,← prod_pow]
  calc
    _ ≤ ∏ i ∈ Dᶜ, exp (n * ‖x i‖^2 - 1) := by
      apply prod_le_prod₀ (fun i _ => sq_nonneg _)
      intro i _
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith [add_one_le_exp (n * ‖x i‖^2 - 1)]
    _ ≤ _ := by
      rw [← exp_sum,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,extra,pow_two,
        ← exp_add,← exp_add,exp_le_exp]
      linarith only [hr,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

end Sectors

end

end SteinerMatchings
