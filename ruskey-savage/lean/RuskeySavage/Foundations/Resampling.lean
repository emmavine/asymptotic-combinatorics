module

public import RuskeySavage.Foundations.FiniteProbability

@[expose] public section

/-!
# Resampling one variable
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace RuskeySavage.Resampling

open Finset

section ProbTools

variable (P : FinProd)

lemma weight_update_mul (ω : P.Outcome) (i : P.ι) (a : P.Ω i) :
    P.weight ω * P.p i a = P.weight (Function.update ω i a) * P.p i (ω i) := by
  unfold FinProd.weight
  rw [← Finset.mul_prod_erase univ (fun j => P.p j (ω j)) (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => P.p j (Function.update ω i a j)) (mem_univ i)]
  have : ∏ j ∈ univ.erase i, P.p j (Function.update ω i a j) = ∏ j ∈ univ.erase i, P.p j (ω j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]; ring

lemma expect_resample (f : P.Outcome → ℝ) (i : P.ι) :
    P.expect f = P.expect (fun ω => ∑ a, P.p i a * f (Function.update ω i a)) := by
  unfold FinProd.expect
  set σ : P.Outcome × P.Ω i → P.Outcome × P.Ω i := fun x => (Function.update x.1 i x.2, x.1 i)
    with hσdef
  have hσ : Function.Involutive σ := by
    intro x
    obtain ⟨ω, a⟩ := x
    simp only [hσdef, Function.update_self, Function.update_idem, Function.update_eq_self]
  have h := Equiv.sum_comp (hσ.toPerm σ) (fun x => P.p i x.2 * (P.weight x.1 * f x.1))
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type, hσdef] at h
  have lhs : ∑ ω, P.weight ω * ∑ a, P.p i a * f (Function.update ω i a) =
      ∑ ω, ∑ a, P.p i (ω i) * (P.weight (Function.update ω i a) * f (Function.update ω i a)) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have := weight_update_mul P ω i a
    calc P.weight ω * (P.p i a * f (Function.update ω i a))
        = (P.weight ω * P.p i a) * f (Function.update ω i a) := by ring
      _ = _ := by rw [this]; ring
  rw [lhs, h]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_mul, P.p_sum, one_mul]

lemma expect_const_mul'' (c : ℝ) (f : P.Outcome → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  unfold FinProd.expect
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

lemma expect_mono'' {f g : P.Outcome → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)

lemma expect_indep (i : P.ι) (φ : P.Ω i → ℝ) (g : P.Outcome → ℝ)
    (hg : ∀ ω a, g (Function.update ω i a) = g ω) :
    P.expect (fun ω => φ (ω i) * g ω) = (∑ a, P.p i a * φ a) * P.expect g := by
  rw [expect_resample P _ i]
  have : ∀ ω : P.Outcome, ∑ a, P.p i a * (φ (Function.update ω i a i) * g (Function.update ω i a)) =
      (∑ a, P.p i a * φ a) * g ω := by
    intro ω
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Function.update_self, hg]; ring
  simp only [this]
  exact expect_const_mul'' P _ _

lemma expect_coord (i : P.ι) (φ : P.Ω i → ℝ) :
    P.expect (fun ω => φ (ω i)) = ∑ a, P.p i a * φ a := by
  have := expect_indep P i φ (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at this
  rw [this]
  unfold FinProd.expect
  rw [← sum_mul, P.sum_weight]; ring

end ProbTools

end RuskeySavage.Resampling
