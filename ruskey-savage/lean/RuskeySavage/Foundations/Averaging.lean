module

public import RuskeySavage.Foundations.FiniteProbability
public import RuskeySavage.Foundations.ProbabilityAndBalls
public import RuskeySavage.Foundations.Resampling

@[expose] public section

/-!
# Averaging one variable, and independence
-/

open Finset Function

noncomputable section

namespace RuskeySavage.FinProd

variable (P : FinProd)

/-- Average over the variable `i`. -/
def average (i : P.ι) (f : P.Outcome → ℝ) (ω : P.Outcome) :=
  ∑ a, P.p i a * f (update ω i a)

lemma expect_average (i : P.ι) (f : P.Outcome → ℝ) :
    P.expect (P.average i f) = P.expect f := (Resampling.expect_resample P f i).symm

lemma average_dep {S : Finset P.ι} {i : P.ι} {f : P.Outcome → ℝ}
    (hf : P.DependsOn f ↑(insert i S)) : P.DependsOn (P.average i f) S := by
  intro ω η he
  refine sum_congr rfl fun a _ => congrArg (P.p i a * ·) (hf _ _ ?_)
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · rw [update_self, update_self]
  by_cases hji : j = i
  · subst j
    rw [update_self, update_self]
  · rw [update_of_ne hji, update_of_ne hji]
    exact he _ h

lemma eq_expect {f : P.Outcome → ℝ} (hf : P.DependsOn f ∅) (ω : P.Outcome) :
    f ω = P.expect f := by
  have he (η : P.Outcome) : f η = f ω := hf η ω (by simp)
  unfold expect
  conv_rhs => arg 2; ext η; rw [he η]
  rw [← sum_mul, P.sum_weight, one_mul]

lemma expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  rw [expect, ← sum_mul, P.sum_weight, one_mul]

theorem expect_independent {S T : Finset P.ι} {f g : P.Outcome → ℝ}
    (hf : P.DependsOn f ↑S) (hg : P.DependsOn g ↑T) (h : Disjoint S T) :
    P.expect (fun ω => f ω * g ω) = P.expect f * P.expect g := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [coe_empty] at hf
    exact (P.expect_congr fun ω => congrArg (· * g ω) (P.eq_expect hf ω)).trans
      (Resampling.expect_const_mul'' P _ _)
  | @insert i S _ ih =>
    rw [Finset.disjoint_insert_left] at h
    have hg' (ω : P.Outcome) (a : P.Ω i) : g (update ω i a) = g ω := by
      refine hg _ _ fun j hj => update_of_ne ?_ _ _
      exact fun he => h.1 (he ▸ mem_coe.mp hj)
    rw [← P.expect_average i f, ← ih (P.average_dep hf) h.2, ← P.expect_average i (fun ω => f ω * g ω)]
    refine P.expect_congr fun ω => ?_
    unfold average
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by simp only [hg', mul_assoc]

theorem prob_independent {S T : Finset P.ι} {A B : P.Outcome → Prop}
    (ha : P.DependsOn A ↑S) (hb : P.DependsOn B ↑T) (h : Disjoint S T) :
    P.prob (fun ω => A ω ∧ B ω) = P.prob A * P.prob B := by
  classical
  rw [prob_eq_expect, prob_eq_expect, prob_eq_expect]
  refine Eq.trans ?_ (P.expect_independent (S := S) (T := T) ?_ ?_ h)
  · refine P.expect_congr fun ω => ?_
    by_cases hω : A ω <;> simp [hω]
  · intro ω η he
    simp [ha ω η he]
  · intro ω η he
    simp [hb ω η he]

end RuskeySavage.FinProd
