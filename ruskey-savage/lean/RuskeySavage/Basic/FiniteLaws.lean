module

public import RuskeySavage.Foundations

@[expose] public section

/-!
# Finite laws

We reuse `RuskeySavage.FinDist` (`Foundations/FiniteProbability.lean`): a finite support and nonnegative masses of sum
one. We add the expectation and the joint realization of two events.
-/

set_option linter.deprecated false

namespace Combined

open Finset RuskeySavage

variable {β : Type*} (μ : FinDist β)

/-- Expectation under a law with finite support. -/
noncomputable def expec (f : β → ℝ) : ℝ := ∑ b ∈ μ.supp, μ.w b * f b

lemma prob_nonneg (A : β → Prop) : 0 ≤ μ.prob A := by
  classical
  unfold FinDist.prob
  refine sum_nonneg fun b hb => ?_
  split_ifs
  · exact μ.w_nonneg b hb
  · exact le_rfl

lemma prob_mono {A B : β → Prop} (h : ∀ b ∈ μ.supp, A b → B b) : μ.prob A ≤ μ.prob B := by
  classical
  unfold FinDist.prob
  refine sum_le_sum fun b hb => ?_
  by_cases hA : A b
  · rw [if_pos hA, if_pos (h b hb hA)]
  · rw [if_neg hA]; split_ifs
    · exact μ.w_nonneg b hb
    · exact le_rfl

lemma prob_or_le (A B : β → Prop) : μ.prob (fun b => A b ∨ B b) ≤ μ.prob A + μ.prob B := by
  classical
  unfold FinDist.prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  have := μ.w_nonneg b hb
  by_cases hA : A b <;> by_cases hB : B b <;> simp [hA, hB, this]

lemma prob_true : μ.prob (fun _ => True) = 1 := by
  classical
  unfold FinDist.prob
  simp [μ.w_sum]

/-- Check: the probability is the expectation of the indicator. -/
theorem prob_eq_expec (A : β → Prop) [DecidablePred A] :
    μ.prob A = expec μ (fun b => if A b then 1 else 0) := by
  unfold FinDist.prob expec
  refine sum_congr rfl fun b _ => ?_
  by_cases h : A b <;> simp [h]

/-- If the two failure probabilities have sum less than one, both events hold together in some state of the
support. -/
theorem exists_both {A B : β → Prop} (h : μ.prob (fun b => ¬ A b) + μ.prob (fun b => ¬ B b) < 1) :
    ∃ b ∈ μ.supp, A b ∧ B b := by
  by_contra hn
  push Not at hn
  have : (1 : ℝ) ≤ μ.prob (fun b => ¬ A b ∨ ¬ B b) := by
    rw [← prob_true μ]
    refine prob_mono μ fun b hb _ => ?_
    by_cases hA : A b
    · exact Or.inr (hn b hb hA)
    · exact Or.inl hA
  linarith [prob_or_le μ (fun b => ¬ A b) (fun b => ¬ B b)]

/-- Law concentrated at one point. -/
def dirac (b : β) : FinDist β where
  supp := {b}
  w := fun _ => 1
  w_nonneg := fun _ _ => zero_le_one
  w_sum := by simp

lemma dirac_prob (b : β) (A : β → Prop) [Decidable (A b)] :
    (dirac b).prob A = if A b then 1 else 0 := by
  unfold FinDist.prob dirac
  rw [sum_singleton]
  by_cases h : A b <;> simp [h]

lemma dirac_expec (b : β) (f : β → ℝ) : expec (dirac b) f = f b := by
  simp [expec, dirac]

end Combined
