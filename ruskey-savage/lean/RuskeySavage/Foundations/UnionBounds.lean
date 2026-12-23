module

public import RuskeySavage.Foundations.FiniteProbability

@[expose] public section

/-!
# Union bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RuskeySavage

open Finset SimpleGraph

namespace UnionBounds

section GenProb

variable (P : FinProd)

lemma prob_eq' (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = ∑ ω, if A ω then P.weight ω else 0 := by
  unfold FinProd.prob
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

lemma prob_mono_ae {A B : P.Outcome → Prop} (h : ∀ ω, P.weight ω ≠ 0 → A ω → B ω) :
    P.prob A ≤ P.prob B := by
  classical
  rw [prob_eq', prob_eq']
  refine sum_le_sum fun ω _ => ?_
  by_cases hw : P.weight ω = 0
  · simp [hw]
  by_cases hA : A ω
  · rw [ite_eq_left hA, ite_eq_left (h ω hw hA)]
  · rw [ite_eq_right hA]; split_ifs; exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_or_le (A B : P.Outcome → Prop) :
    P.prob (fun ω => A ω ∨ B ω) ≤ P.prob A + P.prob B := by
  classical
  rw [prob_eq', prob_eq', prob_eq', ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := P.weight_nonneg ω
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, this]

lemma prob_exists_le {α : Type*} (s : Finset α) (A : α → P.Outcome → Prop) :
    P.prob (fun ω => ∃ a ∈ s, A a ω) ≤ ∑ a ∈ s, P.prob (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, sum_empty]
    unfold FinProd.prob; simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    calc P.prob (fun ω => ∃ b ∈ insert a s, A b ω)
        = P.prob (fun ω => A a ω ∨ ∃ b ∈ s, A b ω) := by
          congr 1; funext ω; simp [Finset.mem_insert]
      _ ≤ P.prob (A a) + P.prob (fun ω => ∃ b ∈ s, A b ω) := prob_or_le P _ _
      _ ≤ _ := by linarith [ih]

end GenProb

end UnionBounds

end RuskeySavage
