module

public import RuskeySavage.Foundations.Definitions

@[expose] public section

/-!
# Number of vertices of a subcube
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RuskeySavage
namespace Subcubes

open Finset SimpleGraph

section Fibers

variable {n : ℕ} {D : Finset (Fin n)}

lemma card_fiber {y : V n} (hy : IsIndex D y) :
    (univ.filter (fun v : V n => proj D v = y)).card = 2 ^ D.card := by
  rw [← card_powerset]
  refine card_nbij' (fun v => D.filter (fun i => v i = true))
    (fun S => fun i => if i ∈ S then true else y i) ?_ ?_ ?_ ?_
  · intro v _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact filter_subset _ _
  · intro S hS
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    funext i; simp only [proj]
    by_cases h1 : i ∈ D
    · simp [h1, hy i h1]
    · simp [h1, show i ∉ S from fun h => h1 (hS h)]
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    funext i
    simp only [mem_filter]
    by_cases h1 : i ∈ D
    · by_cases h2 : v i = true
      · simp [h1, h2]
      · have : v i = false := by simpa using h2
        simp [h1, this, hy i h1]
    · have : proj D v i = v i := by simp [proj, h1]
      simp [h1, ← hv, this]
  · intro S hS
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      rw [if_neg h3, hy i h1] at h2
      exact Bool.false_ne_true h2
    · intro h; exact ⟨hS h, by simp [h]⟩

end Fibers

end Subcubes
end RuskeySavage
