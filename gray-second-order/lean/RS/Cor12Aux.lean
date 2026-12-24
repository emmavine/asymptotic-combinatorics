module

public import RS.Basic

/-!
# Finite probabilities and Hamming distance
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace FinProd

variable (P : FinProd)

lemma prob_eq (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = ∑ ω, if A ω then P.weight ω else 0 := by
  unfold prob
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

lemma prob_nonneg (A : P.Outcome → Prop) : 0 ≤ P.prob A := by
  classical
  rw [prob_eq]
  exact sum_nonneg fun ω _ => by split_ifs; exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_mono {A B : P.Outcome → Prop} (h : ∀ ω, A ω → B ω) : P.prob A ≤ P.prob B := by
  classical
  rw [prob_eq, prob_eq]
  refine sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · rw [if_pos hA, if_pos (h ω hA)]
  · rw [if_neg hA]
    split_ifs
    exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_eq_expect (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = P.expect (fun ω => if A ω then 1 else 0) := by
  rw [prob_eq]
  unfold expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

lemma expect_congr {f g : P.Outcome → ℝ} (h : ∀ ω, f ω = g ω) : P.expect f = P.expect g := by
  unfold expect
  simp [h]

end FinProd

section Hamming

variable {n : ℕ}

lemma hammingDist_flip_of_ne {u v : V n} {i : Fin n} (h : u i ≠ v i) :
    hammingDist (flip i u) v + 1 = hammingDist u v := by
  unfold hammingDist
  have hset : (univ.filter (fun k => flip i u k ≠ v k)) =
      (univ.filter (fun k => u k ≠ v k)).erase i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hk : k = i
    · subst hk
      rw [flip_apply_self]
      cases hu : u k <;> cases hv : v k <;> simp_all
    · rw [flip_apply_ne hk]
      simp [hk]
  have hmem : i ∈ univ.filter (fun k => u k ≠ v k) := by simp [h]
  rw [hset, card_erase_of_mem hmem]
  have := card_pos.2 ⟨i, hmem⟩
  omega

end Hamming

end RuskeySavage
