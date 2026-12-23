module

public import RuskeySavage.Foundations.Brouwer.Simplex

@[expose] public section

/-!
# Brouwer's theorem on the unit ball of the norm `ℓ¹`
-/

open Finset Sum

noncomputable section

namespace RuskeySavage

namespace Brouwer

variable {I : Type} [Fintype I]

abbrev Signed (I : Type) := Option (I ⊕ I)

def project (y : Simplex (Signed I)) (i : I) :=
  y.val (some (inl i)) - y.val (some (inr i))

def splitMass (x : I → ℝ) : Signed I → ℝ
  | none => 1 - ∑ i, |x i|
  | some (inl i) => (|x i| + x i) / 2
  | some (inr i) => (|x i| - x i) / 2

lemma project_bound (y : Simplex (Signed I)) : ∑ i, |project y i| ≤ 1 := by
  have he := y.2.2
  rw [Fintype.sum_option, Fintype.sum_sum_type, ← sum_add_distrib] at he
  rw [← he]
  refine le_add_of_nonneg_of_le (y.2.1 _) (sum_le_sum fun i _ => ?_)
  rw [project]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (y.2.1 _), abs_of_nonneg (y.2.1 _) ])

lemma split_mem {x : I → ℝ} (h : ∑ i, |x i| ≤ 1) :
    (∀ a, 0 ≤ splitMass x a) ∧ ∑ a, splitMass x a = 1 := by
  constructor
  · rintro (_ | (i | i))
    · exact sub_nonneg.mpr h
    · exact div_nonneg (by linarith [neg_le_abs (x i)]) (by norm_num)
    · exact div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)
  · rw [Fintype.sum_option, Fintype.sum_sum_type, ← sum_add_distrib]
    simp only [splitMass, show ∀ a : ℝ, (|a| + a) / 2 + (|a| - a) / 2 = |a| by intro; ring]
    ring

lemma project_split {x : I → ℝ} (h : ∑ i, |x i| ≤ 1) :
    project (I := I) ⟨splitMass x, split_mem h⟩ = x := by
  ext i
  simp only [project, splitMass]
  ring

lemma project_continuous : Continuous (project (I := I)) := by
  exact continuous_pi fun i => ((continuous_apply (some (inl i))).comp continuous_subtype_val).sub
    ((continuous_apply (some (inr i))).comp continuous_subtype_val)

lemma split_continuous : Continuous (splitMass (I := I)) := by
  refine continuous_pi ?_
  rintro (_ | (i | i)) <;> simp only [splitMass] <;> fun_prop

/-- **Brouwer's fixed point theorem** on the unit ball of the norm `ℓ¹`. -/
theorem ball (f : (I → ℝ) → I → ℝ)
    (hf : ContinuousOn f {x | ∑ i, |x i| ≤ 1})
    (hm : Set.MapsTo f {x | ∑ i, |x i| ≤ 1} {x | ∑ i, |x i| ≤ 1}) :
    ∃ x, ∑ i, |x i| ≤ 1 ∧ f x = x := by
  let g (y : Simplex (Signed I)) : Simplex (Signed I) :=
    ⟨splitMass (f (project y)), split_mem (hm (project_bound y))⟩
  have hg : Continuous g := (split_continuous.comp
    (hf.comp_continuous project_continuous project_bound)).subtype_mk _
  obtain ⟨y, hy⟩ := simplex g hg
  exact ⟨project y, project_bound y,
    (project_split (hm (project_bound y))).symm.trans (congrArg project hy)⟩

end Brouwer

end RuskeySavage
