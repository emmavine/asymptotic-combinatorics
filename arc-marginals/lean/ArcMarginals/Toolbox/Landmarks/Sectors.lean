module

public import ArcMarginals.Toolbox.Landmarks.Frame
public import ArcMarginals.Common.Concentration
public import ArcMarginals.Common.EdgeIsoperimetry
public import ArcMarginals.Common.FiniteProbability
public import ArcMarginals.Common.Hypercube
public import ArcMarginals.Common.LocalLemma
public import ArcMarginals.Toolbox.Basic.Cube
public import ArcMarginals.Toolbox.CubePoincare
public import ArcMarginals.Toolbox.Defs.Tools
public import Mathlib
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Sectors: states and matchings
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Toolbox.Landmarks

open Finset SimpleGraph ArcMarginals Toolbox Matrix

noncomputable section

open scoped Classical

/-- A square bistochastic matrix (rows and columns indexed by two types) has a perfect matching in its
support. -/
lemma exists_matching {ρ χ : Type*} [Fintype ρ] [Fintype χ] [DecidableEq ρ] (W : ρ → χ → ℝ)
    (W0 : ∀ u v, 0 ≤ W u v) (row : ∀ u, ∑ v, W u v = 1) (col : ∀ v, ∑ u, W u v = 1) :
    ∃ h : ρ ≃ χ, ∀ u, W u (h u) ≠ 0 := by
  have card : Fintype.card ρ = Fintype.card χ := by
    have h1 : (Fintype.card ρ : ℝ) = ∑ u, ∑ v, W u v := by simp [row]
    have h2 : (Fintype.card χ : ℝ) = ∑ v, ∑ u, W u v := by simp [col]
    rw [sum_comm] at h1
    exact_mod_cast h1.trans h2.symm
  set e := Fintype.equivOfCardEq card with he
  set M : Matrix ρ ρ ℝ := Matrix.of fun u u' => W u (e u') with hM
  have hds : M ∈ doublyStochastic ℝ ρ := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun u u' => W0 _ _, fun u => ?_, fun u' => col _⟩
    change ∑ u', W u (e u') = 1
    rw [e.sum_comp (W u), row]
  obtain ⟨w, w0, w1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  obtain ⟨σ, _, hσ⟩ : ∃ σ ∈ (univ : Finset (Equiv.Perm ρ)), 0 < w σ := by
    by_contra h
    push Not at h
    have : ∑ σ, w σ ≤ 0 := sum_nonpos h
    rw [w1] at this
    linarith
  refine ⟨σ.trans e, fun u => ne_of_gt (lt_of_lt_of_le hσ ?_)⟩
  have h1 : M u (σ u) = ∑ τ : Equiv.Perm ρ, w τ * (τ.permMatrix ℝ) u (σ u) := by
    conv_lhs => rw [← hw]
    simp [Matrix.sum_apply]
  change w σ ≤ M u (σ u)
  rw [h1]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun τ _ => mul_nonneg (w0 τ) ?_) (mem_univ σ))
  · simp [PEquiv.toMatrix_apply]
  · simp only [PEquiv.toMatrix_apply]; split_ifs <;> norm_num

end

end Toolbox.Landmarks
