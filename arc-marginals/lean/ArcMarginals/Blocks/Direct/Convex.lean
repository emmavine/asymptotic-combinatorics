module

public import ArcMarginals.Blocks.Direct.Statement
public import ArcMarginals.Realization.Theorem

@[expose] public section

/-!
# `lem:convex` with prescribed entries

The proof is that of `Realization.convex_exact`; the directions of perturbation vanish on the prescribed entries.
-/

set_option linter.unusedSectionVars false

namespace Blocks.Direct

open Finset Filter Topology Realization

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `lem:convex` in the space of the matrices which agree with `W` on the entries `Fix`: if every matrix near `W`
and equal to `W` there is approximately realized, exactly there, then `W` is exactly realized.
Copy of `Realization.convex_exact`. -/
theorem convex_exact_fix (Fix : V → V → Prop) (W : V → V → ℝ) (hW : Bistochastic W) (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hε : 0 ≤ ε)
    (hεδ : ε * (1 + δ) < δ) (P : Set (Equiv.Perm V → ℝ)) (hP : P ⊆ stdSimplex ℝ (Equiv.Perm V))
    (happ : ∀ U, Nbhd W U δ → (∀ x y, Fix x y → U x y = W x y) →
      ∃ π ∈ P, (∀ x y, |marg π x y - U x y| ≤ ε * U x y) ∧ ∀ x y, Fix x y → marg π x y = U x y) :
    ∃ ν ∈ closure (convexHull ℝ P), ∀ x y, marg ν x y = W x y := by
  have hsub : closure (convexHull ℝ P) ⊆ stdSimplex ℝ (Equiv.Perm V) :=
    closure_minimal (convexHull_min hP (convex_stdSimplex ℝ _)) (isClosed_stdSimplex ℝ _)
  have hcpt : IsCompact (closure (convexHull ℝ P)) :=
    (isCompact_stdSimplex ℝ _).of_isClosed_subset isClosed_closure hsub
  set K : Set (V → V → ℝ) := margL '' closure (convexHull ℝ P) with hK
  have hMc : Continuous (margL (V := V)) := LinearMap.continuous_of_finiteDimensional _
  suffices W ∈ K by
    obtain ⟨ν, hν, h⟩ := this
    exact ⟨ν, hν, fun x y => by rw [← margL_apply, h]⟩
  by_contra hWK
  have hKconv : Convex ℝ K := ((convex_convexHull ℝ P).closure).linear_image margL
  have hKclosed : IsClosed K := (hcpt.image hMc).isClosed
  obtain ⟨Λ, u, hΛW, hΛK⟩ := geometric_hahn_banach_point_closed hKconv hKclosed hWK
  -- the directions: supported on `W`, zero row and column sums, relative size at most one
  set Z : Set (V → V → ℝ) := {F | (∀ x, ∑ y, F x y = 0) ∧ (∀ y, ∑ x, F x y = 0) ∧
    (∀ x y, |F x y| ≤ W x y) ∧ ∀ x y, Fix x y → F x y = 0} with hZ
  have hZ0 : (0 : V → V → ℝ) ∈ Z := ⟨by simp, by simp, fun x y => by simpa using hW.nonneg x y,
    fun _ _ _ => rfl⟩
  have hZc : IsCompact Z := by
    have hbox : IsCompact (Set.pi Set.univ fun x => Set.pi Set.univ fun y => Set.Icc (-W x y) (W x y)) :=
      isCompact_univ_pi fun x => isCompact_univ_pi fun y => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ fun F hF x _ y _ => abs_le.1 (hF.2.2.1 x y)
    have e : Z = (⋂ x, {F : V → V → ℝ | ∑ y, F x y = 0}) ∩ (⋂ y, {F | ∑ x, F x y = 0}) ∩
        (⋂ x, ⋂ y, {F | |F x y| ≤ W x y}) ∩ ⋂ x, ⋂ y, {F | Fix x y → F x y = 0} := by
      ext F; simp [hZ, and_assoc]
    rw [e]
    have hc : ∀ x y : V, Continuous fun F : V → V → ℝ => F x y := fun x y =>
      (continuous_apply y).comp (continuous_apply x)
    refine ((IsClosed.inter (isClosed_iInter fun x => ?_) (isClosed_iInter fun y => ?_)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le (hc x y).abs continuous_const)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    · exact isClosed_eq (continuous_finsetSum _ fun y _ => hc x y) continuous_const
    · exact isClosed_eq (continuous_finsetSum _ fun x _ => hc x y) continuous_const
    · by_cases h : Fix x y
      · simp only [h, true_implies]
        exact isClosed_eq (hc x y) continuous_const
      · simp [h]
  obtain ⟨F, hF, hmin⟩ := hZc.exists_isMinOn ⟨0, hZ0⟩ Λ.continuous.continuousOn
  set s : ℝ := -Λ F with hs
  have hs0 : 0 ≤ s := by
    have : Λ F ≤ Λ 0 := hmin hZ0
    rw [map_zero] at this
    linarith
  -- the dual norm bounds `Λ` on `Z`
  have hdual : ∀ G : V → V → ℝ, ∀ c : ℝ, 0 ≤ c → (∀ x, ∑ y, G x y = 0) → (∀ y, ∑ x, G x y = 0) →
      (∀ x y, |G x y| ≤ c * W x y) → (∀ x y, Fix x y → G x y = 0) → Λ G ≤ c * s := by
    intro G c hc h1 h2 h3 h4'
    rcases hc.eq_or_lt with rfl | hc'
    · have : G = 0 := by
        funext x y
        simpa using abs_nonpos_iff.1 (by simpa using h3 x y)
      simp [this]
    have hmem : (-c⁻¹) • G ∈ Z := by
      refine ⟨fun x => ?_, fun y => ?_, fun x y => ?_, fun x y h => by simp [h4' x y h]⟩
      · simp [← mul_sum, h1 x]
      · simp [← mul_sum, h2 y]
      · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hc']
        rw [inv_mul_le_iff₀ hc']
        exact h3 x y
    have : Λ F ≤ Λ ((-c⁻¹) • G) := hmin hmem
    rw [map_smul, smul_eq_mul, neg_mul] at this
    have h4 : c⁻¹ * Λ G ≤ s := by rw [hs]; linarith
    rwa [inv_mul_le_iff₀ hc'] at h4
  set U : V → V → ℝ := W + δ • F with hU
  have hUapp : ∀ x y, U x y = W x y + δ * F x y := fun x y => by simp [hU]
  have hFW : ∀ x y, |δ * F x y| ≤ δ * W x y := fun x y => by
    rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (hF.2.2.1 x y) hδ
  have hNb : Nbhd W U δ := by
    refine ⟨⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩, fun x y => ?_⟩
    · rw [hUapp]
      have h1 := (abs_le.1 (hFW x y)).1
      have h2 := mul_le_mul_of_nonneg_right hδ1.le (hW.nonneg x y)
      linarith
    · simp only [hUapp, sum_add_distrib, ← mul_sum, hF.1, hW.row, mul_zero, add_zero]
    · simp only [hUapp, sum_add_distrib, ← mul_sum, hF.2.1, hW.col, mul_zero, add_zero]
    · rw [hUapp, add_sub_cancel_left]; exact hFW x y
  have hUfix : ∀ x y, Fix x y → U x y = W x y := fun x y h => by
    rw [hUapp, hF.2.2.2 x y h, mul_zero, add_zero]
  obtain ⟨π, hπ, hm, hm0⟩ := happ U hNb hUfix
  have hπ1 : ∑ σ, π σ = 1 := (hP hπ).2
  set G : V → V → ℝ := margL π - U with hG
  have hGapp : ∀ x y, G x y = marg π x y - U x y := fun x y => by simp [hG, margL_apply]
  have hG1 : Λ G ≤ ε * (1 + δ) * s := by
    refine hdual G _ (by positivity) (fun x => ?_) (fun y => ?_) (fun x y => ?_) fun x y h => by
      rw [hGapp, hm0 x y h, sub_self]
    · simp only [hG, Pi.sub_apply, sum_sub_distrib, marg_row hπ1, hNb.bisto.row, sub_self]
    · simp only [hG, Pi.sub_apply, sum_sub_distrib, marg_col hπ1, hNb.bisto.col, sub_self]
    · rw [hGapp]
      refine (hm x y).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hNb.upper x y) hε
  have hsplit : margL π = W + δ • F + G := by rw [hG, ← hU]; abel
  have hmemK : margL π ∈ K := ⟨π, subset_closure (subset_convexHull ℝ P hπ), rfl⟩
  have h1 : Λ W < Λ (margL π) := hΛW.trans (hΛK _ hmemK)
  rw [hsplit, map_add, map_add, map_smul, smul_eq_mul] at h1
  have h2 : δ * Λ F = -(δ * s) := by rw [hs]; ring
  have h3 : ε * (1 + δ) * s ≤ δ * s := mul_le_mul_of_nonneg_right hεδ.le hs0
  linarith

end Blocks.Direct
