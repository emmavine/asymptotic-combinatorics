module

public import ArcMarginals.Realization.Steps
public import ArcMarginals.Toolbox.Landmarks.Sectors

@[expose] public section

/-!
# The law of a random matching of one block
-/

set_option linter.unusedSectionVars false

namespace Realization.Reduction

open Finset Filter Topology Matrix

/-- What the reduction uses of the law of a matching of the block `V`. -/
structure SectorLaw {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ]
    (D εn L : ℝ) (n : ℕ) (V : ρ → χ → ℝ) (ν : (ρ ≃ χ) → ℝ) : Prop where
  nonneg : ∀ h, 0 ≤ ν h
  sum_one : ∑ h, ν h = 1
  supp : ∀ h, ν h ≠ 0 → ∀ u, V u (h u) ≠ 0
  marginal : ∀ u v, |prob ν (fun h => h u = v) - V u v| ≤ εn * V u v
  density : ∀ h, ν h ≤ Real.exp ((1 + εn) * Fintype.card ρ) * ∏ u, V u (h u)
  conc : ∀ d : ℕ, (d : ℝ) ≤ Real.exp ((n : ℝ) ^ (D + 1)) → ∀ A : ρ → χ → Matrix (Fin d) (Fin d) ℝ,
    (∀ u v, (A u v).PosSemidef ∧ ((n : ℝ) ^ (-L) • 1 - A u v).PosSemidef) →
    (1 - ∑ u, ∑ v, V u v • A u v).PosSemidef →
    prob ν (fun h => ¬ ((10 : ℝ) • 1 - ∑ u, A u (h u)).PosSemidef) ≤ Real.exp (-(n : ℝ) ^ (D + 2))

theorem sector_laws (hSC : StepCouplings) {a B D : ℝ} (ha : 0 < a) (ha1 : a < 1) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (nn : ℕ → ℕ) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ L : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ρ χ : Type) [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] (V : ρ → χ → ℝ),
      SectorData a B D 1 nn n V → ∃ ν, SectorLaw D (ε n) L n V ν := by
  classical
  obtain ⟨C₂, c, -, -, h⟩ := hSC
  obtain ⟨C₁, h⟩ := h a B D ha ha1 hB hD
  obtain ⟨ε, hε, Lm, nm, n₀, h⟩ := h 1 one_pos nn 1 le_rfl
  refine ⟨ε, hε, Lm (D + 1) (D + 2), max n₀ (nm (D + 1) (D + 2)), fun n hn ρ χ _ _ _ _ V hV => ?_⟩
  obtain ⟨μ, K, Us, near, h1, h2, -, -, -, -, -, -, -, -, hm, hd, hc⟩ :=
    h n (le_trans (le_max_left _ _) hn) ρ χ V hV
  set Z := ∑ h' ∈ univ.filter (fun h' : ρ ≃ χ => ∀ u, V u (h' u) ≠ 0), μ h' with hZ
  have Zpos : 0 < Z := by
    obtain ⟨g, hg⟩ := Toolbox.Landmarks.exists_matching V hV.bisto.nonneg hV.bisto.row hV.bisto.col
    exact lt_of_lt_of_le (h2 g hg)
      (single_le_sum (f := μ) (fun x _ => h1 x) (mem_filter.2 ⟨mem_univ _, hg⟩))
  have e : ∀ g, muHat V μ g = (if ∀ u, V u (g u) ≠ 0 then μ g else 0) / Z := fun g => by
    simp only [muHat, ← hZ]
  refine ⟨muHat V μ, ?_, ?_, ?_, hm, hd, fun d hd' A hA hs => ?_⟩
  · intro g
    rw [e]
    refine div_nonneg ?_ Zpos.le
    split_ifs
    exacts [h1 g, le_rfl]
  · simp only [e]
    rw [← sum_div, ← sum_filter, ← hZ, div_self Zpos.ne']
  · intro g hg
    by_contra hs
    exact hg (by rw [e, if_neg hs, zero_div])
  · exact hc (D + 1) (D + 2) (le_trans (le_max_right _ _) hn) d hd' A hA hs

end Realization.Reduction
