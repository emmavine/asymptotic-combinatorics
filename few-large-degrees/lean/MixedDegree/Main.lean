module

public import MixedDegree.Final
public import BoundedDegree.LargeColours.Main

@[expose] public section

/-!
# One theorem containing the earlier forms `TheoremA` and `TheoremB`

Factorizations of `K_N` whose degrees are bounded by `Δ`, apart from a few exceptions: the asymptotic formula holds if
either at most two degrees exceed `Δ` (with any values), or the degrees exceeding `Δ`, one of them set aside (of any
value), have a sum at most `2 N^(1/150)`.
-/

namespace MixedDegree

open Finset BoundedDegree

/-- **Main theorem.** -/
theorem theoremMain : TheoremMain := by
  intro Δ ε hε
  obtain ⟨N₁, hC⟩ := theoremC_wide_of mixedSecondMoment localEstimate Δ ε hε
  obtain ⟨N₂, hB⟩ := theoremB_of_local localEstimate Δ ε hε
  refine ⟨max (max N₁ N₂) 1, fun N hN r d hd h => ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  rcases h with h | ⟨L, hL, hs⟩
  · by_cases hlarge : ∀ i ∈ univ.filter fun i => Δ < d i, (N : ℝ) ^ ((1 : ℝ) / 200) ≤ d i
    · exact hB N hN₂ r d hd _ h hlarge fun i hi => not_lt.1 fun h' => hi (mem_filter.2 ⟨mem_univ _, h'⟩)
    · push Not at hlarge
      obtain ⟨i₀, hi₀, hlt⟩ := hlarge
      refine hC N hN₁ r d hd ((univ.filter fun i => Δ < d i).erase i₀) ?_ ?_
      · rw [card_erase_of_mem hi₀]; omega
      · rw [sdiff_erase hi₀, sdiff_self, bot_eq_empty, insert_empty_eq, sum_singleton]
        have h1 : (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) ^ ((1 : ℝ) / 150) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have h2 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 150) := Real.rpow_nonneg (by positivity) _
        linarith
  · exact hC N hN₁ r d hd L hL (hs.trans_eq (two_mul _).symm)

/-- The form with a set of at most two exceptional colours: if both exceed `N^(1/150)`, no other degree exceeds `Δ`. -/
theorem theoremMain_two_exceptions (hM : TheoremMain) :
    ∀ Δ : ℕ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d →
      ∀ L : Finset (Fin r), L.card ≤ 2 →
        (((∑ i ∈ (univ.filter fun i => Δ < d i) \ L, d i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 150)) →
        (L.card = 2 → (∀ i ∈ L, (N : ℝ) ^ ((1 : ℝ) / 150) < d i) → ∀ i ∉ L, d i ≤ Δ) →
          |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε := by
  intro Δ ε hε
  obtain ⟨N₀, h⟩ := hM Δ ε hε
  refine ⟨N₀, fun N hN r d hd L hL hs hbig => h N hN r d hd ?_⟩
  have x0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 150) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h1 : L.card ≤ 1
  · exact Or.inr ⟨L, h1, by linarith⟩
  have h2 : L.card = 2 := by omega
  by_cases hall : ∀ i ∈ L, (N : ℝ) ^ ((1 : ℝ) / 150) < d i
  · refine Or.inl (le_trans (card_le_card fun i hi => ?_) hL)
    by_contra hiL
    exact absurd (hbig h2 hall i hiL) (not_le.2 (mem_filter.1 hi).2)
  push Not at hall
  obtain ⟨i₀, hi₀, hle⟩ := hall
  refine Or.inr ⟨L.erase i₀, by rw [card_erase_of_mem hi₀]; omega, ?_⟩
  have hsub : (univ.filter fun i => Δ < d i) \ L.erase i₀ ⊆ insert i₀ ((univ.filter fun i => Δ < d i) \ L) := by
    intro i hi
    obtain ⟨hf, he⟩ := mem_sdiff.1 hi
    by_cases hii : i = i₀
    · exact mem_insert.2 (Or.inl hii)
    · exact mem_insert_of_mem (mem_sdiff.2 ⟨hf, fun hL' => he (mem_erase.2 ⟨hii, hL'⟩)⟩)
  have hn : i₀ ∉ (univ.filter fun i => Δ < d i) \ L := fun h => (mem_sdiff.1 h).2 hi₀
  have h3 := sum_le_sum_of_subset (f := d) hsub
  rw [sum_insert hn] at h3
  have h4 : ((∑ i ∈ (univ.filter fun i => Δ < d i) \ L.erase i₀, d i : ℕ) : ℝ)
      ≤ (d i₀ : ℝ) + ((∑ i ∈ (univ.filter fun i => Δ < d i) \ L, d i : ℕ) : ℝ) := by exact_mod_cast h3
  linarith

/-- The main theorem contains `TheoremC`. -/
theorem theoremC_of_theoremMain (hM : TheoremMain) : TheoremC := by
  intro Δ ε hε
  obtain ⟨N₀, h⟩ := hM Δ ε hε
  refine ⟨N₀, fun N hN r d hd L hL hs => h N hN r d hd (Or.inr ⟨L, hL, hs.trans ?_⟩)⟩
  exact le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The main theorem contains theorem A. -/
theorem theoremA_of_theoremMain (hM : TheoremMain) : TheoremA :=
  theoremA_of_theoremC (theoremC_of_theoremMain hM)

/-- The main theorem contains theorem B (current version). -/
theorem theoremB_of_theoremMain (hM : TheoremMain) : TheoremB := by
  intro Δ ε hε
  obtain ⟨N₀, h⟩ := hM Δ ε hε
  refine ⟨N₀, fun N hN r d hd L hL _ hsmall => h N hN r d hd (Or.inl (le_trans (card_le_card fun i hi => ?_) hL))⟩
  by_contra hiL
  exact absurd (hsmall i hiL) (not_le.2 (mem_filter.1 hi).2)

end MixedDegree
