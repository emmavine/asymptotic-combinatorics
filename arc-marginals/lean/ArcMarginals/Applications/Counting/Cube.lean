module

public import ArcMarginals.Applications.Counting.Graphs
public import ArcMarginals.Realization.CubeAdmissible

@[expose] public section

/-!
# Hamiltonian cycles of the hypercube

For large `n` the hypercube `Q_n` has at least `((1 - o(1)) n / e) ^ (2 ^ n)` oriented Hamiltonian circuits, and carries
a probability law on Hamiltonian cycles in which every edge has probability `2 / n`.
-/

set_option linter.unusedSectionVars false

namespace Applications.Counting

open Finset Filter Topology Realization Realization.Cube ArcMarginals Toolbox Toolbox.Proofs SimpleGraph

open Classical in
lemma cube_regular (n : ℕ) : (Q n).IsRegularOfDegree n := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  have e : (Q n).neighborFinset x = univ.image fun j : Fin n => fl j x := by
    ext y
    simp only [mem_neighborFinset, mem_image, mem_univ, true_and]
    rw [adj_iff_flip]
    exact exists_congr fun j => eq_comm
  rw [e, card_image_of_injective _ (fl_injective x), card_univ, Fintype.card_fin]

open Classical in
lemma cubeW_eq_walkW (n : ℕ) : cubeW n = walkW (Q n).Adj n := rfl

open Classical in
/-- **Hypercube.** There is `δ n → 0` such that for all large `n`: `Q_n` has at least
`((1 - δ n) n / e) ^ (2 ^ n)` oriented Hamiltonian circuits, at least half as many Hamiltonian cycles, and
a law on Hamiltonian cycles using every edge with probability `2 / n`. -/
theorem cube_hamiltonian_cycles :
    ∃ n₀ : ℕ, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n ≥ n₀,
      ((1 - δ n) * n / Real.exp 1) ^ 2 ^ n ≤ ((hamCircuits (cubeW n)).card : ℝ) ∧
      ((1 - δ n) * n / Real.exp 1) ^ 2 ^ n / 2 ≤ ((hamEdgeSets (Q n)).ncard : ℝ) ∧
      ∃ ν : Equiv.Perm (V n) → ℝ, CircuitLaw (cubeW n) ν ∧
        (∀ x y, marg ν x y = cubeW n x y) ∧
        ∀ x y, (Q n).Adj x y → prob ν (fun σ => σ x = y ∨ σ y = x) = 2 / n := by
  obtain ⟨n₀, δ, hδ, h⟩ := hamiltonian_of_admissible (1 / 4) 1 1 (by norm_num) (by norm_num) le_rfl
    le_rfl cubeNN
  refine ⟨max n₀ 2, δ, hδ, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hc := h n ((le_max_left _ _).trans hn) (V n) (Q n) n 2 cubeCls (cube_regular n)
    (cube_admissible hn2)
  have hN : Fintype.card (V n) = 2 ^ n := by simp [V]
  obtain ⟨-, h1, h2, ν, hν, hm, he⟩ := hc
  rw [hN] at h1 h2
  refine ⟨h1, h2, ν, hν, fun x y => ?_, he⟩
  by_cases ha : (Q n).Adj x y
  · rw [hm x y ha]; exact (if_pos ha).symm
  · rw [show cubeW n x y = 0 from if_neg ha]
    refine sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · by_contra hz
      have h3 := (hν.supp σ hz).2 x
      rw [hσ] at h3
      exact h3 (if_neg ha)
    · rfl

end Applications.Counting
