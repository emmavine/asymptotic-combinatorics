module

public import ProperPlex.Counting.Lower
public import ProperPlex.Targets.Consequences

@[expose] public section

namespace ProperPlex
open Finset

/-- The outstanding analytic assertion, phrased entirely in terms of finite products. -/
def CentralProducts : Prop :=
  ∀ α : ℝ, 0 < α → ∀ m : ℕ, 2 ≤ m → ∀ η : ℝ, 0 < η →
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        PartSizes α n (latinOK n) k → ProductWitness (latin L) n k η) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        PartSizes α ((n - 1) / 2) (steinerOK n) k →
          ProductWitness (steiner B) ((n - 1) / 2) k η)

theorem ordered_of_products (h : CentralProducts) : OrderedPartitions := by
  intro α hα m hm ε hε
  obtain ⟨N,hN,hc⟩ := h α hα m hm (ε/2) (by positivity)
  refine ⟨N,hN,fun n hn => ?_⟩
  have hn9 : 9 ≤ n := hN.trans hn
  constructor
  · intro L hL k hk
    have hρ : 0 < n := by omega
    exact ((hc n hn).1 L hL k hk).conclusion hε (latin_triples L) hL.regular hρ
      hk.1 (hk.positive hα hρ)
  · intro B hB k hk
    have hρ : 0 < (n-1)/2 := by omega
    exact ((hc n hn).2 B hB k hk).conclusion hε (triples.steiner_card hB)
      hB.regular hρ hk.1 (hk.positive hα hρ)

theorem all_of_products (h : CentralProducts) :
    OrderedPartitions ∧ DensePlexes ∧ Pula ∧ LatinObstruction ∧ SteinerObstruction := by
  have hp := ordered_of_products h
  have hd := dense_of_ordered hp
  exact ⟨hp,hd,pula_of_dense hd,latin_obstruction,steiner_obstruction⟩

end ProperPlex
