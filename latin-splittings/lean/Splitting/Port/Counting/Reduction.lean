module

/- Adapted from ProperPlex/Counting/Reduction.lean of the library ProperPlex. -/

public import Splitting.Statement
public import ProperPlex.Counting.Lower
public import ProperPlex.Targets.Consequences

@[expose] public section

/-! # Reduction of the count to products of positive probabilities -/

namespace ProperPlex
open Finset

theorem Sizes.positive {m ρ : ℕ} {α : ℝ} {ok : ℕ → Prop} {k : Fin m → ℕ}
    (h : Splitting.Sizes α ρ ok k) (ha : 0 < α) (hρ : 0 < ρ) (i : Fin m) : 0 < k i := by
  have h₁ := (h.2 i).1
  have h₂ : 0 < α * ρ := mul_pos ha (by exact_mod_cast hρ)
  exact_mod_cast h₂.trans_le h₁

def CentralProducts : Prop :=
  ∀ α : ℝ, 0 < α → ∀ m : ℕ, 2 ≤ m → ∀ η : ℝ, 0 < η →
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        Splitting.Sizes α n (latinOK n) k → ProductWitness (latin L) n k η) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        Splitting.Sizes α ((n - 1) / 2) (steinerOK n) k →
          ProductWitness (steiner B) ((n - 1) / 2) k η)

theorem ordered_of_products (h : CentralProducts) : Splitting.OrderedSplittings := by
  intro α hα m hm ε hε
  obtain ⟨N,hN,hc⟩ := h α hα m hm (ε/2) (by positivity)
  refine ⟨N,hN,fun n hn => ?_⟩
  have hn9 : 9 ≤ n := hN.trans hn
  constructor
  · intro L hL k hk
    have hρ : 0 < n := by omega
    exact ((hc n hn).1 L hL k hk).conclusion hε (latin_triples L) hL.regular hρ
      hk.1 (Sizes.positive hk hα hρ)
  · intro B hB k hk
    have hρ : 0 < (n-1)/2 := by omega
    exact ((hc n hn).2 B hB k hk).conclusion hε (triples.steiner_card hB)
      hB.regular hρ hk.1 (Sizes.positive hk hα hρ)

end ProperPlex
