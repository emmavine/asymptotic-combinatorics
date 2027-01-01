module

public import ProperPlex.Main

@[expose] public section

namespace ProperPlex
open Finset

noncomputable section

/-- Existence with a threshold depending only on the density and the number of parts. -/
theorem ordered_existence (α : ℝ) (ha : 0 < α) (m : ℕ) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        PartSizes α n (latinOK n) k → ∃ c, Partition (latin L) k c) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        PartSizes α ((n-1)/2) (steinerOK n) k → ∃ c, Partition (steiner B) k c) := by
  obtain ⟨N,hN,h⟩ := ordered_partitions α ha m hm 1 zero_lt_one
  exact ⟨N,hN,fun n hn => ⟨fun S hS k hk => ((h n hn).1 S hS k hk).1,
    fun B hB k hk => ((h n hn).2 B hB k hk).1⟩⟩

/-- Existence with a threshold depending only on the density. -/
theorem dense_existence (α : ℝ) (ha : 0 < α) (hu : α < 1/2) :
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : ℕ,
        Dense α n k → latinOK n k → ∃ s, Plex (latin L) k s) ∧
      (∀ B : System n, IsSteiner B → ∀ k : ℕ,
        Dense α ((n-1)/2) k → steinerOK n k → ∃ s, Plex (steiner B) k s) := by
  obtain ⟨N,hN,h⟩ := dense_plexes α ha hu 1 zero_lt_one
  exact ⟨N,hN,fun n hn => ⟨fun S hS k hk ho => ((h n hn).1 S hS k hk ho).1,
    fun B hB k hk ho => ((h n hn).2 B hB k hk ho).1⟩⟩

theorem odd_split : ∃ n₀ : ℕ, ∀ n ≥ n₀, Odd n → ∀ L : Square n, IsLatin L →
    ∃ s, Plex (latin L) ((n-1)/2) s ∧ Plex (latin L) ((n+1)/2) (univ \ s) := by
  obtain ⟨N,hN,h⟩ := dense_existence (1/4) (by norm_num) (by norm_num)
  refine ⟨N,fun n hn ho L hL => ?_⟩
  have hn9 := hN.trans hn
  have hi : (n : ℝ) ≤ 4 * (((n-1)/2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 4*((n-1)/2) by omega)
  have hj : 4 * (((n-1)/2 : ℕ) : ℝ) ≤ 3 * n := by
    exact_mod_cast (show 4*((n-1)/2) ≤ 3*n by omega)
  have hd : Dense (1/4) n ((n-1)/2) := by constructor <;> linarith
  obtain ⟨s,hs⟩ := (h n hn).1 L hL _ hd (Or.inl ho)
  refine ⟨s,hs,?_⟩
  rw [Nat.odd_iff] at ho
  rw [show (n+1)/2 = n-(n-1)/2 by omega]
  exact hs.complement hL.regular

end

end ProperPlex
