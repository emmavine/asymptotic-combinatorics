module

public import SpectralFactors.Bipartite.Statement

@[expose] public section

/-! Reduction to a local counting inequality and a palette injection. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

/-- Lower bound supplied by the different indexed partitions. -/
def Merge : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] {G : Edges V}
    {d : ℕ} {r : I → ℕ} {ℱ : Finset (I → Edges V)},
    (∑ i, r i) = d → (∀ F ∈ ℱ, Partition G r F) →
      (∑ F ∈ ℱ, ∏ i, col (F i) (r i)) ≤ col G d

def ProductEstimate : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [Nonempty I]
    {G : Edges V} {d : ℕ} {r : I → ℕ} {F : I → Edges V},
    Simple G → (∑ i, r i) = d → Partition G r F →
      exp ((Fintype.card V : ℝ) * d / 2 * (log d - log (Fintype.card I) - 2)) ≤
        ∏ i, (col (F i) (r i) : ℝ)

theorem assemble (hj : Merge) (hp : ProductEstimate) : PartitionBound := by
  intro V I _ _ _ G d r ℱ hs hd hf
  have hh := sum_le_sum (s := ℱ) (fun F hF => hp hs hd (hf F hF))
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (by exact_mod_cast hj hd hf)

theorem exists_of_bound (hb : PartitionBound) {V I : Type}
    [Fintype V] [Fintype I] [Nonempty I] {G : Edges V} {d : ℕ}
    {r : I → ℕ} {ℱ : Finset (I → Edges V)}
    (hs : Simple G) (hd : (∑ i, r i) = d) (hf : ∀ F ∈ ℱ, Partition G r F)
    (hne : ℱ.Nonempty) : ∃ T, Factorization G d T := by
  have hp := card_pos.mpr hne
  have h : (0 : ℝ) < col G d := lt_of_lt_of_le (by positivity) (hb hs hd hf)
  have hc : 0 < col G d := by exact_mod_cast h
  obtain ⟨T,hT⟩ := card_pos.mp hc
  exact ⟨T,(mem_filter.mp hT).2⟩

end

end SpectralFactors.Bipartite
