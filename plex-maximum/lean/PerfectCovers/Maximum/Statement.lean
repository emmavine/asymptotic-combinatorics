module

public import PerfectCovers.Stability.Statement

@[expose] public section

/-! Intermediary bounds for the maximum and for exceptional orders. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Maximum

variable {n : ℕ} {L A : Square n}

def UniversalUpper : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ L : Square n, IsLatin L → (count L n:ℝ) ≤ (1+δ)*latinTop n

def NearExample : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Odd n ∨ 4 ∣ n →
    ∃ L : Square n, IsLatin L ∧ (1-δ)*latinTop n ≤ (count L n:ℝ)

def ExceptionalLower : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
    ∃ L : Square n, IsLatin L ∧ (1/2-δ)*latinTop n ≤ (count L n:ℝ)

def ExceptionalUpper : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
    ∀ L : Square n, IsLatin L → (count L n:ℝ) ≤ (1/2+δ)*latinTop n

def HalfMaximum : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 → MaximumAt n (1/2) δ

theorem classes (n : ℕ) (h : ¬ n % 4 = 2) : Odd n ∨ 4 ∣ n := by
  rw [Nat.odd_iff]
  omega

theorem zero_distance (h : editDistance L A = 0) : L = A := by
  have he := card_eq_zero.mp h
  funext x y
  by_contra ht
  have hm : (x,y) ∈ editSet L A := mem_filter.mpr ⟨mem_univ _,ht⟩
  rw [he] at hm
  exact notMem_empty _ hm

theorem order_examples : (6:ℕ) % 4 = 2 ∧ Odd (3:ℕ) ∧ (4:ℕ) ∣ 8 := by
  exact ⟨rfl,⟨1,rfl⟩,⟨2,rfl⟩⟩

end Maximum

end

end PerfectCovers
