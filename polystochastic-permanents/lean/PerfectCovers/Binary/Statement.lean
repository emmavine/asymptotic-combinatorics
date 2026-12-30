module

public import PerfectCovers.Groups.Statement

@[expose] public section

/-! A deterministic family of Latin squares of orders twice an odd integer. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

def HalfLower : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
    ∃ L : Square n, IsLatin L ∧ (1/2-δ)*latinTop n ≤ (count L n:ℝ)

namespace Binary

abbrev Layer (q : ℕ) := ZMod q × ZMod 2

def bit (q : ℕ) : Layer q := (0,1)

def step {q : ℕ} (S : Finset (ZMod q)) (s : ZMod q) : Layer q :=
  if s ∈ S then bit q else 0

def square {n q : ℕ} (a : Fin n ≃ Layer q) (S : Finset (ZMod q)) : Square n := fun i j =>
  a.symm (a i + a j + step S ((a j).1 - (a i).1))

def level (n d : ℕ) : ℝ := 1 - 4 * (d:ℝ) / n

def prediction (n d : ℕ) : ℝ := (1 - level n d ^ n) / 2

/-- An asymptotic formula whenever the number of selected shifts is small
relative to the order, with a threshold depending only on the requested error. -/
def Approximation : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, ∀ q : ℕ, Odd q → ∀ a : Fin n ≃ Layer q, ∀ S : Finset (ZMod q),
      4 * (S.card:ℝ) / n ≤ ε →
      |(count (square a S) n:ℝ) - prediction n S.card * latinTop n| ≤ δ * latinTop n

theorem bit_nonzero (q : ℕ) : bit q ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg Prod.snd h)

theorem step_empty (q : ℕ) (s : ZMod q) : step ∅ s = 0 := by simp [step]

theorem level_zero (n : ℕ) : level n 0 = 1 := by simp [level]

end Binary

end

end PerfectCovers
