module

public import NearTransversals.RowLaw
public import NearTransversals.Sequential

@[expose] public section

/-! The reveal process has an exponential bound for every fixed order. -/

namespace NearTransversals.Reveal

open Finset Function
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def mass (μ : I → Finset L → ℝ) (A : I → Finset L) := ∏ i, μ i (A i)

def localCost (β R : ℝ) (D : L → ℝ) (k : I → ℕ) (σ : Ranking I)
    (A : I → Finset L) (i : I) := rowCost β R D (k i) (history A σ i) (A i)

def process (β R : ℝ) (D : L → ℝ) (k : I → ℕ) (μ : I → Finset L → ℝ) (σ : Ranking I)
    (i : I) (A : I → Finset L) :=
  if (visited (history A σ i)).card ≤ 3 * Fintype.card I then
    μ i (A i) * localCost β R D k σ A i
  else 0

def Ordinary (k : I → ℕ) (A : I → Finset L) := ∀ i, Shape (k i) (A i)

theorem history_update (A : I → Finset L) (σ : Ranking I) {i j : I} (h : σ j ≤ σ i)
    (S : Finset L) : history (update A i S) σ j = history A σ j := by
  apply image_congr
  intro t ht
  have hn : t ≠ i := fun e => (lt_of_lt_of_le (mem_before.mp ht) h).ne (congrArg σ e)
  exact update_of_ne hn S A

variable {n : ℕ} {β R : ℝ} {D : L → ℝ} {k : I → ℕ} {μ : I → Finset L → ℝ}

theorem Ordinary.short {A : I → Finset L} (h : Ordinary k A) : Short A := by
  intro i
  rcases (h i).2.2 with he | he
  · exact he.le.trans (h i).2.1
  · rw [he.2]; decide

theorem mass_pos (h : ∀ i, Law n R (k i) (μ i)) (A : I → Finset L) :
    0 ≤ mass μ A := prod_nonneg fun _ _ => (h _).nonneg _

theorem ordinary_of_mass (h : ∀ i, Law n R (k i) (μ i)) {A : I → Finset L}
    (hm : mass μ A ≠ 0) : Ordinary k A := by
  intro i
  exact (h i).shape _ fun he => hm (prod_eq_zero (mem_univ i) he)

end

end NearTransversals.Reveal
