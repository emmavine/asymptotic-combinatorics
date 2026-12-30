module

public import NearTransversals.RowAverage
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

theorem process_sequential (h : ∀ i, Law n R (k i) (μ i))
    (b : Budget n (Fintype.card I) β R D) (σ : Ranking I) :
    Sequential σ 65536 (process β R D k μ σ) where
  nonneg i A := by
    unfold process
    split
    · exact mul_nonneg ((h i).nonneg _) (b.toCharge.row_pos _ _ _)
    · exact le_rfl
  past i j hij A S := by
    have hn : j ≠ i := fun e => hij.ne (congrArg σ e)
    simp only [process, localCost, history_update A σ hij.le, update_of_ne hn]
  bound i A := by
    have he (S : Finset L) := history_update A σ (i := i) le_rfl S
    simp only [process, localCost, he, update_self]
    by_cases hc : (visited (history A σ i)).card ≤ 3*Fintype.card I
    · simp only [if_pos hc]
      exact (h i).row_bound b (history_card _ _ _) hc
    · simp [hc]

theorem process_bound (h : ∀ i, Law n R (k i) (μ i))
    (b : Budget n (Fintype.card I) β R D) (σ : Ranking I) :
    ∑ A, mass μ A * (∏ i, localCost β R D k σ A i) ≤ 65536^Fintype.card I := by
  refine le_trans (le_of_eq ?_) ((process_sequential h b σ).sum (by norm_num))
  apply sum_congr rfl
  intro A _
  by_cases hp : mass μ A = 0
  · obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hp
    rw [hp, zero_mul, prod_eq_zero hi (show process β R D k μ σ i A = 0 by simp [process, he])]
  have hs := (ordinary_of_mass h hp).short
  rw [mass, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (if_pos (visited_card hs σ i)).symm

theorem average_process_bound (h : ∀ i, Law n R (k i) (μ i))
    (b : Budget n (Fintype.card I) β R D) :
    ∑ A, mass μ A * (𝔼 σ : Ranking I, ∏ i, localCost β R D k σ A i) ≤
      65536^Fintype.card I := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  exact expect_le univ_nonempty fun σ _ => process_bound h b σ

end

end NearTransversals.Reveal
