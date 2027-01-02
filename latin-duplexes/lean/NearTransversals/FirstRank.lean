module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# First and last ranks in a uniformly ordered family

The comparison only involves an order independent of the word. The
first-rank identity follows by swapping two members of a fixed set.
-/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem flag_pos {p : Prop} (hp : p) : flag p = 1 := if_pos hp
theorem flag_neg {p : Prop} (hp : ¬p) : flag p = 0 := if_neg hp
theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> simp
theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> simp

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_pos hp, flag_pos (h hp)]
  · rw [flag_neg hp]; exact flag_nonneg _

theorem flag_not (p : Prop) : flag (¬ p) = 1-flag p := by
  by_cases hp : p <;> simp [flag,hp]

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]

def First (σ : I ≃ J) (i : I) (s : Finset I) := ∀ j ∈ s, σ i ≤ σ j

def Last (σ : I ≃ J) (i : I) (s : Finset I) := ∀ j ∈ s, σ j ≤ σ i

variable {i j : I} {s : Finset I}

theorem first_sum (σ : I ≃ J) (hs : s.Nonempty) : ∑ i ∈ s, flag (First σ i s) = 1 := by
  obtain ⟨i,hi,he⟩ := s.exists_min_image σ hs
  rw [sum_eq_single_of_mem i hi]
  · exact flag_pos he
  intro j hj hne
  exact flag_neg fun h => hne (σ.injective (le_antisymm (h i hi) (he j hj)))

theorem swap_mem (hi : i ∈ s) (hj : j ∈ s) {k : I} (hk : k ∈ s) :
    Equiv.swap i j k ∈ s := by
  by_cases h : k = i
  · simpa [h] using hj
  by_cases h' : k = j
  · simpa [h'] using hi
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

def exchange (i j : I) : (I ≃ J) ≃ (I ≃ J) where
  toFun σ := (Equiv.swap i j).trans σ
  invFun σ := (Equiv.swap i j).trans σ
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

theorem first_eq (hi : i ∈ s) (hj : j ∈ s) :
    (𝔼 σ : I ≃ J, flag (First σ i s)) = 𝔼 σ : I ≃ J, flag (First σ j s) := by
  apply Fintype.expect_equiv (exchange i j)
  intro σ
  apply congrArg flag
  apply propext
  constructor
  · intro h k hk
    simpa [exchange] using h _ (swap_mem hi hj hk)
  · intro h k hk
    simpa [exchange] using h _ (swap_mem hi hj hk)

theorem first_mean [Nonempty (I ≃ J)] (hi : i ∈ s) :
    (𝔼 σ : I ≃ J, flag (First σ i s)) = 1 / s.card := by
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  rw [eq_div_iff hc.ne', mul_comm, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ j ∈ s, 𝔼 σ : I ≃ J, flag (First σ j s) :=
      sum_congr rfl fun _ hj => first_eq hi hj
    _ = _ := by
      rw [← expect_sum_comm]
      simp only [first_sum _ (show s.Nonempty from ⟨i,hi⟩), Fintype.expect_const]

theorem last_mean [Nonempty (I ≃ J)] (hi : i ∈ s) :
    (𝔼 σ : I ≃ J, flag (Last σ i s)) = 1 / s.card :=
  by
    let _ : Nonempty (I ≃ OrderDual J) := ‹Nonempty (I ≃ J)›
    exact first_mean (J := OrderDual J) hi

abbrev Ranking (I : Type*) [Fintype I] := I ≃ Fin (Fintype.card I)

theorem mean_first (hi : i ∈ s) :
    (𝔼 σ : Ranking I, flag (First σ i s)) = 1 / s.card := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  exact first_mean hi

theorem mean_last (hi : i ∈ s) :
    (𝔼 σ : Ranking I, flag (Last σ i s)) = 1 / s.card := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  exact last_mean hi

end

end NearTransversals.Reveal
