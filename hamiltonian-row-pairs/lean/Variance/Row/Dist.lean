module

public import Variance.Steps
public import Discrepancy.Weights

@[expose] public section

/-!
# Lipschitz functions of a permutation, for the Hamming distance on a set of columns
-/

namespace Variance.Row

open Finset Equiv

variable {n : ℕ} {E E' : Finset (Fin n)} {φ : Perm (Fin n) → ℝ} {L : ℝ}

/-- The number of columns of `E` in which `σ` and `τ` differ. -/
def dE (E : Finset (Fin n)) (σ τ : Perm (Fin n)) : ℕ := (E.filter fun c => σ c ≠ τ c).card

theorem dE_self (E : Finset (Fin n)) (σ : Perm (Fin n)) : dE E σ σ = 0 := by simp [dE]

theorem dE_comm (E : Finset (Fin n)) (σ τ : Perm (Fin n)) : dE E σ τ = dE E τ σ := by simp [dE, ne_comm]

theorem dE_triangle (E : Finset (Fin n)) (σ τ ρ : Perm (Fin n)) : dE E σ ρ ≤ dE E σ τ + dE E τ ρ := by
  refine (card_le_card fun c hc => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hc
  by_cases h : σ c = τ c
  · exact mem_union_right _ (mem_filter.2 ⟨h1, h ▸ h2⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨h1, h⟩)

theorem dE_mono (h : E ⊆ E') (σ τ : Perm (Fin n)) : dE E σ τ ≤ dE E' σ τ :=
  card_le_card (filter_subset_filter _ h)

theorem dE_le (E : Finset (Fin n)) (σ τ : Perm (Fin n)) : dE E σ τ ≤ n :=
  (card_le_univ _).trans (Fintype.card_fin n).le

theorem dE_eq_zero {σ τ : Perm (Fin n)} (h : ∀ c ∈ E, σ c = τ c) : dE E σ τ = 0 := by
  unfold dE
  rw [filter_false_of_mem (fun c hc => not_not.2 (h c hc)), card_empty]

/-- The distance on all the columns is the distance on all the symbols. -/
theorem dE_symm (σ τ : Perm (Fin n)) : dE univ σ.symm τ.symm ≤ dE univ σ τ := by
  refine card_le_card_of_injOn (fun s => σ.symm s) (fun s hs => ?_) σ.symm.injective.injOn
  have h := (mem_filter.1 (mem_coe.1 hs)).2
  refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun e => h ?_⟩)
  rw [apply_symm_apply] at e
  rw [eq_symm_apply]; exact e.symm

theorem dE_swap (x b : Fin n) (σ : Perm (Fin n)) : dE univ (swap x b * σ) σ ≤ 2 := by
  refine (card_le_card (t := {σ.symm x, σ.symm b}) fun c hc => ?_).trans card_le_two
  have h := (mem_filter.1 hc).2
  rw [mem_insert, mem_singleton, eq_symm_apply, eq_symm_apply]
  by_contra q
  obtain ⟨h1, h2⟩ := not_or.1 q
  exact h (by rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2])

/-- `φ` is `L`-Lipschitz for the distance on the columns `E`. -/
def Lip (E : Finset (Fin n)) (L : ℝ) (φ : Perm (Fin n) → ℝ) : Prop := ∀ σ τ, |φ σ - φ τ| ≤ L * dE E σ τ

theorem Lip.mono (h : Lip E L φ) (L0 : 0 ≤ L) (s : E ⊆ E') : Lip E' L φ := fun σ τ =>
  (h σ τ).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast dE_mono s σ τ) L0)

theorem Lip.symm (h : Lip univ L φ) (L0 : 0 ≤ L) : Lip univ L fun σ => φ σ.symm := fun σ τ =>
  (h _ _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast dE_symm σ τ) L0)

theorem Lip.congr (h : Lip E L φ) {σ τ : Perm (Fin n)} (e : ∀ c ∈ E, σ c = τ c) : φ σ = φ τ := by
  have := h σ τ
  rw [dE_eq_zero e, Nat.cast_zero, mul_zero] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

theorem lip_of_le (h : ∀ σ τ, φ σ ≤ φ τ + L * dE E σ τ) : Lip E L φ := fun σ τ => by
  have a := h σ τ
  have b := h τ σ
  rw [dE_comm] at b
  rw [abs_le]
  constructor <;> linarith

/-- The inf-convolution of `φ`, on a set `s` of permutations, with a multiple of the distance. -/
noncomputable def infc (s : Finset (Perm (Fin n))) (hs : s.Nonempty) (E : Finset (Fin n)) (L : ℝ)
    (φ : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) : ℝ :=
  s.inf' hs fun τ => φ τ + L * dE E σ τ

theorem infc_lip (s : Finset (Perm (Fin n))) (hs : s.Nonempty) (E : Finset (Fin n)) (L0 : 0 ≤ L)
    (φ : Perm (Fin n) → ℝ) : Lip E L (infc s hs E L φ) := by
  refine lip_of_le fun σ τ => ?_
  obtain ⟨ρ, hρ, e⟩ := exists_mem_eq_inf' hs fun ρ => φ ρ + L * dE E τ ρ
  unfold infc
  rw [e]
  refine (inf'_le _ hρ).trans ?_
  have t : (dE E σ ρ : ℝ) ≤ dE E σ τ + dE E τ ρ := by exact_mod_cast dE_triangle E σ τ ρ
  have := mul_le_mul_of_nonneg_left t L0
  linarith

theorem infc_le {s : Finset (Perm (Fin n))} (hs : s.Nonempty) {σ : Perm (Fin n)} (hσ : σ ∈ s) :
    infc s hs E L φ σ ≤ φ σ := by
  refine (inf'_le _ hσ).trans (le_of_eq ?_)
  rw [dE_self, Nat.cast_zero, mul_zero, add_zero]

theorem infc_eq {s : Finset (Perm (Fin n))} (hs : s.Nonempty)
    (h : ∀ σ ∈ s, ∀ τ ∈ s, φ σ ≤ φ τ + L * dE E σ τ) {σ : Perm (Fin n)} (hσ : σ ∈ s) :
    infc s hs E L φ σ = φ σ :=
  le_antisymm (infc_le hs hσ) (le_inf' _ _ fun τ hτ => h σ hσ τ hτ)

end Variance.Row
