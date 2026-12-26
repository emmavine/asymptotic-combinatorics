module

public import Spectrum.Theorems
public import Groups.AssemblyGroup

/-!
# Tables of groups: two more colours suffice, so the interval needs no hypothesis
-/

@[expose] public section

namespace Spectrum

open Finset Real Filter

/-- The multiplication table of a group, with names in `Fin n`. -/
def table {n : ℕ} {G : Type} [Group G] (e : G ≃ Fin n) : Fin n → Fin n → Fin n := fun x y => e (e.symm x * e.symm y)

theorem table_latin {n : ℕ} {G : Type} [Group G] (e : G ≃ Fin n) : IsLatin (table e) := by
  refine ⟨fun x y y' h => ?_, fun y x x' h => ?_⟩
  · exact e.symm.injective (mul_left_cancel (e.injective h))
  · exact e.symm.injective (mul_right_cancel (e.injective h))

/-- **Corollary D.** -/
theorem theoremGroups : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n),
    ∀ r : ℕ, n + 8 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ 2 - C * n * Real.sqrt (n * Real.log n) → Value (table e) r := by
  obtain ⟨C, n₀, h⟩ := theoremChi
  obtain ⟨n₁, chrom⟩ := Groups.chromatic
  refine ⟨3 * max C 0, max (max n₀ n₁) 8, fun n hn G _ _ e r r8 rr => ?_⟩
  have big : 8 ≤ n := le_trans (le_max_right _ _) hn
  have card : Fintype.card G = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  have colorable : (Groups.latinGraph fun x y : G => x * y).Colorable (n + 2) := by
    refine SimpleGraph.chromaticNumber_le_iff_colorable.1 ?_
    have c := chrom G (by rw [card]; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    by_cases p : ∏ g : G, Abelianization.of g = 1
    · rw [c.1 p, card]; exact_mod_cast Nat.le_add_right n 2
    · rw [c.2 p, card]; rfl
  obtain ⟨col⟩ := colorable
  have cov : Covering (table e) (n + 2) := by
    refine ⟨fun p => col (e.symm p.1, e.symm p.2), fun p q ne same => ?_⟩
    have nadj : ¬(Groups.latinGraph fun x y : G => x * y).Adj (e.symm p.1, e.symm p.2) (e.symm q.1, e.symm q.2) :=
      fun a => col.valid a same
    have ne' : (e.symm p.1, e.symm p.2) ≠ (e.symm q.1, e.symm q.2) := fun h =>
      ne (Prod.ext (e.symm.injective (Prod.mk.inj h).1) (e.symm.injective (Prod.mk.inj h).2))
    refine ⟨fun h => nadj ⟨ne', 0, ?_⟩, fun h => nadj ⟨ne', 1, ?_⟩, fun h => nadj ⟨ne', 2, ?_⟩⟩
    · show e.symm p.1 = e.symm q.1
      rw [h]
    · show e.symm p.2 = e.symm q.2
      rw [h]
    · show e.symm p.1 * e.symm p.2 = e.symm q.1 * e.symm q.2
      exact e.injective h
  refine h n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) (table e) (table_latin e) 2 cov r r8
    (rr.trans (sub_le_sub_left ?_ _))
  have nR : (8 : ℝ) ≤ n := by exact_mod_cast big
  have lg : 1 ≤ Real.log n := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_d9
    linarith
  have s2 : (2 : ℝ) ≤ Real.sqrt (n * Real.log n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul_of_nonneg_left lg (show (0 : ℝ) ≤ n by linarith)
    linarith
  have s0 := Real.sqrt_nonneg (n * Real.log n)
  have c0 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  have h1 : C * n * (((2 : ℕ) : ℝ) + Real.sqrt (n * Real.log n)) ≤
      max C 0 * n * (2 * Real.sqrt (n * Real.log n)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by push_cast; linarith)
      (by positivity) (mul_nonneg c0 (by linarith))
  have h2 : 0 ≤ max C 0 * n * Real.sqrt (n * Real.log n) := mul_nonneg (mul_nonneg c0 (by linarith)) s0
  linarith

end Spectrum
