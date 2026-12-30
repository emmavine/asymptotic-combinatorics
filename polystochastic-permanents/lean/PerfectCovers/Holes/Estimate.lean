module

public import PerfectCovers.Holes.Completion
public import PerfectCovers.Holes.Compression
public import PerfectCovers.Holes.Deletion
public import PerfectCovers.Holes.Comparison
public import PerfectCovers.Holes.Removal

@[expose] public section

/-! Uniform estimates for arbitrary holes and for prescribing cells. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

open Holes

variable {n : ℕ}

theorem latin_hole_bounds : LatinHoleBounds :=
  Holes.of_steps Holes.compress Holes.complete Holes.delete weighted_near Holes.normalize

theorem prescribed_cells : PrescribedCells :=
  of_sets latin_hole_bounds remove_set compare_set

theorem throughSet_single (L : Square n) (c : Cell n) :
    throughSet L {c} = throughOne L c := by
  simp [throughSet,throughOne]

theorem throughSet_pair (L : Square n) (c e : Cell n) :
    throughSet L {c,e} = through L c e := by
  simp [throughSet,through,insert_subset_iff]

theorem throughSet_of_incompatible (L : Square n) (S : Finset (Cell n))
    (h : ¬ Compatible L S) : throughSet L S = 0 := by
  unfold throughSet
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨ht',hs⟩ := mem_filter.mp ht
  obtain ⟨_,hx,hy,hz⟩ := mem_transversals.mp ht'
  exact h ⟨projected_subset hs _ hx,projected_subset hs _ hy,projected_subset hs _ hz⟩

/-- A common constant for all single cells and all pairs of distinct cells,
including the pairs with no possible completion. -/
theorem through_top :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (∀ c : Cell n, (throughOne L c : ℝ) ≤ C / (n:ℝ) * latinTop n) ∧
      (∀ c e : Cell n, c ≠ e → (through L c e : ℝ) ≤ C / (n:ℝ)^2 * latinTop n) := by
  obtain ⟨C,hC,N,hN,h⟩ := prescribed_cells 2
  refine ⟨C,hC,N,by omega,?_⟩
  intro n hn L hL
  constructor
  · intro c
    have hc : Compatible L {c} := by simp [Compatible]
    simpa only [throughSet_single,card_singleton,pow_one] using
      h n hn L hL {c} (by simp) hc
  · intro c e hne
    by_cases hc : Compatible L {c,e}
    · have hcard : ({c,e} : Finset (Cell n)).card = 2 := by simp [hne]
      simpa only [throughSet_pair,hcard] using h n hn L hL {c,e} hcard.le hc
    · rw [← throughSet_pair,throughSet_of_incompatible L _ hc,Nat.cast_zero]
      unfold latinTop latinFactor NearTransversals.falling
      positivity

theorem latinTop_le_factor (n : ℕ) :
    latinTop n ≤ (n:ℝ) * latinFactor n n := by
  have he : Real.exp (-(1:ℝ)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg _) he)
    (by unfold latinFactor NearTransversals.falling; positivity)

theorem one_cell : OneCell := by
  obtain ⟨C,hC,N,hN,h⟩ := through_top
  refine ⟨C,hC,N,by omega,?_⟩
  intro n hn L hL c
  rw [mul_assoc]
  exact ((h n hn L hL).1 c).trans
    (mul_le_mul_of_nonneg_left (latinTop_le_factor n) (by positivity))

theorem two_cells : TwoCells := by
  obtain ⟨C,hC,N,hN,h⟩ := through_top
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn L hL c e hne hc
  rw [mul_assoc]
  exact ((h n hn L hL).2 c e hne).trans
    (mul_le_mul_of_nonneg_left (latinTop_le_factor n) (by positivity))

end

end PerfectCovers
