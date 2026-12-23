module

public import Mathlib

/-!
# Ribbon tilings: definitions

A cell is a point of `ℤ × ℤ`. An `n`-ribbon is the set of cells of a walk with `n` cells and unit
steps `(1,0)` or `(0,1)`. A region is an arbitrary finite set of cells (holes and several connected
components are allowed). This file only uses Mathlib.
-/

@[expose] public section

open scoped Real
open Finset

namespace RibbonTilings

/-- A unit square of the plane, identified by its lower left corner. -/
abbrev Cell := ℤ × ℤ

/-- One step of a ribbon: one unit to the right or one unit up. -/
def Step (a b : Cell) : Prop := b = (a.1 + 1, a.2) ∨ b = (a.1, a.2 + 1)

/-- `s` is the set of cells of an `n`-ribbon. -/
def IsRibbon (n : ℕ) (s : Finset Cell) : Prop :=
  ∃ c : Fin n → Cell,
    (∀ (i : Fin n) (h : i.val + 1 < n), Step (c i) (c ⟨i.val + 1, h⟩)) ∧ s = univ.image c

/-- `T` is a tiling of the region `R` by `n`-ribbons. -/
def IsTiling (n : ℕ) (R : Finset Cell) (T : Finset (Finset Cell)) : Prop :=
  (∀ s ∈ T, IsRibbon n s) ∧ (T : Set (Finset Cell)).PairwiseDisjoint id ∧ T.biUnion id = R

open Classical in
/-- The set of all tilings of `R` by `n`-ribbons. -/
noncomputable def tilings (n : ℕ) (R : Finset Cell) : Finset (Finset (Finset Cell)) :=
  R.powerset.powerset.filter (IsTiling n R)

/-- The number of tilings of `R` by `n`-ribbons. -/
noncomputable def tilingCount (n : ℕ) (R : Finset Cell) : ℕ := (tilings n R).card

/-- The set `tilings n R` contains exactly the tilings of `R`. -/
theorem mem_tilings {n : ℕ} {R : Finset Cell} {T : Finset (Finset Cell)} :
    T ∈ tilings n R ↔ IsTiling n R T := by
  classical
  unfold tilings
  rw [mem_filter, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun s hs => mem_powerset.2 ?_, h⟩⟩
  rw [← h.2.2]
  exact subset_biUnion_of_mem id hs

/-- Binary logarithm of the number of tilings, divided by the number `|R| / n` of ribbons. -/
noncomputable def entropyPerTile (n : ℕ) (R : Finset Cell) : ℝ :=
  Real.logb 2 (tilingCount n R) / ((R.card : ℝ) / n)

/-- The values of `entropyPerTile` over all nonempty tileable finite regions. -/
def regionValues (n : ℕ) : Set ℝ :=
  {x | ∃ R : Finset Cell, R.Nonempty ∧ 0 < tilingCount n R ∧ x = entropyPerTile n R}

/-- The rectangle `[0,a) × [0,b)`. -/
def rect (a b : ℕ) : Finset Cell := Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) b

/-- The values of `entropyPerTile` over all nonempty tileable rectangles. -/
def rectValues (n : ℕ) : Set ℝ :=
  {x | ∃ a b : ℕ, (rect a b).Nonempty ∧ 0 < tilingCount n (rect a b) ∧
    x = entropyPerTile n (rect a b)}

/-- Supremum over all finite regions. -/
noncomputable def tau (n : ℕ) : ℝ := sSup (regionValues n)

/-- Supremum over all rectangles. The paper identifies it with the limit over large rectangles
(Chen--Kargin, Theorem 2.2); that identification is not formalised here. -/
noncomputable def mu (n : ℕ) : ℝ := sSup (rectValues n)

/-- The constant of the upper bound. -/
noncomputable def U (n : ℕ) : ℝ := -∫ y in (0 : ℝ)..1, Real.log (2 * Real.sin (π * y / (2 * n)))

theorem rectValues_subset (n : ℕ) : rectValues n ⊆ regionValues n := by
  rintro x ⟨a, b, h1, h2, h3⟩
  exact ⟨rect a b, h1, h2, h3⟩

end RibbonTilings
