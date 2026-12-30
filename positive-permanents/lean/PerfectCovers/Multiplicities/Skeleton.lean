module

public import PerfectCovers.Multiplicities.Statement

@[expose] public section

/-! A separation estimate, a Latin convolution estimate and integer multiplicities. -/

namespace PerfectCovers.Labelling.Multiplicity

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half
open PerfectCovers.Rigidity (vertex badCells defect)
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {d M D ε : ℝ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Coord n → G} {p : AddChar G ℂ → Point n} {χ : AddChar G ℂ}

def Initial : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G}
    {p : AddChar G ℂ → Point n} {M ε : ℝ}, 0 < n → Separated a p M ε →
    ∀ χ ≠ (0 : AddChar G ℂ), ∀ i, ‖coeff a χ i‖ ≤ n/2

def Improvement : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {L : Square n} {a : Coord n → G}
    {D : ℝ}, 0 < n → IsLatin L → ((badCells L a).card:ℝ) ≤ D*n →
    ∀ χ : AddChar G ℂ, (∀ i, ‖coeff a χ i‖ ≤ n/2) → ∀ i, ‖coeff a χ i‖ ≤ 4*D

def Counting : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G}
    {d D : ℝ}, 0 < n → 0 < d → (1/2+d)*n ≤ Fintype.card G →
    (Fintype.card G:ℝ) ≤ 2*n →
    (∀ χ ≠ (0 : AddChar G ℂ), ∀ i, ‖coeff a χ i‖ ≤ 4*D) → Cardinalities a D d

theorem of_steps (hs : Initial) (hi : Improvement) (hc : Counting) : Sizes := by
  intro d M ε hd hM _ he n hn hm L G _ _ a p hL hq hQ hu ha hr D _ hb
  have hh : Separated a p M ε := ⟨hM,he,hm,hu,ha,hr⟩
  have ht := hc (a := a) hn hd hq hQ
    (fun χ hχ => hi hn hL hb χ (hs hn hh χ hχ))
  have hD : 0 ≤ D^2/d := by positivity
  unfold cap
  refine ⟨ht.1.trans ?_,fun i => (ht.2 i).trans ?_⟩
  all_goals
    simp only [mul_div_assoc]
    linarith [sq_nonneg D]

end

end PerfectCovers.Labelling.Multiplicity
