module

public import PerfectCovers.Labels.Statement

@[expose] public section

/-! Fourier coefficients and multiplicity bounds for the three Latin parts. -/

namespace PerfectCovers.Labelling.Multiplicity

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half
open PerfectCovers.Rigidity (vertex badCells defect)
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {d M D ε : ℝ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Coord n → G} {p : AddChar G ℂ → Point n} {χ : AddChar G ℂ}

def coeff (a : Coord n → G) (χ : AddChar G ℂ) (i : Fin 3) : ℂ :=
  ∑ x, χ (a (i,x))

def second (a : Coord n → G) (i : Fin 3) : ℝ := ∑ g, (fiber a i g:ℝ)^2

/-- All characters use the same labels and the same error bound. -/
structure Separated (a : Coord n → G) (p : AddChar G ℂ → Point n)
    (M ε : ℝ) : Prop where
  positive : 0 < M
  small : ε ≤ 1/100
  size : 100*M ≤ n
  unit : ∀ χ, UnitBlocks (p χ)
  apart : ∀ χ ψ, χ ≠ ψ → Apart ε (p χ) (p ψ)
  near : ∀ χ, Rays M (scaled (p χ)) (frequency a χ)

/-- A finite bound with explicit constants for the two cardinality errors. -/
def Cardinalities (a : Coord n → G) (D d : ℝ) : Prop :=
  (Fintype.card G:ℝ) ≤ n+32*D^2 ∧
    ∀ i, (n:ℝ) ≤ (support a i).card + 16*D^2/d

theorem coeff_trivial (a : Coord n → G) (i : Fin 3) : coeff a 0 i = n := by
  simp [coeff]

theorem support_exact (a : Coord n → G) (i : Fin 3)
    (hi : Function.Injective fun x => a (i,x)) : (support a i).card = n := by
  rw [support,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem fiber_exact (i : Fin 3) (e : Fin n ≃ G) (g : G) :
    fiber (fun x => e x.2) i g = 1 := by
  have he (x : Fin n) : e x = g ↔ x = e.symm g := e.apply_eq_iff_eq_symm_apply
  have ht : (univ.filter fun x => e x = g) = {e.symm g} := by
    ext x
    simp [he]
  rw [fiber,ht,card_singleton]

end

end PerfectCovers.Labelling.Multiplicity
