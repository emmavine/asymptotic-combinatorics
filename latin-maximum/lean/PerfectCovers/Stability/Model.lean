module

public import PerfectCovers.Stability.Regular

@[expose] public section

/-! A common pivot chooses all row translations. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

namespace Core

variable {U : NormalRows L} (G : Core U) (t : Fin n)

/-- Label a column by the unique translation carrying the pivot to it. -/
def label : Fin n ≃ G.central := (Equiv.ofBijective _ (G.regular t)).symm

theorem at_pivot (y : Fin n) : (G.label t y).val t = y :=
  (Equiv.ofBijective _ (G.regular t)).apply_symm_apply y

def action (x : Fin n) : G.central := G.label t (U.row x t)

theorem action_at (x : Fin n) : (G.action t x).val t = U.row x t :=
  G.at_pivot t _

def model : Square n := fun x y => U.base ((G.action t x).val y)

theorem isotope : Isotope (G.model t) := by
  let : CommGroup G.central :=
    { (inferInstance : Group G.central) with mul_comm := G.commutes }
  let col := (G.label t).trans Additive.ofMul
  let row := (Equiv.ofBijective _ (U.latin t)).trans col
  let symb := U.base.symm.trans col
  refine ⟨Additive G.central, inferInstance, row, col, symb, ?_⟩
  intro x y
  change Additive.ofMul (G.label t (U.base.symm (U.base ((G.action t x).val y)))) =
    Additive.ofMul (G.action t x * G.label t y)
  rw [U.base.symm_apply_apply]
  apply Additive.ofMul.injective
  apply (G.regular t).1
  change (G.label t _).val t = (G.action t x).val ((G.label t y).val t)
  rw [G.at_pivot, G.at_pivot]

def working (x y : Fin n) : Finset (Fin n) :=
  G.rows.filter fun z => U.row x (U.row z y) = U.row z (U.row x y)

theorem agrees (x y : Fin n) (h : n < (G.working x y).card + (G.working x t).card) :
    L x y = G.model t x y := by
  obtain ⟨z,hz,w,hw,he⟩ := collision U y t _ _ h
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  change L x y = U.base ((G.action t x).val y)
  rw [← U.eval]
  apply congrArg U.base
  apply (U.row z).injective
  rw [G.swap (G.action t x) hz, ← hz', he, hw', ← G.swap (G.action t x) hw, G.action_at t]

end Core

end Stability

end

end PerfectCovers
