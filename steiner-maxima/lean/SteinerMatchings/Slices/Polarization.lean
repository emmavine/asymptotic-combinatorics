module

public import SteinerMatchings.Localization.Integral

@[expose] public section

/-! Rectangular version of the Gram square in NearTransversals.Polarization. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox Matrix Complex
open scoped RealInnerProductSpace

namespace Slices

variable {β γ : Type*} [Fintype β] [Fintype γ]

theorem gram_inner (A B : Matrix β γ ℂ) :
    ⟪pack (Aᴴ * A), pack (Bᴴ * B)⟫ = ‖pack (A * Bᴴ)‖^2 := by
  rw [← real_inner_self_eq_norm_sq, pack_inner, pack_inner, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc (Bᴴ * B), Matrix.trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

def symProduct (A B : Matrix β γ ℂ) : Space (γ × γ) :=
  (2⁻¹ : ℝ) • (pack (Aᴴ * B) + pack (Bᴴ * A))

theorem symProduct_comm (A B : Matrix β γ ℂ) : symProduct A B = symProduct B A := by
  unfold symProduct
  rw [add_comm]

@[simp] theorem symProduct_self (A : Matrix β γ ℂ) : symProduct A A = pack (Aᴴ * A) := by
  rw [symProduct, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem symProduct_bound (A B : Matrix β γ ℂ) : ‖symProduct A B‖ ≤ ‖pack (Aᴴ * B)‖ := by
  have he : ‖pack (Bᴴ * A)‖ = ‖pack (Aᴴ * B)‖ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using pack_star (Aᴴ * B)
  rw [symProduct, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith [norm_add_le (pack (Aᴴ * B)) (pack (Bᴴ * A))]

theorem symProduct_add (A B C : Matrix β γ ℂ) : symProduct (A+B) C = symProduct A C + symProduct B C := by
  simp only [symProduct, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, map_add, smul_add]
  abel

theorem symProduct_smul (t : ℝ) (A B : Matrix β γ ℂ) : symProduct (t • A) B = t • symProduct A B := by
  simp only [symProduct, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, map_smul,
    ← smul_add]
  exact smul_comm _ _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def rectSquare (M : E →ₗ[ℝ] Matrix β γ ℂ) : E →L[ℝ] E →L[ℝ] Space (γ × γ) :=
  continuousBilinear (LinearMap.mk₂ ℝ (fun x y => symProduct (M x) (M y))
    (fun x y z => by rw [map_add, symProduct_add])
    (fun c x y => by rw [map_smul, symProduct_smul])
    (fun x y z => by rw [map_add, symProduct_comm, symProduct_add, symProduct_comm (M y), symProduct_comm (M z)])
    (fun c x y => by rw [map_smul, symProduct_comm, symProduct_smul, symProduct_comm (M y)]))

theorem rectSquare_apply (M : E →ₗ[ℝ] Matrix β γ ℂ) (x y : E) :
    rectSquare M x y = symProduct (M x) (M y) := rfl

theorem rectSquare_positive (M : E →ₗ[ℝ] Matrix β γ ℂ) :
    PositiveSquare (rectSquare M) where
  symm _ _ := symProduct_comm _ _
  nonneg x y := by
    rw [rectSquare_apply, rectSquare_apply, symProduct_self, symProduct_self, gram_inner]
    exact sq_nonneg _

end Slices

end

end SteinerMatchings
