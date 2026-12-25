module

public import BoundedDegree.Local.Coefficients.Measure
public import LargeDegrees.Statement

@[expose] public section

/-!
# The spectral quantities of a host graph

`rho G` is the norm of the adjacency matrix of `G` on the orthogonal of the constant vector, as in the article.
The proofs only use the bound of the quadratic form, `SpecBound G r : |xᵀ A x| ≤ r |x|²` for `∑ x = 0`.
`Z_d`, `B` and `W` are those of the previous article (`BoundedDegree.Zf`, `Bf`, `W`).
-/

namespace LargeDegrees.Spectral

open Finset BoundedDegree BoundedDegree.Local
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The constant vector. -/
def oneV (N : ℕ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ => 1

/-- `ρ(G)`: the (Euclidean operator) norm of the adjacency matrix restricted to the orthogonal of the constant vector. -/
def rho (G : SimpleGraph (Fin N)) : ℝ :=
  ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (G.adjMatrix ℝ)) ∘L (Submodule.span ℝ {oneV N})ᗮ.subtypeL‖

lemma rho_nonneg (G : SimpleGraph (Fin N)) : 0 ≤ rho G := by
  exact ContinuousLinearMap.opNorm_nonneg _

lemma specBound_rho (G : SimpleGraph (Fin N)) : SpecBound G (rho G) := by
  intro x hx
  set y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x with hy
  have hmem : y ∈ (Submodule.span ℝ {oneV N})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [oneV, hy, PiLp.inner_apply, hx]
  have h1 : quad G x = inner ℝ y (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (G.adjMatrix ℝ) y) := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [quad, dotProduct, Matrix.mulVec, mul_sum, hy]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have h2 : ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (G.adjMatrix ℝ) y‖ ≤ rho G * ‖y‖ :=
    ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (G.adjMatrix ℝ)) ∘L (Submodule.span ℝ {oneV N})ᗮ.subtypeL) ⟨y, hmem⟩
  have h3 : ‖y‖ ^ 2 = ∑ v, x v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [hy]
  rw [h1, ← h3]
  calc _ ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (G.adjMatrix ℝ) y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * (rho G * ‖y‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

lemma SpecBound.mono {G : SimpleGraph (Fin N)} {r t : ℝ} (h : SpecBound G r) (hrt : r ≤ t) : SpecBound G t :=
  fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_right hrt (sum_nonneg fun _ _ => sq_nonneg _))

/-- `Λ = (d/s)(1 - d/s)`. -/
def Lam (s d : ℕ) : ℝ := (d : ℝ) / s * (1 - (d : ℝ) / s)

/-- `κ = Λ (s - ρ)`. -/
def kap (s d : ℕ) (r : ℝ) : ℝ := Lam s d * (s - r)

end

end LargeDegrees.Spectral
