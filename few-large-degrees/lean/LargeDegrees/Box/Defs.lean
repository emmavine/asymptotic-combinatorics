module

public import LargeDegrees.Constants.Main
public import LargeDegrees.Imported.Final

@[expose] public section

/-!
# The integral in the box: objects (§§ 3-8 of the written proof, section 4 of the article)
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
open scoped Real

noncomputable section

open scoped Classical

variable {N : ℕ}

/-- `Λ = λ(1-λ)`, `λ = d/s`. -/
def LL (s d : ℕ) : ℝ := (d : ℝ) / s * (1 - (d : ℝ) / s)
/-- `c₃ = Λ(1-2λ)/6`. -/
def c3 (s d : ℕ) : ℝ := LL s d * (1 - 2 * ((d : ℝ) / s)) / 6
/-- `c₄ = Λ(1-6Λ)/24`. -/
def c4 (s d : ℕ) : ℝ := LL s d * (1 - 6 * LL s d) / 24

lemma isHerm (H : SimpleGraph (Fin N)) : (H.adjMatrix ℝ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, SimpleGraph.transpose_adjMatrix]

/-- Orthonormal eigenvectors and eigenvalues of the adjacency matrix. -/
def UH (H : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ := (isHerm H).eigenvectorUnitary
def muH (H : SimpleGraph (Fin N)) : Fin N → ℝ := (isHerm H).eigenvalues

/-- `T = (I + A/s)^(-1/2)`. -/
def Tm (H : SimpleGraph (Fin N)) (s : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  cj (UH H) fun i => (Real.sqrt (1 + muH H i / s))⁻¹
/-- `T⁻¹`. -/
def Ti (H : SimpleGraph (Fin N)) (s : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  cj (UH H) fun i => Real.sqrt (1 + muH H i / s)

/-- The row `ℓ_e = (Λs)^(-1/2) T b_e`. -/
def ell (H : SimpleGraph (Fin N)) (s d : ℕ) (e : Sym2 (Fin N)) : Fin N → ℝ :=
  (Real.sqrt (LL s d * s))⁻¹ • (Tm H s *ᵥ fun v => inc H v e)

/-- `Y_e = ℓ_e · g`. -/
def Yv (H : SimpleGraph (Fin N)) (s d : ℕ) (e : Sym2 (Fin N)) (g : Fin N → ℝ) : ℝ := ell H s d e ⬝ᵥ g

/-- `θ = (Λs)^(-1/2) T g`. -/
def thetaOf (H : SimpleGraph (Fin N)) (s d : ℕ) (g : Fin N → ℝ) : Fin N → ℝ :=
  (Real.sqrt (LL s d * s))⁻¹ • (Tm H s *ᵥ g)

/-- The symmetric 3-tensor of the cubic phase. -/
def Fc (H : SimpleGraph (Fin N)) (s d : ℕ) (a b c : Fin N) : ℝ :=
  -c3 s d * ∑ e ∈ H.edgeFinset, ell H s d e a * ell H s d e b * ell H s d e c

def Phi3 (H : SimpleGraph (Fin N)) (s d : ℕ) (g : Fin N → ℝ) : ℝ :=
  -c3 s d * ∑ e ∈ H.edgeFinset, Yv H s d e g ^ 3

/-- `v(t) = Log φ(t) + Λt²/2 + i c₃ t³`. -/
def vfun (s d : ℕ) (t : ℝ) : ℂ :=
  Complex.log (phi ((d : ℝ) / s) t) + ((LL s d * t ^ 2 / 2 : ℝ) : ℂ) + ((c3 s d * t ^ 3 : ℝ) : ℂ) * Complex.I

def Vbox (H : SimpleGraph (Fin N)) (s d : ℕ) (g : Fin N → ℝ) : ℂ := ∑ e ∈ H.edgeFinset, vfun s d (Yv H s d e g)

/-- `M = N^(1/40)`. -/
def Msz (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 40)

/-- The product box `C_M`. -/
def boxC (N : ℕ) : Set (Fin N → ℝ) := {g | ∀ a, |g a| ≤ Msz N}

/-- The expectation over the box. -/
def boxInt (H : SimpleGraph (Fin N)) (s d : ℕ) : ℂ :=
  ∫ g in boxC N, Complex.exp ((Phi3 H s d g : ℂ) * Complex.I + Vbox H s d g) ∂std (Fin N)

/-- `B'`, the image of the box in the angles. -/
def Bbox (H : SimpleGraph (Fin N)) (s d : ℕ) : Set (Fin N → ℝ) :=
  {θ | Real.sqrt (LL s d * s) • (Ti H s *ᵥ θ) ∈ boxC N}

/-- The hypotheses (H). -/
def Ev (P : ∀ N : ℕ, ℕ → ℕ → SimpleGraph (Fin N) → Prop) : Prop :=
  ∀ ω : ℕ → ℝ, SlowFunction ω → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, s ≤ N - 1 →
    (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d → ∀ H ∈ regs N s, SpecBound H (specT N) → P N s d H

end

end LargeDegrees.Box
