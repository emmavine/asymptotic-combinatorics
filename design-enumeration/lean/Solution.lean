module

public import Mathlib
public import DesignCount.Main

/-!
# Proofs of the statements in `Challenge.lean`

The definitions are those of `Challenge.lean`. The theorems are deduced from `DesignCount.main`,
`DesignCount.correction_bound`, `DesignCount.triple_all`, `DesignCount.coarse_all` and
`DesignCount.existence_all`.
-/

@[expose] public section

namespace SimpleDesigns

open Finset MeasureTheory

/-! ## Designs -/

/-- Every block has `q` points and every `t`-set of points lies in exactly `lam` blocks.
A design is a set of blocks, so no block is repeated. -/
def IsDesign (t q lam : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, B.card = q) ∧
    ∀ T : Finset (Fin n), T.card = t → (F.filter fun B => T ⊆ B).card = lam

/-- The number of simple `t`-`(n,q,lam)` designs on the labelled points `Fin n`. -/
noncomputable def count (t q n lam : ℕ) : ℕ :=
  Nat.card {F : Finset (Finset (Fin n)) // IsDesign t q lam F}

/-- The necessary divisibility conditions. -/
def Divisible (t q n lam : ℕ) : Prop :=
  ∀ i ≤ t, (q - i).choose (t - i) ∣ lam * (n - i).choose (t - i)

/-! ## The main factor -/

/-- The largest possible index, called `d` in the paper. -/
def topIndex (t q n : ℕ) : ℕ := (n - t).choose (q - t)

/-- The multiplicity `h_i = C(n,i) - C(n,i-1)`, for `2 i ≤ n`. -/
def mult (n i : ℕ) : ℕ := n.choose i - if i = 0 then 0 else n.choose (i - 1)

noncomputable section

/-- The density `p = lam / d`. -/
def density (t q n lam : ℕ) : ℝ := lam / topIndex t q n

/-- The variance `v = p (1 - p)`. -/
def variance (t q n lam : ℕ) : ℝ := density t q n lam * (1 - density t q n lam)

/-- The Gaussian factor: `(2 π v)^(-N/2) exp (M H(p))` times a product of ratios of binomial
coefficients to the powers `h_i / 2`, where `N = C(n,t)` and `M = C(n,q)`. The entropy `H` uses the
natural logarithm. -/
def gaussFactor (t q n lam : ℕ) : ℝ :=
  (2 * Real.pi * variance t q n lam) ^ (-((n.choose t : ℕ) : ℝ) / 2) *
    Real.exp (n.choose q * Real.binEntropy (density t q n lam)) *
    ∏ i ∈ range (t + 1),
      (((q - i).choose (t - i) : ℝ) / ((n - t - i).choose (q - t) : ℝ)) ^ ((mult n i : ℝ) / 2)

/-! ## The corrections -/

/-- The sets of `q` points, as the coordinates of a Euclidean space. -/
abbrev Blocks (q n : ℕ) : Type := {B : Finset (Fin n) // B.card = q}

/-- The incidence matrix `A` between `q`-sets and `t`-sets. -/
def incidence (t q n : ℕ) : Matrix (Blocks q n) (Blocks t n) ℝ :=
  Matrix.of fun B a => if a.1 ⊆ B.1 then 1 else 0

/-- The matrix `A (Aᵀ A)⁻¹ Aᵀ`. For `t < q` and `2 q ≤ n` the matrix `Aᵀ A` is invertible, and this
is the orthogonal projection onto the column space of `A`. -/
def projection (t q n : ℕ) : Matrix (Blocks q n) (Blocks q n) ℝ :=
  incidence t q n * ((incidence t q n).transpose * incidence t q n)⁻¹ *
    (incidence t q n).transpose

/-- The cumulants of a Bernoulli variable of mean `p`. -/
def kappa (p : ℝ) (r : ℕ) : ℝ := iteratedDeriv r (fun u : ℝ => Real.log (1 - p + p * Real.exp u)) 0

/-- The series `∑_{r ≥ 3} z^(r-2) i^r κ_r / r! ∑_B x_B^r` in `z`. -/
def action (q n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Blocks q n)) : PowerSeries ℂ :=
  PowerSeries.mk fun m => if m = 0 then 0 else
    Complex.I ^ (m + 2) * kappa p (m + 2) / (m + 2).factorial * ∑ B, (x B : ℂ) ^ (m + 2)

/-- The coefficient of `z^m` in the formal exponential of the series `action`. -/
def expCoeff (q n : ℕ) (p : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Blocks q n)) : ℂ :=
  ∑ k ∈ range (m + 1), PowerSeries.coeff m (action q n p x ^ k) / k.factorial

/-- The formal expectation of the exponential for the centred Gaussian vector with covariance
`projection / v`. Every coefficient is a finite combination of Gaussian moments. -/
def moments (t q n lam : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => ∫ x, expCoeff q n (density t q n lam) m x
    ∂(ProbabilityTheory.multivariateGaussian 0
      ((variance t q n lam)⁻¹ • projection t q n))

/-- The correction `γ_j`: the real part of the coefficient of `z^(2j)` in the formal logarithm
of `moments`. -/
def correction (t q n lam j : ℕ) : ℝ :=
  (∑ k ∈ Icc 1 (2 * j), (-1 : ℂ) ^ (k + 1) / k *
    PowerSeries.coeff (2 * j) ((moments t q n lam - 1) ^ k)).re

/-- The explicit main term for triples. -/
def tripleMain (n lam : ℕ) : ℝ :=
  let p : ℝ := lam / (n - 2)
  let v : ℝ := p * (1 - p)
  3 * 2 ^ (n - 1) /
      ((2 * Real.pi * v) ^ ((n.choose 2 : ℝ) / 2) *
        Real.sqrt (3 * (n - 2) * (2 * ((n : ℝ) - 3)) ^ (n - 1) *
          ((n : ℝ) - 4) ^ (n.choose 2 - n))) *
    Real.exp (n.choose 3 * Real.binEntropy p - ((5 + 1 / v) * n + 13 + 1 / v) / 24)

end

/-! ## The definitions of the library

All the definitions above are those of `DesignCount.Statement`, except that the designs are counted
there with an explicit enumeration. -/

theorem count_eq (t q n lam : ℕ) : count t q n lam = DesignCount.count t q n lam := by
  rw [count, DesignCount.count, ← Nat.card_eq_fintype_card]
  rfl

/-! ## Results -/

/-- Theorem 1.2. Fix `1 ≤ t < q`, `0 < α < 1`, `P > 0` and an integer `J > (P + t)/α`. For every
large `n` and every `lam` between `n^α` and `d - n^α` which satisfies the divisibility conditions, the
number of simple designs is the Gaussian factor times the exponential of the sum of `J` corrections,
with relative error `C n^(-P)`. Neither `C` nor `n₀` depends on `lam`. -/
theorem number_of_designs (t q : ℕ) (ht : 1 ≤ t) (htq : t < q) (α : ℝ) (hα : 0 < α) (hα' : α < 1)
    (P : ℝ) (hP : 0 < P) (J : ℕ) (hJ : (P + t) / α < J) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        |count t q n lam / (gaussFactor t q n lam *
            Real.exp (∑ j ∈ Icc 1 J, correction t q n lam j)) - 1| ≤ C * (n : ℝ) ^ (-P) := by
  simp only [count_eq]
  exact DesignCount.main t q ht htq α hα hα' P hP J hJ

/-- Theorem 1.2, last claim. The correction of order `j` is at most a constant times `N / m^j`, where
`N = C(n,t)` and `m` is the smaller of `lam` and `d - lam`. -/
theorem size_of_corrections (t q : ℕ) (ht : 1 ≤ t) (htq : t < q) (α : ℝ) (hα : 0 < α) (hα' : α < 1)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ,
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        |correction t q n lam j| ≤
          C * n.choose t / (min (lam : ℝ) ((topIndex t q n : ℝ) - lam)) ^ j :=
  DesignCount.correction_bound t q ht htq α hα hα' j hj

/-- Theorem 1.1. The explicit formula for the number of simple triple systems, when `lam` and
`n - 2 - lam` are at least `n^(2/3 + ε)`. The relative error is at most a constant times `n² / m³`, where
`m` is the smaller of these two numbers. -/
theorem number_of_triple_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ,
      2 ∣ lam * (n - 1) → 3 ∣ lam * n.choose 2 →
      (n : ℝ) ^ (2 / 3 + ε) ≤ lam → (n : ℝ) ^ (2 / 3 + ε) ≤ (n : ℝ) - 2 - lam →
        |count 2 3 n lam / tripleMain n lam - 1| ≤
          C * n ^ 2 / (min (lam : ℝ) ((n : ℝ) - 2 - lam)) ^ 3 := by
  simp only [count_eq]
  exact DesignCount.triple_all ε hε

/-- The logarithm of the number of designs, with an additive error that is explicit up to a constant.
This is a consequence of the two parts of Theorem 1.2. -/
theorem log_number_of_designs (t q : ℕ) (ht : 1 ≤ t) (htq : t < q) (α : ℝ) (hα : 0 < α)
    (hα' : α < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        0 < count t q n lam ∧
        |Real.log (count t q n lam) - Real.log (gaussFactor t q n lam)| ≤
          C * n.choose t / (min (lam : ℝ) ((topIndex t q n : ℝ) - lam)) ^ (1 - δ) := by
  simp only [count_eq]
  exact DesignCount.coarse_all t q ht htq α hα hα' δ hδ

/-- Simple designs exist for every large `n` and every admissible `lam` between `n^α` and `d - n^α`. -/
theorem designs_exist (t q : ℕ) (ht : 1 ≤ t) (htq : t < q) (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        ∃ F : Finset (Finset (Fin n)), IsDesign t q lam F :=
  DesignCount.existence_all t q ht htq α hα hα'

end SimpleDesigns
