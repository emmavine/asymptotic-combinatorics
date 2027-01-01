module

public import Mathlib

@[expose] public section

/-!
# The number of simple designs

Statements only. A simple `t`-`(n,q,lam)` design is a family of `q`-subsets of an
`n`-set such that every `t`-subset lies in exactly `lam` members. `count t q n lam`
is the number of these families on the labelled points `Fin n`.

The targets, from the strongest to the weakest, are `MainTheorem`, `TripleTheorem`
(the explicit case of triples), `CoarseTheorem` and `ExistenceTheorem`.
-/

namespace DesignCount

open Finset MeasureTheory

/-! ## Designs -/

/-- Every block has `q` points and every `t`-set of points lies in exactly `lam` blocks.
A design is a set of blocks, so no block is repeated. -/
def IsDesign (t q lam : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, B.card = q) ∧
    ∀ T : Finset (Fin n), T.card = t → (F.filter fun B => T ⊆ B).card = lam

instance (t q lam n : ℕ) : DecidablePred (IsDesign t q lam (n := n)) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The number of simple `t`-`(n,q,lam)` designs on `Fin n`. -/
def count (t q n lam : ℕ) : ℕ :=
  Fintype.card {F : Finset (Finset (Fin n)) // IsDesign t q lam F}

/-- The necessary divisibility conditions. -/
def Divisible (t q n lam : ℕ) : Prop :=
  ∀ i ≤ t, (q - i).choose (t - i) ∣ lam * (n - i).choose (t - i)

/-! ## The main factor -/

/-- The largest possible index. -/
def topIndex (t q n : ℕ) : ℕ := (n - t).choose (q - t)

/-- The multiplicities `C(n,i) - C(n,i-1)`. -/
def mult (n i : ℕ) : ℕ := n.choose i - if i = 0 then 0 else n.choose (i - 1)

noncomputable section

/-- The density `lam / d`. -/
def density (t q n lam : ℕ) : ℝ := lam / topIndex t q n

/-- The variance `p (1 - p)`. -/
def variance (t q n lam : ℕ) : ℝ := density t q n lam * (1 - density t q n lam)

/-- The Gaussian factor: `(2 π v)^(-N/2) exp (M H(p))` times a product of binomial ratios. -/
def gaussFactor (t q n lam : ℕ) : ℝ :=
  (2 * Real.pi * variance t q n lam) ^ (-((n.choose t : ℕ) : ℝ) / 2) *
    Real.exp (n.choose q * Real.binEntropy (density t q n lam)) *
    ∏ i ∈ range (t + 1),
      (((q - i).choose (t - i) : ℝ) / ((n - t - i).choose (q - t) : ℝ)) ^ ((mult n i : ℝ) / 2)

/-! ## The corrections -/

/-- The blocks, as the coordinates of a Euclidean space. -/
abbrev Blocks (q n : ℕ) : Type := {B : Finset (Fin n) // B.card = q}

/-- Incidence matrix between blocks and `t`-sets. -/
def incidence (t q n : ℕ) : Matrix (Blocks q n) (Blocks t n) ℝ :=
  Matrix.of fun B a => if a.1 ⊆ B.1 then 1 else 0

/-- Orthogonal projection onto the column space of the incidence matrix `A`, which is
`A (Aᵀ A)⁻¹ Aᵀ` because `Aᵀ A` is invertible. -/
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
`projection / v`. Every coefficient is a finite Gaussian moment. -/
def moments (t q n lam : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => ∫ x, expCoeff q n (density t q n lam) m x
    ∂(ProbabilityTheory.multivariateGaussian 0
      ((variance t q n lam)⁻¹ • projection t q n))

/-- The correction `γ_j`: the coefficient of `z^(2j)` in the formal logarithm of `moments`. -/
def correction (t q n lam j : ℕ) : ℝ :=
  (∑ k ∈ Icc 1 (2 * j), (-1 : ℂ) ^ (k + 1) / k *
    PowerSeries.coeff (2 * j) ((moments t q n lam - 1) ^ k)).re

/-! ## The targets -/

/-- The number of designs to any polynomial precision, for every index between `n^α` and
`d - n^α` which satisfies the divisibility conditions. -/
def MainTheorem : Prop :=
  ∀ t q : ℕ, 1 ≤ t → t < q → ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∀ J : ℕ, (P + t) / α < J →
      ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
        (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
          |count t q n lam / (gaussFactor t q n lam *
              Real.exp (∑ j ∈ Icc 1 J, correction t q n lam j)) - 1| ≤ C * (n : ℝ) ^ (-P)

/-- The size of the corrections. -/
def CorrectionBound : Prop :=
  ∀ t q : ℕ, 1 ≤ t → t < q → ∀ α : ℝ, 0 < α → α < 1 → ∀ j : ℕ, 1 ≤ j →
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ,
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        |correction t q n lam j| ≤
          C * n.choose t / (min (lam : ℝ) ((topIndex t q n : ℝ) - lam)) ^ j

/-- The explicit main term for triples. -/
def tripleMain (n lam : ℕ) : ℝ :=
  let p : ℝ := lam / (n - 2)
  let v : ℝ := p * (1 - p)
  3 * 2 ^ (n - 1) /
      ((2 * Real.pi * v) ^ ((n.choose 2 : ℝ) / 2) *
        Real.sqrt (3 * (n - 2) * (2 * ((n : ℝ) - 3)) ^ (n - 1) *
          ((n : ℝ) - 4) ^ (n.choose 2 - n))) *
    Real.exp (n.choose 3 * Real.binEntropy p - ((5 + 1 / v) * n + 13 + 1 / v) / 24)

/-- The explicit formula for triple systems. -/
def TripleTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ,
    2 ∣ lam * (n - 1) → 3 ∣ lam * n.choose 2 →
    (n : ℝ) ^ (2 / 3 + ε) ≤ lam → (n : ℝ) ^ (2 / 3 + ε) ≤ (n : ℝ) - 2 - lam →
      |count 2 3 n lam / tripleMain n lam - 1| ≤
        C * n ^ 2 / (min (lam : ℝ) ((n : ℝ) - 2 - lam)) ^ 3

/-- The logarithm of the count, with an explicit additive error. -/
def CoarseTheorem : Prop :=
  ∀ t q : ℕ, 1 ≤ t → t < q → ∀ α : ℝ, 0 < α → α < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        0 < count t q n lam ∧
        |Real.log (count t q n lam) - Real.log (gaussFactor t q n lam)| ≤
          C * n.choose t / (min (lam : ℝ) ((topIndex t q n : ℝ) - lam)) ^ (1 - δ)

/-- Designs exist for every admissible index which is at least a fixed power of `n`. -/
def ExistenceTheorem : Prop :=
  ∀ t q : ℕ, 1 ≤ t → t < q → ∀ α : ℝ, 0 < α → α < 1 →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        ∃ F : Finset (Finset (Fin n)), IsDesign t q lam F

end

/-! ## Small examples -/

/-- The same number, as a finite search among sets of blocks of size `q`. -/
theorem count_eq (t q n lam : ℕ) : count t q n lam =
    (((univ : Finset (Fin n)).powersetCard q).powerset.filter fun F =>
      ∀ T ∈ (univ : Finset (Fin n)).powersetCard t, (F.filter fun B => T ⊆ B).card = lam).card := by
  rw [count, Fintype.card_subtype]
  congr 1
  ext F
  simp [IsDesign, subset_iff, mem_powersetCard]

/-- The three perfect matchings of four points. -/
theorem count_matchings : count 1 2 4 1 = 3 := by
  rw [count_eq]
  decide +kernel

/-- The twelve cycles of length five on five points. -/
theorem count_cycles : count 1 2 5 2 = 12 := by
  rw [count_eq]
  decide +kernel

/-- Parity excludes cubic graphs on five points, and the divisibility conditions say so. -/
example : ¬ Divisible 1 2 5 3 := fun h => absurd (h 0 (by norm_num)) (by decide)

/-- The divisibility conditions for triples. -/
theorem divisible_triples (n lam : ℕ) :
    Divisible 2 3 n lam ↔ 3 ∣ lam * n.choose 2 ∧ 2 ∣ lam * (n - 1) := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by norm_num), by simpa using h 1 (by norm_num)⟩
  · rintro ⟨h₀, h₁⟩ i hi
    interval_cases i
    · simpa using h₀
    · simpa using h₁
    · simp

end DesignCount
