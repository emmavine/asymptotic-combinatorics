module

public import LatinSeq.Theorem

@[expose] public section

/-!
# A polynomial rate for the relative entropy: the intermediate statements

Each statement is the one of `LatinSeq/Steps.lean` with an explicit error in place of
`∀ ε`. `As n = n^(1/200)`. The proofs of `LatinSeq` give these errors: only the end of each proof changes.
-/

namespace Variance.Rate

open Finset Filter Equiv LatinSeq
open LatinSeq.Counting (As)
open scoped Classical Topology

noncomputable section

/-- Few rows: the number of regular graphs of small degree. -/
def SparseRate : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 2 * bsize n →
    ((regs n k).card : ℝ) ≤
      (1 + C / As n) * (((n * k).factorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2)))

/-- The Gaussian estimate. -/
def GaussRate : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → Ik n k ≤ (1 + C / As n) * gaussMain n k

/-- Concentration for `b` rows. -/
def SmallBlockRate : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, Emu n (bsize n) (fun G => (ff n (bsize n) G - 1) ^ 2) ≤ C / As n

def TwoBlocksRate : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop,
    ∑ σ : Fin (bsize n + bsize n) → Perm (Fin n),
      qW σ * ff n (bsize n) (colourGraph (σ ∘ Fin.castAdd (bsize n))) *
        ff n (bsize n) (colourGraph (σ ∘ Fin.natAdd (bsize n))) ≤ 1 + C / As n

/-- The entropy gain. -/
def GainRate : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop,
    Epre n (n - bsize n) (fun σ => Real.log (ff n (bsize n) (rem σ))) ≤ Kn n / 2 + C / As n

/-- The upper bound on the mean number of perfect matchings at the degrees `4 j < n`. -/
def MeanUpperRate : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → 4 * j < n →
    Real.log (zbar n j) ≤ Real.log ((n.factorial : ℝ) * pdens n j ^ n) + Emu n j (Ptaylor L n j) +
      D * (((n : ℝ) ^ 2)⁻¹ + (j : ℝ) ^ (-(3 / 2 : ℝ)))

/-- Concentration summed over the degrees. -/
def ConcentrationRate : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop,
    ∑ j ∈ Icc (bsize n) (n - bsize n), Emu n j (fun G => |(Z G : ℝ) / zbar n j - 1|) ≤ C * As n ^ (-(1 / 2 : ℝ))

/-- The lower bound for the number of Latin squares. -/
def LowerRate : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, 1 - C * As n ^ (-(1 / 4 : ℝ)) ≤ (numLatin n : ℝ) / Pz n n

/-- Comparison of the logarithms, uniformly over the Latin squares `F`. -/
def ComparisonRate : Prop :=
  ∃ (U : Finset Word) (C : ℝ), (∀ w ∈ U, w.Admissible) ∧ 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ F ∈ facts n n,
    ∑ j ∈ Ioc (bsize n) n, (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j)) ≤
      C / bsize n * (1 + ∑ w ∈ U, Xw w F)

/-- **The rate**: the relative entropy of the first `t ≤ n - b` rows is `O(n^(-c))`. -/
def EntropyRate : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t + blockSize n ≤ n → relEnt n t ≤ C * (n : ℝ) ^ (-c)

/-! ## The implications between them. The other inputs are theorems of `LatinSeq`. -/

def StepSmallBlock : Prop := GaussRate → GaussTail → SparseRate → SmallBlockRate
def StepTwoBlocks : Prop := SmallBlockRate → TwoBlocksRate
def StepGain : Prop := TwoBlocksRate → GainRate
def StepMeanUpper : Prop :=
  InclusionExpansion → NormTailRegular → CountVariance → ZeroFree → LatinSeq.Templates → TaylorVariance → DenseMain →
    MeanUpperRate
def StepConcentration : Prop :=
  NormTailRegular → ZeroFree → TaylorVariance → DenseMain → MeanUpperRate → ConcentrationRate
def StepLower : Prop := SmallBlockRate → ConcentrationRate → LowerRate
def StepComparison : Prop :=
  InclusionExpansion → NormTailRegular → NormTailColours → ZeroFree → LatinSeq.Templates → ComparisonRate
def StepEntropy : Prop := LowerRate → GainRate → ComparisonRate → XwBound → EntropyRate

/-- The intermediate results, proved in `Variance/Rate/Main.lean`. -/
structure Results : Prop where
  sparse : SparseRate
  gauss : GaussRate
  smallBlock : StepSmallBlock
  twoBlocks : StepTwoBlocks
  gain : StepGain
  meanUpper : StepMeanUpper
  concentration : StepConcentration
  lower : StepLower
  comparison : StepComparison
  entropy : StepEntropy

theorem entropyRate_of (R : Results) : EntropyRate := by
  have L := LatinSeq.results
  have mom := L.moments L.normExp
  have incl := L.inclusion mom
  have norm := L.normRegular mom
  have cvar := L.countVariance mom
  have var := L.taylorVariance cvar L.templates
  have dense := L.dense L.normExp L.zeroFree L.templates var
  have small := R.smallBlock R.gauss L.gaussTail R.sparse
  have mean := R.meanUpper incl norm cvar L.zeroFree L.templates var dense
  exact R.entropy (R.lower small (R.concentration norm L.zeroFree var dense mean)) (R.gain (R.twoBlocks small))
    (R.comparison incl norm L.normColours L.zeroFree L.templates) (L.xw L.avoid)

end

end Variance.Rate
