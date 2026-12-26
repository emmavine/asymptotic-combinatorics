module

public import Variance.Statement
public import Variance.Rate.Steps
public import Intercalates.Assembly.Blocks

@[expose] public section

/-!
# The intermediate results, as named propositions

The numbers of lemmas and propositions in this folder are those of a draft. With respect to it, the formal proof has four
simplifications:

* lemma 2 (coupling) is used in its dual form, for Lipschitz functions; it is internal to `RowMgf`;
* the truncation is the inf-convolution of `Y_A` with a multiple of the Hamming distance (`RowTrunc`), so that it is
  Lipschitz by definition;
* no dyadic levels in proposition 7 (`StarTail`);
* proposition 9 is replaced by a bounded fourth moment (`FourthQ`).

`κ = 1/1000`; constants and thresholds never depend on the history, on `A`, on the blocks.
-/

namespace Variance

open Finset Equiv Filter Intercalates
open Intercalates.Assembly (EU rounds blockS bmain)
open Schedules (Kern)
open scoped Topology

variable {n : ℕ}

/-! ## The two comparisons of the laws -/

/-- **Donsker-Varadhan** for the first `t` rows. -/
def Donsker : Prop :=
  ∀ (n t : ℕ), t ≤ n → ∀ (f : List (Perm (Fin n)) → ℝ) (lam : ℝ), 0 < lam →
    EU n (fun F => f (rounds t F)) ≤
      (LatinSeq.relEnt n t + Real.log ((qKern n).E t (fun h => Real.exp (lam * f h)) [])) / lam

/-- **Crude comparison**: the density is at most `e^{C n log² n}`. -/
def Crude : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ≤ n, ∀ f : List (Perm (Fin n)) → ℝ, (∀ h, 0 ≤ f h) →
    EU n (fun F => f (rounds t F)) ≤ Real.exp (C * (n * Real.log n ^ 2)) * (qKern n).E t f []

/-! ## One row, for every past -/

/-- **Lemma 3.** A function of the restriction of `σ` to at most `n / 2` columns, `L`-Lipschitz for the Hamming
distance, is subgaussian with variance `O(L² n)` under the uniform law on the perfect matchings of an almost complete
host. -/
def RowMgf : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ D : Finset (Fin n), 2 * D.card ≤ n → ∀ (φ : Perm (Fin n) → ℝ) (L : ℝ), 0 ≤ L →
      (∀ σ τ : Perm (Fin n), |φ σ - φ τ| ≤ L * (D.filter fun c => σ c ≠ τ c).card) → ∀ lam : ℝ,
        ex G (fun σ => Real.exp (lam * (φ σ - ex G φ))) ≤ Real.exp (C * (lam ^ 2 * (L ^ 2 * n)))

/-- The petals of the entry of the row `k` in the column `c`, inside the columns `D`: the pairs (row, column) which form
an intercalate with this entry. -/
def petals (D : Finset (Fin n)) (h : List (Perm (Fin n))) (k : ℕ) (c : Fin n) : ℕ :=
  ((range h.length ×ˢ D).filter fun p => p.1 ≠ k ∧ p.2 ≠ c ∧ row h k p.2 = row h p.1 c ∧ row h k c = row h p.1 p.2).card

/-- The contribution of the entries of the row `k` with more than `w` petals. -/
noncomputable def excRow (w : ℝ) (D : Finset (Fin n)) (h : List (Perm (Fin n))) (k : ℕ) : ℝ :=
  ∑ c ∈ D, if w < petals D h k c then (petals D h k c : ℝ) else 0

/-- **Truncation, and lemma 5.** `Y_A` is a subgaussian function `Ŷ ≤ Y_A` up to the entries with more than `n^η`
petals. The family `𝒟` of sets of columns does not depend on the past. -/
def RowTrunc : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 / 100 → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ 𝒟 : Finset (Finset (Fin n)), 𝒟.card ≤ 25 ∧
    (∀ D ∈ 𝒟, 2 * D.card ≤ n) ∧ ∀ (A : Finset ℕ) (h : List (Perm (Fin n))), Rect h → 1000 * h.length ≤ n →
      ∃ Yt : Perm (Fin n) → ℝ, (∀ σ, Yt σ ≤ YA A h σ) ∧
        (∀ σ ∈ nextSet h, YA A h σ - Yt σ ≤ ∑ D ∈ 𝒟, excRow ((n : ℝ) ^ η) D (h ++ [σ]) h.length) ∧
        BA A h - ex (hostG h) Yt ≤ 1 ∧
        ∀ lam : ℝ, ex (hostG h) (fun σ => Real.exp (lam * (Yt σ - ex (hostG h) Yt))) ≤
          Real.exp (C * (lam ^ 2 * (n : ℝ) ^ (1 + 2 * η)))

/-! ## The whole process -/

/-- `∑_{t ∈ S} B_A(t)`, over the first rows of the history. -/
noncomputable def sumB (A S : Finset ℕ) (h : List (Perm (Fin n))) : ℝ :=
  ∑ t ∈ (range h.length).filter (· ∈ S), BA A (h.take t)

/-- **Proposition 4.** The conditional means are concentrated at the scale `n`, for all `lam`. -/
def MeanMgf : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (A S : Finset ℕ) (T : ℕ), 1000 * T ≤ n → ∃ b : ℝ, ∀ lam : ℝ,
    (qKern n).E T (fun h => Real.exp (lam * (sumB A S h - b))) [] ≤
      Real.exp (C * (lam ^ 2 * (n : ℝ) ^ 2 + |lam| * n))

/-- **Proposition 7.** Entries with many petals. -/
def StarTail : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 / 100 → ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T : ℕ, 1000 * T ≤ n →
    ∀ D : Finset (Fin n), 2 * D.card ≤ n → ∀ u > (0 : ℝ),
      (qKern n).pr T (fun h => u ≤ ∑ k ∈ range T, excRow ((n : ℝ) ^ η) D h k) ≤
        Real.exp (-(c * max (u ^ (2 / 3 : ℝ)) ((n : ℝ) ^ η)))

/-- The normalised number of intercalates of two blocks of rows, at the beginning. -/
noncomputable def zst {l : ℕ} (h : List (Perm (Fin n))) (ℓ : Fin l → ℕ) (a b : Fin l) : ℝ :=
  ((blockStat h ℓ a b : ℝ) - blockMain ℓ a b) / n

/-- **Proposition 8.** -/
def TailQ : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 / 100 → ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (l : ℕ) (ℓ : Fin l → ℕ),
    1000 * ∑ a, ℓ a ≤ n → ∀ a b : Fin l, a ≤ b → ∀ u ≥ C,
      (qKern n).pr (∑ a, ℓ a) (fun h => u ≤ |zst h ℓ a b|) ≤
        C * Real.exp (-(c * (u ^ 2 * (n : ℝ) ^ (-(2 * η))))) + C * Real.exp (-(c * (u * n) ^ (2 / 3 : ℝ)))

/-- **Proposition 9**, in the form of a bounded fourth moment. -/
def FourthQ : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (l : ℕ) (ℓ : Fin l → ℕ), 1000 * ∑ a, ℓ a ≤ n → ∀ a b : Fin l, a ≤ b →
    (qKern n).E (∑ a, ℓ a) (fun h => zst h ℓ a b ^ 4) [] ≤ C

/-! ## The conclusion -/

/-- **Uniform integrability**: the number of intercalates of two of the `K` interleaved blocks is uniformly square integrable
under the uniform law. -/
def BlockUI : Prop :=
  ∀ K : ℕ, 2001 ≤ K → ∀ x y : Fin K, x ≤ y → ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ᶠ n : ℕ in atTop,
    EU n (fun F => if L < |((blockS K F x y : ℝ) - bmain K n x y) / n| then
      (((blockS K F x y : ℝ) - bmain K n x y) / n) ^ 2 else 0) ≤ ε

/-! ## The implications between them -/

def StepTrunc : Prop := RowMgf → RowTrunc
def StepMean : Prop := RowMgf → MeanMgf
def StepTail : Prop := RowTrunc → StarTail → MeanMgf → TailQ
def StepFourth : Prop := MeanMgf → FourthQ
def StepBlockUI : Prop := Rate.EntropyRate → Donsker → Crude → TailQ → FourthQ → BlockUI
def StepMoment : Prop := BlockUI → TheoremSecondMoment
def StepVariance : Prop := TheoremSecondMoment → TheoremVariance

end Variance
