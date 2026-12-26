module

public import Intercalates.Statement

@[expose] public section

/-!
# Two more statements of the article: few rows, and subsquares

This file uses Mathlib, `LatinSeq/Statement.lean` and `Intercalates/Statement.lean`. It only states.
The proofs are in `Intercalates/Extra/`.

* `TheoremRows` (theorem B(b) of the article): if `k = o(n^(1/3))`, the law of the first `k` rows of a uniformly random
  Latin square is within `o(1)`, in total variation, of the uniform law on the `k × n` Latin rectangles.
* `TheoremSubsquares` (**a theorem of Allsop and Wanless**, reproved in the article): with probability `1 - o(1)` a
  uniformly random Latin square of order `n` has no proper subsquare of any order `m ≥ 4`.

Origin. For the comparison in total variation see also Mira, preprint hexagon:2612.02237v1, Corollary 5.3. The theorem of
Allsop and Wanless is in *Subsquares in random Latin rectangles*, arXiv:2409.08446; they prove more.
-/

namespace Intercalates

open Filter Finset
open scoped Topology

/-- The number of `k × n` Latin rectangles. -/
noncomputable def numRectangles (n k : ℕ) : ℕ :=
  Nat.card {σ : Fin k → Equiv.Perm (Fin n) // LatinSeq.IsRectangle σ}

open scoped Classical in
/-- The uniform law on the `k × n` Latin rectangles. -/
noncomputable def rectangleLaw (n k : ℕ) (σ : Fin k → Equiv.Perm (Fin n)) : ℝ :=
  if LatinSeq.IsRectangle σ then (numRectangles n k : ℝ)⁻¹ else 0

-- The numeral `2` contains a proof of `Nat.AtLeastTwo 2`. In `Challenge.lean` Lean shares the one of `tvDist`; this line
-- does the same here, so that the two definitions of `rowsDist` are identical, not only equal.
set_option linter.auxLemma false in
attribute [local instance] LatinSeq.tvDist._proof_1 in
/-- Total variation distance between the law of the first `k` rows of a uniform Latin square and the uniform law on the
`k × n` Latin rectangles. -/
noncomputable def rowsDist (n k : ℕ) : ℝ :=
  (1 / 2) * ∑ σ : Fin k → Equiv.Perm (Fin n), |LatinSeq.uniformLaw n k σ - rectangleLaw n k σ|

/-- **Theorem B(b).** Few rows of a random Latin square are almost a random Latin rectangle. -/
def TheoremRows : Prop :=
  ∀ k : ℕ → ℕ, Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => rowsDist n (k n)) atTop (𝓝 0)

/-- A subsquare of order `m`: `m` rows, `m` columns and `m` symbols, the cells of these rows and columns containing only
these symbols. It is proper if `m < n`. -/
def HasSubsquare {n : ℕ} (F : Fin n → Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  ∃ R C S : Finset (Fin n), R.card = m ∧ C.card = m ∧ S.card = m ∧ ∀ i ∈ R, ∀ c ∈ C, F i c ∈ S

/-- **Theorem C (Allsop and Wanless).** -/
def TheoremSubsquares : Prop :=
  Tendsto (fun n : ℕ => prob n fun F => ∃ m, 4 ≤ m ∧ m < n ∧ HasSubsquare F m) atTop (𝓝 0)

end Intercalates
