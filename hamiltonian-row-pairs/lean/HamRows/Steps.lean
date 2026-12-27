module

public import HamRows.Defs

/-!
# The intermediate results, as named propositions

The sections are those of the article `hamiltonian-row-pairs`. "For every history" means: for every Latin rectangle `h` with at most
`n / 1000` rows (or `κ n` rows), with constants and thresholds which do not depend on `h`. The tools of section 2 of the article are
theorems of `Intercalates/`, `Variance/` and `Spectre/` and are used directly in the proofs. The arrows at the end say what each step may use.
-/

@[expose] public section

namespace HamRows

open Filter Finset Equiv Intercalates
open Intercalates.Assembly (EU rounds)
open scoped Topology Classical

variable {n : ℕ}

/-! ## Section 3.1: the determinant -/

/-- **Liu's identity**: the weight of the single cycles, by principal minors and permanents. -/
def Liu : Prop :=
  ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ),
    (n : ℝ) * ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => LongCycle.Long σ), ∏ c, W c (σ c) =
      -∑ S : Finset (Fin n), (-1) ^ S.card * (S.card : ℝ) * (W.submatrix (Subtype.val : S → Fin n) Subtype.val).det *
        (W.submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent

/-- Without the permanents the sum is a determinant, for matrices with all row and column sums `1`. -/
def MinorSum : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ W : Matrix (Fin n) (Fin n) ℝ, (∀ c, ∑ d, W c d = 1) → (∀ d, ∑ c, W c d = 1) →
    -∑ S : Finset (Fin n), (-1) ^ S.card * (S.card : ℝ) * (W.submatrix (Subtype.val : S → Fin n) Subtype.val).det =
      (1 - W + Matrix.of fun _ _ => (n : ℝ)⁻¹).det

/-- The logarithm of `det (1 + X)` for a matrix of small norm, with one term and with three terms. -/
def LogDet : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (a : ℝ), 0 ≤ a → a ≤ 1 / 2 →
    (∀ v : Fin n → ℝ, Spectre.norm2 (X.mulVec v) ≤ a * Spectre.norm2 v) →
      0 < (1 + X).det ∧ |Real.log (1 + X).det - X.trace| ≤ ∑ c, ∑ d, X c d ^ 2 ∧
        |Real.log (1 + X).det - (X.trace - (X ^ 2).trace / 2 + (X ^ 3).trace / 3)| ≤ a ^ 2 * ∑ c, ∑ d, X c d ^ 2

/-- **Proposition 3.1**: `n p_{r,t}` is the determinant, up to `O(1/n)`, for every history. -/
def PairFormula : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n → ∀ r < h.length,
    |n * pH h r - detL h r| ≤ C / n

/-- `n p_{r,t} = e (1 + O(t / n))`, for every history; in particular `p_{r,t} ≤ C / n`. -/
def PairNear : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n → ∀ r < h.length,
    |n * pH h r - Real.exp 1| ≤ C * (h.length / n)

/-! ## Section 3.2: the norm -/

/-- **Lemma 3.2** under the row by row law. -/
def SpecTail : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, 1000 * t ≤ n →
    (qKern n).pr t (fun h => ¬Spec C h) ≤ Real.exp (-(2 * n))

/-! ## Section 4: the new row and several previous rows -/

/-- If the next row forms Hamiltonian pairs with all the rows of `R`, no cycle is closed before the last column. -/
def RevealHam : Prop :=
  ∀ (n : ℕ) (h : List (Perm (Fin n))), Rect h → ∀ R ⊆ range h.length, ∀ T < n,
    ex (hostG h) (fun σ => if ∀ r ∈ R, IsHam (row h r) σ then 1 else 0) ≤ (rKern (hostG h)).pr T (Open_ h R)

/-- **Regularity.** -/
def RegularReveal : Prop :=
  ∀ κ > (0 : ℝ), κ ≤ 1 / 1000 → ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → (h.length : ℝ) ≤ κ * n →
    ∀ m ≤ n, (rKern (hostG h)).pr (n - m) (fun l => ∃ s ≤ n - m, ¬RegAt κ (hostG h) (l.take s)) ≤ (n : ℝ) ^ 3 * Real.exp (-(c * m))

/-- **Forbidden pairs**: as long as the process is regular, at most `δ M / 5` of the `M` remaining columns are forbidden for the
row `r`, when `M ≤ c₀ n`. -/
def ForbiddenReveal : Prop :=
  ∀ δ > (0 : ℝ), δ ≤ 1 / 100 → ∀ κ > (0 : ℝ), κ ≤ 1 / 1000 → 50 * κ ≤ δ →
    ∃ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → (h.length : ℝ) ≤ κ * n → ∀ r < h.length,
      ∀ m ≤ n, (rKern (hostG h)).pr (n - m) (fun l => ∃ s ≤ n - m, (∀ s' ≤ s, RegAt κ (hostG h) (l.take s')) ∧
        ((n - s : ℕ) : ℝ) ≤ c₀ * n ∧ δ / 5 * ((n - s : ℕ) : ℝ) < forb (hostG h) (row h r) (l.take s)) ≤
          (n : ℝ) ^ 3 * Real.exp (-(c * m))

/-- **Coincidences**: as long as the process is regular, at most `δ k M / 5` coincidences, if `k log² n ≤ m`. -/
def CoincideReveal : Prop :=
  ∀ δ > (0 : ℝ), δ ≤ 1 / 100 → ∀ κ > (0 : ℝ), κ ≤ 1 / 1000 →
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → (h.length : ℝ) ≤ κ * n → ∀ R ⊆ range h.length,
      ∀ m ≤ n, (R.card : ℝ) * Real.log n ^ 2 ≤ m → (rKern (hostG h)).pr (n - m) (fun l => ∃ s ≤ n - m,
        (∀ s' ≤ s, RegAt κ (hostG h) (l.take s')) ∧ δ / 5 * (R.card * ((n - s : ℕ) : ℝ)) < coin h R (l.take s)) ≤
          (n : ℝ) ^ 3 * Real.exp (-(c * m))

/-- **Proposition 4.1** for given `δ` and `κ`. -/
def JointAt (δ κ : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → (h.length : ℝ) ≤ κ * n →
    ∀ m : ℕ, (n : ℝ) ^ δ ≤ m → (m : ℝ) ≤ c * n → ∀ R ⊆ range h.length, R.Nonempty → (R.card : ℝ) * Real.log n ^ 2 ≤ m →
      ex (hostG h) (fun σ => if ∀ r ∈ R, IsHam (row h r) σ then 1 else 0) ≤
        Real.exp (-(c * m)) + (C * m / n) ^ ((1 - δ) * R.card)

/-- **Proposition 4.1.** -/
def Joint : Prop := ∀ δ > (0 : ℝ), δ ≤ 1 / 100 → ∀ κ > (0 : ℝ), κ ≤ 1 / 1000 → 50 * κ ≤ δ → JointAt δ κ

/-- **Corollary 4.2**: (a) two previous rows; (b) the tail of the number of rows; (c) an exponential moment. -/
def Tails : Prop :=
  ∀ δ > (0 : ℝ), δ ≤ 1 / 100 → ∀ κ > (0 : ℝ), κ ≤ 1 / 1000 → 50 * κ ≤ δ →
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → (h.length : ℝ) ≤ κ * n →
      (∀ r < h.length, ∀ r' < h.length, r ≠ r' →
        ex (hostG h) (fun σ => hamI (row h r) σ * hamI (row h r') σ) ≤ (n : ℝ) ^ (-2 + 6 * δ)) ∧
      (∀ w : ℝ, (n : ℝ) ^ (4 * δ) ≤ w →
        ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ 2 * Real.exp (-(w * (n : ℝ) ^ (-(3 * δ))))) ∧
      ex (hostG h) (fun σ => Real.exp (2 * (n : ℝ) ^ (-(4 * δ)) * Wh h σ)) ≤ C

/-! ## Section 5: the conditional probabilities in mean square -/

/-- **Lemma 5.2 (a), (c).** -/
def TraceMoments : Prop :=
  ∀ C₁ > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n → Spec C₁ h →
    |ex (hostG h) (Tr 2 h)| ≤ C * n ∧ |ex (hostG h) (Tr 3 h)| ≤ C * (n : ℝ) ^ 2 ∧
      (Reg (hostG h) n h.length (Rn n) → ex (hostG h) (fun σ => Tr 2 h σ ^ 2) ≤ C * (n : ℝ) ^ (13 / 5 : ℝ))

/-- **Lemma 5.2 (b).** -/
def TraceExp : Prop :=
  ∀ C₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n → Spec C₁ h →
    ex (hostG h) (fun σ => Real.exp (c * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + c * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4)) ≤ C

/-- **Proposition 5.1**, under the uniform law. -/
def MeanSquare : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, 1000 * t ≤ n → ∀ r < t,
    (n : ℝ) ^ 3 * EU n (fun F => (pH (rounds t F) r - Real.exp 1 / n) ^ 2) ≤ ε

/-- **Corollary 5.3**, uniformly in the number `m` of rows. -/
def DeltaSmall : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 1000 * m ≤ n →
    EU n (fun F => DeltaL (rounds m F)) ≤ ε * ((m : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ)) ∧
      EU n (fun F => DeltaL (rounds m F) ^ 2) ≤ ε * ((m : ℝ) ^ 4 / (n : ℝ) ^ 3) ∧
      (qKern n).E m DeltaL [] ≤ ε * ((m : ℝ) ^ 2 / n)

/-! ## Section 6: the first rows -/

/-- Coefficients of the sums over pairs of rows. -/
def Coef (u : ℕ → ℕ → ℝ) : Prop := ∀ r s, |u r s| ≤ 1

/-- **Lemma 6.2**, uniformly in the coefficients. -/
def SquaresAt (κ : ℝ) : Prop :=
  (∀ c₁ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ L : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) ≤ κ * n → L * n ≤ (m : ℝ) ^ 2 →
    ∀ u, Coef u → c₁ * (m : ℝ) ^ 2 / n ≤ Vu u m n → (qKern n).pr m (fun h => ε < |PhiL u h - 1|) ≤ ε) ∧
  ∀ c₁ > (0 : ℝ), ∀ c₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) ≤ κ * n → c₂ * n ≤ m →
    ∀ u, Coef u → c₁ * (m : ℝ) ^ 2 / n ≤ Vu u m n → |(qKern n).E m (PhiL u) [] - 1| ≤ ε

def Squares : Prop := ∃ κ > (0 : ℝ), κ ≤ 1 / 1000 ∧ SquaresAt κ

/-- **Proposition 6.1**, along sequences: the characteristic functions of the normalised sums under the uniform law, those of the
martingale under the row by row law, and the second moment of the martingale. -/
def FirstRowsAt (κ : ℝ) : Prop :=
  ∀ (m : ℕ → ℕ) (u : ℕ → ℕ → ℕ → ℝ) (c₁ : ℝ), 0 < c₁ → (∀ n, (m n : ℝ) ≤ κ * n) → (∀ n, Coef (u n)) →
    (∀ᶠ n : ℕ in atTop, c₁ * (m n : ℝ) ^ 2 / n ≤ Vu (u n) (m n) n) → Tendsto (fun n : ℕ => (m n : ℝ) ^ 2 / n) atTop atTop →
      (∀ v : ℝ, Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (v * (statL (u n) (rounds (m n) F) / √(Vu (u n) (m n) n)) : ℝ)))
        atTop (𝓝 (Complex.exp (-((v ^ 2 / 2 : ℝ) : ℂ))))) ∧
      (∀ v : ℝ, Tendsto (fun n => (qKern n).E (m n) (fun h =>
        Complex.exp (Complex.I * (v * (martL (u n) h / √(Vu (u n) (m n) n)) : ℝ))) []) atTop (𝓝 (Complex.exp (-((v ^ 2 / 2 : ℝ) : ℂ))))) ∧
      ∀ c₂ > (0 : ℝ), (∀ᶠ n : ℕ in atTop, c₂ * n ≤ m n) →
        Tendsto (fun n => (qKern n).E (m n) (fun h => martL (u n) h ^ 2) [] / Vu (u n) (m n) n) atTop (𝓝 1)

def FirstRows : Prop := ∃ κ > (0 : ℝ), κ ≤ 1 / 1000 ∧ FirstRowsAt κ

/-! ## Section 8: uniform integrability -/

/-- **Proposition 8.2** for the whole centred sum, under the uniform law. -/
def UniformSquare : Prop :=
  ∃ κ > (0 : ℝ), κ ≤ 1 / 1000 ∧ ∀ c₁ > (0 : ℝ), ∀ c₂ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ L : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
    (m : ℝ) ≤ κ * n → c₂ * n ≤ m → ∀ u, Coef u → c₁ * (m : ℝ) ^ 2 / n ≤ Vu u m n →
      EU n (fun F => if L * √n < |statL u (rounds m F)| then statL u (rounds m F) ^ 2 / n else 0) ≤ ε

/-! ## The arrows. The theorems of the other folders may be used in all of them. -/

def StepPair : Prop := Liu → MinorSum → LogDet → PairFormula
def StepNear : Prop := LogDet → PairFormula → PairNear
def StepJoint : Prop := RevealHam → RegularReveal → ForbiddenReveal → CoincideReveal → Joint
def StepTails : Prop := Joint → Tails
def StepTraceExp : Prop := TraceMoments → TraceExp
def StepMeanSquare : Prop := LogDet → PairFormula → PairNear → SpecTail → TraceMoments → TraceExp → MeanSquare
def StepDelta : Prop := PairNear → MeanSquare → DeltaSmall
def StepSquares : Prop := PairNear → DeltaSmall → Tails → Squares
def StepFirstRows : Prop := PairNear → DeltaSmall → Tails → Squares → FirstRows
def StepRowsNormal : Prop := FirstRows → TheoremRowsNormal
def StepRowsPoisson : Prop := PairNear → DeltaSmall → Tails → TheoremRowsPoisson
def StepDegree : Prop := PairNear → MeanSquare → TheoremDegree
def StepUniform : Prop := PairNear → DeltaSmall → Tails → FirstRows → UniformSquare
def StepMoments : Prop := UniformSquare → TheoremNormal → TheoremMean ∧ TheoremVariance

end HamRows
