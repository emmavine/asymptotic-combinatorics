module

public import Intercalates.Defs

@[expose] public section

/-!
# The intermediate results, as named propositions

This file only states. The first part contains the estimates (`EdgeProbability`, ..., `Proposition12`), numbered as in
a draft of the article; the second part contains the implications between them (`Step...`), which are proved
independently of each other. All of them are proved: see `results` in `Intercalates/TheoremNormal.lean`.

Conventions: `κ = 1/1000`; the constants `C` and the threshold `n₀` are absolute (they never depend on the history, on
`A`, on `t`); `R_n = n^(3/5)`; the scale of `Y^A`, `V^A` is that of the paper (unordered pairs).
-/

namespace Intercalates

open Finset Equiv Filter
open Schedules (Kern pathSum blockStart)
open scoped Topology

/-! ## Lemmas 1 and 2: uniform perfect matchings of an almost complete host -/

/-- **Lemma 1(b)** for the whole host: every edge has probability `(1 + O(1/n)) / j`, `j = n - t`. -/
def EdgeProbability : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ e ∈ edges G, |((n : ℝ) - t) * PrS G {e} - 1| ≤ C / n

/-- **Lemma 1(a)**, repeated: each new prescribed edge costs a factor at most `2 / n`. No regularity, no condition on `W'`
except its size. -/
def CrudeContaining : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ W W' : Finset (Fin n × Fin n), W ⊆ W' → 10 * W'.card ≤ n →
      (((matchings G).filter fun σ => ∀ e ∈ W', σ e.1 = e.2).card : ℝ) ≤
        (2 / (n : ℝ)) ^ (W' \ W).card * ((matchings G).filter fun σ => ∀ e ∈ W, σ e.1 = e.2).card

/-- **Lemma 2**: the probability of at most 8 disjoint edges, without regularity (error `(t+1)/n²`) and under `Reg`
(error `R/n²`). -/
def Expansion : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ S ⊆ edges G, Matched S → S.card ≤ 8 →
      |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G 0 S / ((n : ℝ) - t)| ≤ C * (((t : ℝ) + 1) / (n : ℝ) ^ 2) ∧
      ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
        |((n : ℝ) - t) ^ S.card * PrS G S - 1 - coef G ((t : ℝ) / n) S / ((n : ℝ) - t)| ≤ C * (R / (n : ℝ) ^ 2)

/-! ## Lemmas 3 and 4: centred moments -/

/-- **Lemma 3.** `H` is the set of the distinct edges, `k` gives the multiplicities, `I` the isolated simple edges. -/
def MomentBound : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ H ⊆ edges G, H.card ≤ 8 → ∀ I, Isolated H I → ∀ k : Fin n × Fin n → ℕ, (∀ e ∈ H, 1 ≤ k e) → (∀ e ∈ I, k e = 1) →
      |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C / (n : ℝ) ^ H.card ∧
      (I.Nonempty → |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C / (n : ℝ) ^ (H.card + 1)) ∧
      (3 ≤ I.card → ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
        |ex G (fun σ => ∏ e ∈ H, me ((n : ℝ) - t) e σ ^ k e)| ≤ C * R / (n : ℝ) ^ (H.card + 2))

/-- **Lemma 4.** Variance of a linear statistic; the constant `c` is free. -/
def VarianceBound : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ (w : Fin n × Fin n → ℝ) (c : ℝ),
      ex G (fun σ => ((∑ x, w (x, σ x)) - ex G (fun σ => ∑ x, w (x, σ x))) ^ 2) ≤ C / n * ∑ e ∈ edges G, (w e - c) ^ 2

/-! ## Lemmas 5 and 6: the process -/

/-- **Lemma 5.** Regularity at all times up to `n / 1000`. -/
def RegularWhp : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (qKern n).pr (n / 1000) (fun h => ∃ t ≤ n / 1000, ¬Reg (hostG (h.take t)) n t (Rn n)) ≤
      Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20))

/-- **Lemma 6.** At most 12 coloured edges, at most 4 of each colour, have probability `n^(-r) (1 + O(1/n))`. -/
def ColouredEdges : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T : ℕ, 1000 * T ≤ n → ∀ H : Finset (Cons n), Compat H → H.card ≤ 12 →
    (∀ i, (H.filter fun c => c.1 = i).card ≤ 4) → (∀ c ∈ H, c.1 < T) →
      |(n : ℝ) ^ H.card * (qKern n).pr T (fun h => ∀ c ∈ H, Holds c h) - 1| ≤ C / n

/-- Second moment of a number of motifs with `r ≤ 6` coloured edges, at most two of each colour, when a motif which is
present meets at most `M` others. -/
def MotifMoment : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T : ℕ, 1000 * T ≤ n → ∀ (ι : Type) (I : Finset ι) (H : ι → Finset (Cons n)) (r : ℕ),
    r ≤ 6 → (∀ i ∈ I, Compat (H i) ∧ (H i).card = r ∧ (∀ k, ((H i).filter fun c => c.1 = k).card ≤ 2) ∧
      ∀ c ∈ H i, c.1 < T) →
    ∀ M : ℝ, 0 ≤ M →
      (∀ h : List (Perm (Fin n)), h.length = T → Rect h → ∀ i ∈ I, (∀ c ∈ H i, Holds c h) →
        ((I.filter fun i' => (∀ c ∈ H i', Holds c h) ∧ ¬Disjoint (H i) (H i')).card : ℝ) ≤ M) →
      |(qKern n).E T (fun h => (motif I H h : ℝ)) [] - I.card / (n : ℝ) ^ r| ≤ C / n * (I.card / (n : ℝ) ^ r) ∧
      (qKern n).E T (fun h => ((motif I H h : ℝ) - I.card / (n : ℝ) ^ r) ^ 2) [] ≤
        C / n * (I.card / (n : ℝ) ^ r) ^ 2 + M * (2 * (I.card / (n : ℝ) ^ r))

/-! ## Section 3: 4-cycles and their drift -/

/-- **(5)**: `c_A(e)` is close to `a_t t / n` in quadratic mean. -/
def CodegreeSum : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Finset ℕ), ∀ t ≤ n / 1000,
    (qKern n).E t (fun h => ∑ e ∈ edges (hostG h), ((cA A h e : ℝ) - aA A t * ((t : ℝ) / n)) ^ 2) [] ≤ C * (n : ℝ) ^ 3

/-- **Lemma 10.** Variance of `V*`. -/
def CollisionVariance : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Fin n → Fin n → Prop) [DecidableRel G] (t : ℕ), IsHost G n t → 1000 * t ≤ n →
    ∀ R : ℝ, 1 ≤ R → R ≤ n → Reg G n t R →
      ex G (fun σ => ((coll G σ : ℝ) - ex G (fun σ => (coll G σ : ℝ))) ^ 2) ≤ C * ((n : ℝ) ^ 2 * R)

/-- **Lemma 8.** The number of 4-cycles of `F_t` is concentrated. -/
def SquaresConc : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ → ℝ, ∀ t ≤ n / 1000,
    (qKern n).E t (fun h => |(squares (hostG h) : ℝ) - k t|) [] ≤ C * ((n : ℝ) ^ 2 * Rn n)

/-- **(7)**: the variance of `Y^A_{t+1}` is `O(n)` for every history, without regularity. -/
def VarianceAny : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Finset ℕ) (h : List (Perm (Fin n))), Rect h → 1000 * h.length ≤ n →
    ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 2) ≤ C * n

/-- **Lemma 9.** `V^A_t` is concentrated, and its mean. -/
def OppositeConc : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A : Finset ℕ,
    (∃ v : ℕ → ℝ, ∀ t ≤ n / 1000, (qKern n).E t (fun h => |VA A h - v t|) [] ≤ C * (n : ℝ) ^ ((9 : ℝ) / 5)) ∧
    ∀ t ≤ n / 1000, |(qKern n).E t (VA A) [] - aA A t * (t : ℝ) ^ 2 / 2| ≤ C * (aA A t * ((t : ℝ) + 1))

/-- **(6)**: the conditional mean `B^A_t`, for every history. -/
def MeanRow : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (A : Finset ℕ) (h : List (Perm (Fin n))), Rect h → 1000 * h.length ≤ n →
    |BA A h - (aA A h.length * ((n : ℝ) * ((n : ℝ) - 2 * h.length + 1) / 2) + VA A h) / ((n : ℝ) - h.length) ^ 2 *
        (1 - 1 / n)| ≤ C * (aA A h.length * ((h.length : ℝ) + 1) / (n : ℝ) ^ 2)

/-- **Lemma 11(a).** -/
def MeanConc : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A : Finset ℕ, ∃ b : ℕ → ℝ, ∀ t ≤ n / 1000,
    (qKern n).E t (fun h => |BA A h - b t|) [] ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5) ∧
    |b t - aA A t / 2| ≤ C * (aA A t * ((t : ℝ) + 1) / (n : ℝ) ^ 2 + (n : ℝ) ^ (-(1 : ℝ) / 5))

/-- **Lemma 11(b).** -/
def CovConc : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A A' : Finset ℕ, A = A' ∨ Disjoint A A' → ∀ t ≤ n / 1000,
    (qKern n).E t (fun h => |ex (hostG h) (fun σ => (YA A h σ - BA A h) * (YA A' h σ - BA A' h)) -
      if A = A' then aA A t / 2 else 0|) [] ≤ C * Rn n

/-- **Lemma 11(c)**, in expectation. -/
def FourthBound : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A : Finset ℕ, ∀ t ≤ n / 1000,
    (qKern n).E t (fun h => ex (hostG h) (fun σ => (YA A h σ - BA A h) ^ 4)) [] ≤ C * ((n : ℝ) ^ 2 * Rn n)

/-! ## Section 4: the law of the blocks under `Q` -/

/-- **Proposition 12**: under `Q`, the normalised counts of blocks placed at the beginning (at most `n / 1000` rows in
all) tend jointly to independent centred Gaussians, and the centrings are explicit up to
`C ℓ_a ℓ_b T / n² + o(n)`. Only the pairs `a ≤ b` matter. -/
def Proposition12 : Prop :=
  ∃ C : ℝ, ∀ (l : ℕ) (x : Fin l → ℝ) (ℓ : ℕ → Fin l → ℕ), (∀ a, 0 < x a) →
    (∀ n, 1000 * ∑ a, ℓ n a ≤ n) →
    (∀ a, Tendsto (fun n => (ℓ n a : ℝ) / n) atTop (𝓝 (x a))) →
    ∃ c : ℕ → Fin l → Fin l → ℝ,
      (∀ lam : Fin l → Fin l → ℝ,
        Tendsto (fun n => (qKern n).E (∑ a, ℓ n a)
          (fun h => Complex.exp (Complex.I * ((∑ a, ∑ b ∈ Ici a,
            lam a b * (((blockStat h (ℓ n) a b : ℝ) - c n a b) / n)) : ℝ))) [])
          atTop (𝓝 (Complex.exp (-(((∑ a, ∑ b ∈ Ici a, lam a b ^ 2 * blockVar x a b) / 2 : ℝ) : ℂ))))) ∧
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin l, a ≤ b →
        |c n a b - blockMain (ℓ n) a b| ≤ C * ((ℓ n a : ℝ) * ℓ n b * (∑ a', ℓ n a' : ℕ) / (n : ℝ) ^ 2) + ε * n

/-! ## Section 6: exponential moments -/

/-- **(11)**: exponential moments of `Y_{t+1} - B_t` (all the previous rows), for every history. -/
def ExpMoment : Prop :=
  ∃ C : ℝ, ∃ θ₀ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n →
    ∀ θ : ℝ, |θ| ≤ θ₀ →
      ex (hostG h) (fun σ => Real.exp (θ / n * (YA (range h.length) h σ - BA (range h.length) h))) ≤
        Real.exp (C * θ ^ 2 / n)

/-! ## The arrows -/

/-- Lemmas 3 and 4. -/
def StepMoments : Prop := Expansion → MomentBound
def StepVariance : Prop := MomentBound → VarianceBound
/-- Lemma 5. -/
def StepRegular : Prop := EdgeProbability → RegularWhp
/-- Lemma 6, the moments of the motifs, estimate (5). -/
def StepColoured : Prop := Expansion → ColouredEdges
def StepMotif : Prop := ColouredEdges → MotifMoment
def StepCodegree : Prop := MotifMoment → CodegreeSum
/-- Lemmas 10 and 8. -/
def StepCollision : Prop := MomentBound → VarianceBound → CollisionVariance
def StepSquares : Prop := Expansion → VarianceBound → RegularWhp → SquaresConc
/-- Equations (6) and (7), lemma 9. -/
def StepMeanRow : Prop := Expansion → MeanRow
def StepVarianceAny : Prop := MomentBound → VarianceBound → VarianceAny
def StepOpposite : Prop := Expansion → VarianceBound → RegularWhp → MotifMoment → CodegreeSum → CollisionVariance →
  SquaresConc → VarianceAny → OppositeConc
/-- Lemma 11 (a) and (b). -/
def StepMeanConc : Prop := Expansion → RegularWhp → OppositeConc → MeanRow → MeanConc
def StepCov : Prop := MomentBound → VarianceBound → RegularWhp → CodegreeSum → OppositeConc → VarianceAny → CovConc
/-- Lemma 11 (c). -/
def StepFourth : Prop := MomentBound → RegularWhp → FourthBound
/-- Proposition 12. -/
def StepBlocks : Prop := MeanConc → CovConc → FourthBound → Proposition12
/-- From `Q` to the uniform law. -/
def StepAssembly : Prop := Proposition12 → LatinSeq.TheoremTVLinear → TheoremNormal
/-- Estimate (11). -/
def StepExpMoment : Prop := CrudeContaining → VarianceAny → ExpMoment
/-- The mean. -/
def StepMean : Prop := ExpMoment → MeanRow → LatinSeq.TheoremEntropyLinear → TheoremMean

end Intercalates
