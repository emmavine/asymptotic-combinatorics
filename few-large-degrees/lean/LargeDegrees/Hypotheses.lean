module

public import LargeDegrees.ImportedStatement
public import BoundedDegree.Upper

@[expose] public section

/-!
# The steps of the article, as named statements

None of them is a theorem here. `Skeleton.lean` deduces theorem A from
`ImportedFactorCount` (§ 2, 4), `SpectralUpper`, `CrudeUpper` (lemmas 3.1, 3.2), `SpectralTail` (§ 5) and
the six cases of § 7 and § 8. The results of the previous article (local estimate, second moment, number of regular
graphs, main theorem) are theorems of 55 and 59 and are not hypotheses.
-/

namespace LargeDegrees

open Finset BoundedDegree Spectral
open scoped Classical

noncomputable section

/-! ## § 3: bounds on every host -/

/-- Lemma 3.1: an upper bound from the spectral gap. -/
def SpectralUpper : Prop :=
  ∀ (N s d : ℕ) (r : ℝ), 0 < N → ∀ H ∈ regs N s, 0 ≤ r → r ≤ (s : ℝ) / 2 → SpecBound H r → 1 ≤ d → d < s → Even (N * d) →
    40 ≤ kap s d r →
      (Zf H d : ℝ) / Bf N s d ≤ 3 * Real.sqrt (kap s d r * N) * Real.exp ((N : ℝ) * r / s + 4 * N / kap s d r)

/-- Lemma 3.2: the crude bound. -/
def CrudeUpper : Prop :=
  ∀ (N s d : ℕ), ∀ H ∈ regs N s, s ≤ N - 1 → 1 ≤ d → d < s → Even (N * d) → (Zf H d : ℝ) / Bf N s d ≤ (N : ℝ) ^ N

/-! ## § 5: random hosts -/

/-- Lemma 5.1, at the threshold `√N log N`. -/
def SpectralTail : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : ℕ, s ≤ N - 1 → Even (N * s) →
    (((regs N s).filter fun H => ¬ SpecBound H (specT N)).card : ℝ)
      ≤ Real.exp (-((N : ℝ) * Real.log N ^ 2 / 8)) * (regs N s).card

/-! ## The form in which the hosts are used (proved from the above in `Skeleton.lean`) -/

/-- A statement about the hosts of degree `s` and the factors of degree `d`, with `d, s - d ≥ N/ω`. -/
def HostRange (P : (N s d : ℕ) → (η : ℝ) → Prop) : Prop :=
  ∀ ω : ℕ → ℝ, SlowFunction ω → ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ,
    s ≤ N - 1 → Even (N * s) → Even (N * d) → (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d → P N s d (ε / ω N)

/-- Lemma 5.3(5): `X(·, d)` is close to `1` in `L¹`. -/
def HostMean : Prop :=
  HostRange fun N s d η => (regs N s).Nonempty ∧ avg (regs N s) (fun H => |(Zf H d : ℝ) / Bf N s d - 1|) ≤ η

/-- Lemma 5.4: `E_P log X ≤ η (1 + KL(P ‖ μ_s))`. Here `P` is the law of `π x`, `x` uniform in `U`. -/
def HostEntropy : Prop :=
  HostRange fun N s d η => ∀ (Ω : Type) [DecidableEq Ω] (U : Finset Ω) (π : Ω → SimpleGraph (Fin N)), U.Nonempty →
    (∀ x ∈ U, π x ∈ regs N s) → (∀ x ∈ U, 0 < Zf (π x) d) →
      avg U (fun x => Real.log ((Zf (π x) d : ℝ) / Bf N s d))
        ≤ η * (1 + kl U π (fun _ => ((regs N s : Finset (SimpleGraph (Fin N))).card : ℝ)⁻¹))

/-- § 8, "few small colours": hosts which are almost complete, all of them. -/
def DenseHostEstimate : Prop :=
  HostRange fun N s d η => ∀ H ∈ regs N s, ((N - 1 - s : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
    |(Zf H d : ℝ) / Bf N s d - 1| ≤ η

/-! ## § 7 and § 8: the cases -/

variable {r : ℕ}

/-- Case (a) with at least three degrees larger than `Δ`. -/
def CA (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop := CondA N Δ ω d ∧ 3 ≤ (univ.filter fun i => Δ < d i).card

/-- Condition (b) with the bound written as in the article. -/
def CondB0 (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop :=
  (large N ω d).card ≤ 2 ∧ ((∑ i ∈ inter N Δ ω d, d i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) / 2

lemma condB_iff {N Δ : ℕ} {ω : ℕ → ℝ} {d : Fin r → ℕ} : CondB N Δ ω d ↔ CondB0 N Δ ω d :=
  and_congr_right' ⟨fun h => by linarith, fun h => by linarith⟩

/-- Case (b) with at least one intermediate degree. -/
def CB (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop := CondB0 N Δ ω d ∧ (inter N Δ ω d).Nonempty

/-- `s'`: the total degree of the colours which are not large. -/
def rest (N : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : ℕ := N - 1 - ∑ i ∈ large N ω d, d i

/-- One or two large colours, few other colours. -/
def CFew (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop :=
  CB N Δ ω d ∧ (large N ω d).Nonempty ∧ (rest N ω d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)

/-- One or two large colours, many other colours. -/
def CMany (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop :=
  CB N Δ ω d ∧ (large N ω d).Nonempty ∧ (N : ℝ) ^ ((1 : ℝ) / 10) < rest N ω d

/-- No large colour. -/
def CNone (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop := CB N Δ ω d ∧ large N ω d = ∅

/-- § 7, lower bound (removal chain). -/
def LowerA : Prop := HostMean → LowerOn fun N Δ ω _ d => CA N Δ ω d
/-- § 7, upper bound (chain rule). -/
def UpperA : Prop := HostEntropy → (LowerOn fun N Δ ω _ d => CA N Δ ω d) → UpperOn fun N Δ ω _ d => CA N Δ ω d
/-- § 8.2. -/
def FewB : Prop := DenseHostEstimate → AsympOn fun N Δ ω _ d => CFew N Δ ω d
/-- § 8.3, lower bound. -/
def LowerB : Prop := HostMean → LowerOn fun N Δ ω _ d => CMany N Δ ω d
/-- § 8.3, upper bound. -/
def UpperB : Prop := HostEntropy → (LowerOn fun N Δ ω _ d => CMany N Δ ω d) → UpperOn fun N Δ ω _ d => CMany N Δ ω d
/-- § 8.4. -/
def NoneB : Prop := AsympOn fun N Δ ω _ d => CNone N Δ ω d

end

end LargeDegrees
