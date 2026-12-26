module

public import Superposition.Basic

/-!
# The steps of the proof: mean and variance

Each step is a named proposition; `MainVar.lean` deduces the variance.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The number of points where two permutations agree. -/
def co (P Q : Perm (Fin n)) : ℕ := (univ.filter fun y => P y = Q y).card

/-- The probability that a uniform permutation agrees nowhere with `P` and nowhere with `Q`. -/
noncomputable def avoid2 (P Q : Perm (Fin n)) : ℝ :=
  av fun V => if (∀ y, V y ≠ P y) ∧ ∀ y, V y ≠ Q y then (1 : ℝ) else 0

/-- The probability of avoiding two permutations, to the second order. -/
def PairFormula : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P Q : Perm (Fin n),
    |avoid2 P Q - Real.exp (-2) * (1 + ((co P Q : ℝ) - 1) / n + ((co P Q : ℝ) * (co P Q - 1) - 1) / (2 * n ^ 2))| ≤
      C * (1 + (co P Q : ℝ)) ^ 3 / (n : ℝ) ^ 3

/-- The number of coincidences `U (g x) = f (U x)`. -/
def tie (g f U : Perm (Fin n)) : ℕ := (univ.filter fun x => U (g x) = f (U x)).card

/-- Bounded moments of the number of coincidences between two targets. -/
def TieMoment : Prop :=
  ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g f : Perm (Fin n), (∀ x, g x ≠ x) → (∀ x, f x ≠ x) →
    av (fun U => (tie g f U : ℝ) ^ l) ≤ C

/-- `∑_{p ≠ q} w (w - 1)`, where `w` is the number of points where the targets of `p` and `q` agree. -/
noncomputable def pairsH (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ℝ :=
  ∑ p, ∑ q, if p = q then 0 else (co (tg a b U p) (tg a b U q) : ℝ) * (co (tg a b U p) (tg a b U q) - 1)

/-- The ordered intercalates of a family of permutations: two rows `x ≠ x'` and two symbols `c ≠ d`, whose two columns are
the same in both rows. -/
def quad (a : Fin n → Perm (Fin n)) : ℕ :=
  (univ.filter fun t : (Fin n × Fin n) × (Fin n × Fin n) =>
    t.1.1 ≠ t.1.2 ∧ t.2.1 ≠ t.2.2 ∧ a t.2.1 t.1.1 = a t.2.2 t.1.2 ∧ a t.2.2 t.1.1 = a t.2.1 t.1.2).card

/-- Each intercalate is counted four times. -/
def QuadLink : Prop :=
  ∀ (n : ℕ) (J : Fin n → Perm (Fin n)), LatinSeq.IsLatinSquare J → quad (par J) = 4 * Intercalates.numIntercalates J

/-- The mean of `pairsH`, where the intercalates enter. -/
def MeanH : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b →
      |av (pairsH a b) - (n : ℝ) ^ 4 * (1 + (quad a : ℝ) / n ^ 3 * ((quad b : ℝ) / n ^ 3))| ≤ C * (n : ℝ) ^ 3

/-- **The variance, with its error term**: `Var R = n² σ² + O(n)`. It implies `TheoremVariance`. -/
def VarianceRate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J →
    LatinSeq.IsLatinSquare K → |varR J K - (n : ℝ) ^ 2 * sigma2 J K| ≤ C * n

end Superposition
