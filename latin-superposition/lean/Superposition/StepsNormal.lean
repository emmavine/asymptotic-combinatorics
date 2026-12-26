module

public import Superposition.TheoremVariance
public import Schedules.Martingale

/-!
# The steps of the proof: the normal law

`U`, `σ`, `τ` are independent uniform permutations and `V = τ σ⁻¹`: the edges
`(σ 0, τ 0), (σ 1, τ 1), …` of `V` are revealed one after the other. Everything is an explicit function of
`(U, σ, τ)` and of the time `t`; there is no conditional expectation in the statements.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The columns (or the values) which are not used at the time `t`. -/
def unused (σ : Perm (Fin n)) (t : ℕ) : Finset (Fin n) := univ.filter fun y => t ≤ (σ.symm y).val

/-- `gg N w`: the probability that a uniform permutation of `N` points avoids `w` cells without common line. It is
extended to all `w` by the recursion. -/
noncomputable def gg : ℕ → ℕ → ℝ
  | _, 0 => 1
  | N, w + 1 => gg N w - gg (N - 1) w / N

/-- The pair `p` has not been met by the first `t` edges. -/
def Alive (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (p : Fin n × Fin n) : Prop :=
  ∀ j : Fin n, j.val < t → tg a b U p (σ j) ≠ τ j

instance (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) : DecidablePred (Alive a b U σ τ t) :=
  fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- The number of cells of the target of `p` which are still free. -/
def cells (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (p : Fin n × Fin n) : ℕ :=
  ((unused σ t).filter fun y => tg a b U p y ∈ unused τ t).card

/-- The martingale: the conditional mean of the number of missing pairs after `t` edges. -/
noncomputable def mart (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) : ℝ :=
  ∑ p, if Alive a b U σ τ t p then gg (n - t) (cells a b U σ τ t p) else 0

/-- Its value after the next edge `(y, v)`. -/
noncomputable def martNext (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (y v : Fin n) : ℝ :=
  ∑ p, if Alive a b U σ τ t p ∧ tg a b U p y ≠ v then
    gg (n - t - 1) (((unused σ t).erase y).filter fun z => tg a b U p z ∈ (unused τ t).erase v).card else 0

/-- The increment. -/
noncomputable def incr (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (y v : Fin n) : ℝ :=
  martNext a b U σ τ t y v - mart a b U σ τ t

/-- Mean over the free edges. -/
noncomputable def freeMean (σ τ : Perm (Fin n)) (t : ℕ) (f : Fin n → Fin n → ℝ) : ℝ :=
  (∑ y ∈ unused σ t, ∑ v ∈ unused τ t, f y v) / ((n - t : ℕ) : ℝ) ^ 2

/-- The conditional variance of the increment. -/
noncomputable def condVar (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) : ℝ :=
  freeMean σ τ t fun y v => incr a b U σ τ t y v ^ 2

/-- Mean over `(σ, τ)`. -/
noncomputable def av2 (f : Perm (Fin n) → Perm (Fin n) → ℝ) : ℝ := av fun σ => av fun τ => f σ τ

/-- The increments are centred in each free line and each free column. -/
def Centred : Prop :=
  ∀ (n : ℕ) (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ), t < n →
    (∀ v ∈ unused τ t, ∑ y ∈ unused σ t, incr a b U σ τ t y v = 0) ∧
      ∀ y ∈ unused σ t, ∑ v ∈ unused τ t, incr a b U σ τ t y v = 0

/-- The fourth moment of the increments, for all times. -/
def FourthMoment : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ t < n,
      av (fun U => av2 fun σ τ => freeMean σ τ t fun y v => incr a b U σ τ t y v ^ 4) ≤ C * (n : ℝ) ^ 2

/-- For most `U` the conditional variance is close to its mean over `(σ, τ)`. -/
def Concentration : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → ∀ t : ℕ, (t : ℝ) ≤ (1 - ε) * n →
      av (fun U => av2 fun σ τ => |condVar a b U σ τ t - av2 fun σ' τ' => condVar a b U σ' τ' t|) ≤ δ * n

/-- The variance for a fixed `U` is close to its mean. -/
def VarConc : Prop :=
  ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a → LatinSeq.IsLatinSquare b →
    av (fun U => |varV a b U - av (varV a b)|) ≤ δ * (n : ℝ) ^ 2

end Superposition
