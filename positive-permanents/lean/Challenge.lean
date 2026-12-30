module

public import Mathlib

@[expose] public section

/-!
# Positive permanents of polystochastic arrays with diffuse mass

The sixteen statements below depend only on Mathlib and the definitions in this file.
Solution.lean imports their proofs. A full diagonal has size n. The normalization
makes the permanent of the uniform array equal to one for positive d and n.
-/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

abbrev Cell (d n : ℕ) := Fin d → Fin n
abbrev Weights (d n : ℕ) := Cell d n → ℝ

variable {d n : ℕ}

/-- Nonnegative entries and sum one on each axial line. -/
structure Polystochastic (w : Weights d n) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  line : ∀ (i : Fin d) (x : Cell d n), ∑ a, w (Function.update x i a) = 1

/-- Each part sees as many letters as there are cells. -/
def Diagonal (S : Finset (Cell d n)) : Prop :=
  ∀ i, (S.image fun x => x i).card = S.card

def diagonals (d n k : ℕ) : Finset (Finset (Cell d n)) :=
  (univ.powersetCard k).filter Diagonal

/-- Diagonals are unordered. A diagonal of weight zero contributes zero. -/
def permanent (w : Weights d n) (k : ℕ) : ℝ :=
  ∑ S ∈ diagonals d n k, ∏ x ∈ S, w x

def density (w : Weights d n) : ℝ :=
  (∑ x, w x ^ 2) / (n:ℝ)^(d-1)

def normalized (w : Weights d n) (k : ℕ) : ℝ :=
  permanent w k * (k.factorial : ℝ) * (n:ℝ)^k / (n.descFactorial k : ℝ)^d

def exceptional (d n : ℕ) : Prop := Odd d ∧ n % 4 = 2

def target (d n : ℕ) : ℝ :=
  if exceptional d n then
    if d = 3 then Real.exp (-(1:ℝ)/4) / 2 else 1/2
  else if d = 3 then Real.exp (-(1:ℝ)/2) else 1

abbrev Coord (d n : ℕ) := Fin d × Fin n
abbrev Point (d n : ℕ) := Coord d n → ℂ

/-- The probability of a cell. -/
def prob (w : Weights d n) (x : Cell d n) : ℝ := w x / (n:ℝ)^(d-1)

def eval (w : Weights d n) (u : Point d n) : ℂ :=
  ∑ x, (prob w x:ℂ) * ∏ i, u (i,x i)

def level (w : Weights d n) (u : Point d n) : ℝ := ‖eval w u‖

def multiplier (w : Weights d n) : ℝ :=
  if d = 3 then Real.exp (-density w/2) else 1

end

end ArrayPermanents

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

variable {d n : ℕ}

/-- Probability of the cells whose entries are at most C/n. -/
def lightMass (w : Weights d n) (C : ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => (n:ℝ)*w x ≤ C), prob w x

def Diffuse (d : ℕ) : Prop :=
  ∀ C α : ℝ, 0 < C → 0 < α → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → α ≤ lightMass w C →
        normalized w n ≤ C/α + ε ∧ ((Even d ∨ Odd n) → c ≤ normalized w n)

/-- An edge uses one vertex in every part. -/
def Codegree (E : Finset (Cell d n)) (r : ℕ) : Prop :=
  ∀ i : Fin d, ∀ x : Cell d n, (univ.filter fun t => Function.update x i t ∈ E).card = r

def perfectCount (E : Finset (Cell d n)) : ℕ :=
  ((diagonals d n n).filter fun S => S ⊆ E).card

def DenseCounting (d : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (Even d ∨ Odd n) →
      ∀ (r : ℕ) (E : Finset (Cell d n)), γ*n ≤ r → Codegree E r →
        let b := (n.factorial:ℝ)^(d-1) * ((r:ℝ)/n)^n
        c*b ≤ perfectCount E ∧ (perfectCount E:ℝ) ≤ C*b

/-- Uniform second moment of the density n*w. -/
def second (w : Weights d n) : ℝ := n * density w

def DyadicLower (d : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (∃ m : ℕ, Odd m ∧ n = 2^t*m) →
      ∀ w : Weights d n, Polystochastic w → second w ≤ (2:ℝ)^t - ε →
        c ≤ normalized w n

def DyadicExample (d : ℕ) : Prop :=
  ∀ t m : ℕ, 1 ≤ t → Odd m → ∀ n : ℕ, n = 2^t*m →
    ∃ E : Finset (Cell d n), Codegree E m ∧ perfectCount E = 0 ∧
      let w : Weights d n := fun x => if x ∈ E then 1/(m:ℝ) else 0
      Polystochastic w ∧ second w = (2:ℝ)^t ∧ permanent w n = 0

/-- Any upper bound for centered, mean-square-one test functions can be used. -/
def CenteredBound (w : Weights d n) (σ : ℝ) : Prop :=
  ∀ u : Point d n, (∀ i, ∑ t, u (i,t) = 0) →
    (∀ i, ∑ t, ‖u (i,t)‖^2 = (n:ℝ)) → level w u ≤ σ

def Spectral (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → ∀ σ : ℝ, CenteredBound w σ →
      |normalized w n - multiplier w| ≤ C * (1/(n:ℝ) + n*Real.exp (-(n:ℝ)*(1-σ)))

def BelowTwo (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → second w ≤ 2-ε →
      |normalized w n - 1| ≤ C/n

/-- A nonnegative subarray that carries fixed mass and has bounded relative energy. -/
def Witness (w : Weights d n) (α D : ℝ) : Prop :=
  ∃ v : Weights d n, (∀ x, 0 ≤ v x) ∧ v ≤ w ∧
    α ≤ ∑ x, prob v x ∧ second v ≤ D * (∑ x, prob v x)^2

def Safe (d n Q : ℕ) : Prop :=
  ∀ q m : ℕ, 0 < q → q ≤ Q → n = q*m → Even d ∨ Odd q ∨ Even m

def Window (w : Weights d n) (Q : ℕ) (c ε : ℝ) : Prop :=
  normalized w n ≤ Q+ε ∧ (Safe d n Q → c ≤ normalized w n)

def Bounded (d : ℕ) : Prop :=
  ∀ (α D : ℝ) (Q : ℕ), 0 < α → 0 < D → D < Q+1 → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
      Witness w α D → Window w Q c ε

namespace Applications

def DyadicCounting (d : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (∃ m : ℕ, Odd m ∧ n = 2^t*m) →
      ∀ (r : ℕ) (E : Finset (Cell d n)), (1/(2:ℝ)^t + η)*n ≤ r → Codegree E r →
        let b := (n.factorial:ℝ)^(d-1) * ((r:ℝ)/n)^n
        c*b ≤ perfectCount E ∧ (perfectCount E:ℝ) ≤ C*b

end Applications

namespace Below

def ZeroCondition (d : ℕ) : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → permanent w n = 0 →
      ∀ σ : ℝ, CenteredBound w σ → n*(1-σ) ≤ Real.log n + K

end Below

namespace Mixture

def mix (w : Weights d n) (ρ : ℝ) : Weights d n :=
  fun x => ρ * w x + (1-ρ)/n

def curve (w : Weights d n) (ρ : ℝ) : ℝ :=
  if d = 3 then Real.exp (-(density w * ρ^2)/2) else 1

/-- The coefficient of the contribution with exactly k retained cells. -/
def binomial (m : ℕ) (ρ : ℝ) (k : ℕ) : ℝ :=
  (m.choose k:ℝ) * ρ^k * (1-ρ)^(m-k)

/-- The polynomial identity has no positivity restrictions on the entries or the parameter. -/
def Exact (d : ℕ) : Prop :=
  ∀ (n : ℕ) (w : Weights d n) (ρ : ℝ),
    normalized (mix w ρ) n = ∑ k ∈ range (n+1), binomial n ρ k * normalized w k

def Profiles (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      let W := mix w ρ
      let R := C*(1-ρ^n)/Real.sqrt ((n:ℝ)^(d-2))
      |normalized W n - ρ^n*normalized w n - (1-ρ^n)*multiplier W| ≤ R ∧
      |normalized W n - ρ^n*normalized w n - curve w ρ + ρ^n*multiplier w| ≤ R

end Mixture

open Mixture Filter Real
open scoped Topology

namespace Noise

def Admissible (δ : ℝ) (W : Weights d n) : Prop :=
  Polystochastic W ∧ ∀ x, δ/n ≤ W x

def errors (d n : ℕ) (δ : ℝ) : Set ℝ :=
  {z | ∃ W : Weights d n, Admissible δ W ∧ z = |normalized W n - multiplier W|}

def deficits (d n : ℕ) (δ : ℝ) : Set ℝ :=
  {z | ∃ W : Weights d n, Admissible δ W ∧ z = max (multiplier W - normalized W n) 0}

def values (d n : ℕ) (δ : ℝ) : Set ℝ :=
  {z | ∃ W : Weights d n, Admissible δ W ∧ z = normalized W n}

def worst (d n : ℕ) (δ : ℝ) : ℝ := sSup (errors d n δ)

def shortfall (d n : ℕ) (δ : ℝ) : ℝ := sSup (deficits d n δ)

def minimumValue (d n : ℕ) (δ : ℝ) : ℝ := sInf (values d n δ)

def base (d : ℕ) : ℝ := if d = 3 then exp (-1/2) else 1

def Threshold (d : ℕ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) →
    (Tendsto (fun n => worst d n (δ n)) atTop (𝓝 0) ↔
      Tendsto (fun n => n * δ n - log n) atTop atTop) ∧
    (Tendsto (fun n => shortfall d n (δ n)) atTop (𝓝 0) ↔
      Tendsto (fun n => n * δ n) atTop atTop)

def Critical (d : ℕ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) →
    ∀ t : ℝ, Tendsto (fun n => n * δ n - log n) atTop (𝓝 t) →
      Tendsto (fun n => worst d n (δ n) - target d n * exp (-t)) atTop (𝓝 0)

def MinimumLimit (d : ℕ) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) →
    ∀ c : ℝ, Tendsto (fun n => n * δ n) atTop (𝓝 c) →
      Tendsto (fun n => minimumValue d n (δ n)) atTop (𝓝 (base d * (1-exp (-c))))

end Noise

open Noise

namespace Effect

def benchmark (d n : ℕ) (ρ : ℝ) : ℝ :=
  if d = 3 then exp (-(ρ^2 + (1-ρ^2)/n)/2) else 1

def FineMinimum (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Even n →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      |minimumValue d n δ - (1-(1-δ)^n)*benchmark d n (1-δ)| ≤
        C*(1-(1-δ)^n)/√((n:ℝ)^(d-2))

end Effect

/-! ## Statements -/

theorem diffuse (hd : 3 ≤ d) : Diffuse d := by
  sorry

theorem bounded (hd : 3 ≤ d) : Bounded d := by
  sorry

theorem dense_counting (hd : 3 ≤ d) : DenseCounting d := by
  sorry

theorem dyadic_counting (hd : 3 ≤ d) : Applications.DyadicCounting d := by
  sorry

theorem dyadic_lower (hd : 3 ≤ d) : DyadicLower d := by
  sorry

theorem dyadic_example (_hd : 3 ≤ d) (ho : Odd d) : DyadicExample d := by
  sorry

theorem spectral (hd : 3 ≤ d) : Spectral d := by
  sorry

theorem centered_bound (hd : 3 ≤ d) (hn : 0 < n) (w : Weights d n) (hw : Polystochastic w) :
    CenteredBound w (Real.sqrt (second w - 1)) := by
  sorry

theorem below_two (hd : 3 ≤ d) : BelowTwo d := by
  sorry

theorem zero_condition (hd : 3 ≤ d) : Below.ZeroCondition d := by
  sorry

theorem mixture_identity (hd : 3 ≤ d) : Mixture.Exact d := by
  sorry

theorem mixture_profiles (hd : 3 ≤ d) : Mixture.Profiles d := by
  sorry

theorem noise_thresholds (hd : 3 ≤ d) : Noise.Threshold d := by
  sorry

theorem noise_window (hd : 3 ≤ d) : Noise.Critical d := by
  sorry

theorem minimum_limit (hd : 3 ≤ d) : Noise.MinimumLimit d := by
  sorry

theorem minimum_error (hd : 3 ≤ d) (ho : Odd d) : Effect.FineMinimum d := by
  sorry

end

end PositivePermanents
