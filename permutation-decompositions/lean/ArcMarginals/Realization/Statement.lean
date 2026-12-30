module

public import Mathlib

@[expose] public section

/-!
# The realization theorem: definitions and statements

A doubly stochastic matrix `W` on a finite type `V` is *admissible at rank `n`* if it satisfies (H1) to (H5).
The theorem produces, for large `n`, a probability law on the Hamiltonian circuits of the support of `W` with exact
arc marginals. Operator norms and spectral gaps are written as inequalities between finite sums.
-/

set_option linter.unusedSectionVars false

namespace Realization

open Finset Filter Topology

/-! ## Block gap and local norm (generic rectangular matrices) -/

section Block

variable {α β : Type} [Fintype α] [Fintype β]

/-- `1 - σ₂ ≥ c` for the block `I × J` of `W`, as a Poincaré inequality of the bipartite graph. -/
def HasBlockGap (W : α → β → ℝ) (I : Finset α) (J : Finset β) (c : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), ∃ m : ℝ,
    c * (∑ x ∈ I, (f x - m) ^ 2 + ∑ y ∈ J, (g y - m) ^ 2) ≤ ∑ x ∈ I, ∑ y ∈ J, W x y * (f x - g y) ^ 2

/-- `‖W_{S,T}‖_{2→2} ≤ b` (for `b ≥ 0`), as a bound on the bilinear form, without square roots. -/
def LocalNormLE (W : α → β → ℝ) (S : Finset α) (T : Finset β) (b : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ),
    (∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y) ^ 2 ≤ b ^ 2 * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2

end Block

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Admissible matrices -/

/-- Nonnegative entries, row and column sums equal to one. -/
structure Bistochastic (W : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ W x y
  row : ∀ x, ∑ y, W x y = 1
  col : ∀ y, ∑ x, W x y = 1

/-- The class `V_i`. -/
def classOf {r : ℕ} (cls : V → ZMod r) (i : ZMod r) : Finset V := univ.filter fun x => cls x = i

/-- `W` is admissible at rank `n` for the parameters `a, B, D, nn`, with `r` cyclic classes given by `cls`. -/
structure Admissible (a B D : ℝ) (nn : ℕ → ℕ) (n : ℕ) (W : V → V → ℝ) (r : ℕ) (cls : V → ZMod r) : Prop where
  /-- (H1) -/
  bisto : Bistochastic W
  diag : ∀ x, W x x = 0
  size : Real.log (Fintype.card V) ≤ (n : ℝ) ^ D
  /-- (H2) -/
  r_pos : 1 ≤ r
  r_le : (r : ℝ) ≤ (n : ℝ) ^ D
  card_eq : ∀ i j : ZMod r, (classOf cls i).card = (classOf cls j).card
  step : ∀ x y, W x y ≠ 0 → cls y = cls x + 1
  /-- (H3) -/
  gap : ∀ i : ZMod r, HasBlockGap W (classOf cls i) (classOf cls (i + 1)) ((n : ℝ) ^ (-B))
  /-- (H4) -/
  floor : ∀ x y, W x y ≠ 0 → (n : ℝ) ^ (-D) ≤ W x y
  /-- (H5) -/
  localNorm : ∀ C : ℕ, nn C ≤ n → ∀ S T : Finset V,
    (S.card : ℝ) ≤ (n : ℝ) ^ C → (T.card : ℝ) ≤ (n : ℝ) ^ C → LocalNormLE W S T ((n : ℝ) ^ (-a))

/-! ## Circuits and finite laws -/

/-- A permutation with a single orbit: an oriented Hamiltonian circuit of `V`. -/
def IsCircuit (σ : Equiv.Perm V) : Prop := ∀ x y, σ.SameCycle x y

/-- Every arc `x → σ x` is in the support of `W`. -/
def OnSupport (W : V → V → ℝ) (σ : Equiv.Perm V) : Prop := ∀ x, W x (σ x) ≠ 0

/-- A probability law on the Hamiltonian circuits of the support of `W`. -/
structure CircuitLaw (W : V → V → ℝ) (ν : Equiv.Perm V → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ ν σ
  sum_one : ∑ σ, ν σ = 1
  supp : ∀ σ, ν σ ≠ 0 → IsCircuit σ ∧ OnSupport W σ

open Classical in
/-- Probability of an event under a law given by its masses. -/
noncomputable def prob {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω, if E ω then ν ω else 0

/-- `ν(x → y ∈ H)`. -/
noncomputable def marg (ν : Equiv.Perm V → ℝ) (x y : V) : ℝ := prob ν fun σ => σ x = y

/-- Entropy of a law. -/
noncomputable def entropy (ν : Equiv.Perm V → ℝ) : ℝ := ∑ σ, Real.negMulLog (ν σ)

/-- `-∑ W log W`. -/
noncomputable def matEntropy (W : V → V → ℝ) : ℝ := ∑ x, ∑ y, Real.negMulLog (W x y)

/-- `w(H) = ∏_{e ∈ H} W_e`. -/
noncomputable def weight (W : V → V → ℝ) (σ : Equiv.Perm V) : ℝ := ∏ x, W x (σ x)

/-- `E_{H_i}(f,g) ≤ C₀ E_{W_i}(f,g)` for all `i, f, g`. -/
def Thin {r : ℕ} (cls : V → ZMod r) (W : V → V → ℝ) (C₀ : ℝ) (σ : Equiv.Perm V) : Prop :=
  ∀ (i : ZMod r) (f g : V → ℝ),
    ∑ x ∈ classOf cls i, (f x - g (σ x)) ^ 2 ≤ C₀ * ∑ x ∈ classOf cls i, ∑ y, W x y * (f x - g y) ^ 2

/-! ## The statements -/

/-- Conclusion of the realization theorem for one matrix. -/
structure RealizationLaw {r : ℕ} (D C₀ εn : ℝ) (n : ℕ) (W : V → V → ℝ) (cls : V → ZMod r)
    (ν : Equiv.Perm V → ℝ) : Prop where
  law : CircuitLaw W ν
  /-- (M) -/
  marginal : ∀ x y, marg ν x y = W x y
  /-- (Ent) -/
  ent : matEntropy W - Fintype.card V - εn * Fintype.card V ≤ entropy ν
  /-- (Th) -/
  thin : ∀ σ, ν σ ≠ 0 → Thin cls W C₀ σ
  /-- (P2) -/
  pairs : ∀ x y x' y', (x, y) ≠ (x', y') →
    prob ν (fun σ => σ x = y ∧ σ x' = y') ≤ (n : ℝ) ^ D * W x y * W x' y'

/-- Conclusion of the approximate realization theorem for one matrix. -/
structure ApproxLaw {r : ℕ} (C₀ εn : ℝ) (W : V → V → ℝ) (cls : V → ZMod r) (π : Equiv.Perm V → ℝ) : Prop where
  law : CircuitLaw W π
  thin : ∀ σ, π σ ≠ 0 → Thin cls W C₀ σ
  marginal : ∀ x y, |marg π x y - W x y| ≤ εn * W x y
  density : ∀ σ, π σ ≤ Real.exp (Fintype.card V + εn * Fintype.card V) * weight W σ

/-- `C₀` depends on `a, B, D` only; the threshold and `ε_n` also depend on `nn`. -/
def RealizationTheorem : Prop :=
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₀ : ℝ, ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (r : ℕ) (cls : V → ZMod r),
      Admissible a B D nn n W r cls → ∃ ν, RealizationLaw D C₀ (ε n) n W cls ν

/-- Minimal version: a law on Hamiltonian circuits with exact marginals. -/
def MarginalsTheorem : Prop :=
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (r : ℕ) (cls : V → ZMod r),
      Admissible a B D nn n W r cls → ∃ ν, CircuitLaw W ν ∧ ∀ x y, marg ν x y = W x y

def ApproximateTheorem : Prop :=
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₀ : ℝ, ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (r : ℕ) (cls : V → ZMod r),
      Admissible a B D nn n W r cls → ∃ π, ApproxLaw C₀ (ε n) W cls π

/-- The approximate theorem for a single class (`r = 1`). -/
def ApproximateOneClass : Prop :=
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₀ : ℝ, ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (cls : V → ZMod 1),
      Admissible a B D nn n W 1 cls → ∃ π, ApproxLaw C₀ (ε n) W cls π

/-! ## Simple consequences -/

theorem marginals_of_realization (h : RealizationTheorem) : MarginalsTheorem := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨C₀, h⟩ := h a B D ha ha1 hB hD
  obtain ⟨n₀, ε, -, h⟩ := h nn
  refine ⟨n₀, fun n hn V _ _ W r cls hW => ?_⟩
  obtain ⟨ν, hν⟩ := h n hn V W r cls hW
  exact ⟨ν, hν.law, hν.marginal⟩

/-- A circuit law has a circuit in its support. -/
theorem CircuitLaw.exists_circuit {W : V → V → ℝ} {ν : Equiv.Perm V → ℝ} (h : CircuitLaw W ν) :
    ∃ σ : Equiv.Perm V, IsCircuit σ ∧ OnSupport W σ := by
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero (h.sum_one.trans_ne one_ne_zero)
  exact ⟨σ, h.supp σ hσ⟩

theorem exists_circuit_of_marginals (h : MarginalsTheorem) :
    ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (r : ℕ) (cls : V → ZMod r),
      Admissible a B D nn n W r cls → ∃ σ : Equiv.Perm V, IsCircuit σ ∧ OnSupport W σ := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨n₀, h⟩ := h a B D ha ha1 hB hD nn
  refine ⟨n₀, fun n hn V _ _ W r cls hW => ?_⟩
  obtain ⟨ν, hν, -⟩ := h n hn V W r cls hW
  exact hν.exists_circuit

end Realization
