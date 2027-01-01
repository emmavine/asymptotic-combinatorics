module

/- Adapted from ProperPlex/Classes/Decomposition.lean of the library ProperPlex. -/

public import Splitting.Port.Classes.Action
public import ProperPlex.Phases.Main

/-! # The classes on a low-action sublevel of the Fourier grid -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {m : ℕ} {A : E → Finset V} {ok : ℕ → Prop}

/-- The distinct gauges on the finite grid, counted modulo one. -/
def gaugeSet (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M] : Finset (Domain b V M) := by
  classical
  exact univ.filter (GridGauge Γ)

@[simp] theorem mem_gaugeSet {Γ : Gauges A ok} {b : Fin m} {M : ℕ} [NeZero M]
    {a : Domain b V M} : a ∈ gaugeSet Γ b M ↔ GridGauge Γ a := by
  classical
  simp [gaugeSet]

/-- Approximation and size estimates, kept separate from the packing argument. -/
structure GridGauges (Γ : Gauges A ok) (b : Fin m) (M : ℕ) [NeZero M] : Prop where
  approx : ∀ γ : Angles b V, (∀ i, Γ.mem (γ i)) → ∃ a : Domain b V M,
    GridGauge Γ a ∧ ∀ i v, turnDist (γ i v - angles a i v) ≤ 1 / (M : ℝ)
  card : (gaugeSet Γ b M).card ≤ M ^ (3 * m)

/-- The cutoff is imposed on the whole vector of free angles. -/
def level (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (n r : ℕ) (b : Fin m) (M : ℕ) [NeZero M] (K : ℝ) : Finset (Domain b V M) :=
  univ.filter fun a => action A D p (angles a) ≤ K * n * r

@[simp] theorem mem_level {D : Finset E} {p : E → Fin m → ℝ} {n r : ℕ}
    {b : Fin m} {M : ℕ} [NeZero M] {K : ℝ} {a : Domain b V M} :
    a ∈ level A D p n r b M K ↔ action A D p (angles a) ≤ K * n * r := by
  simp [level]

/-- A decomposition indexed by its chosen minimizing grid points. -/
structure Classes (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (Γ : Gauges A ok) (n r : ℕ) (b : Fin m) (M : ℕ) [NeZero M] (K C : ℝ) where
  centers : Finset (Domain b V M)
  members : Domain b V M → Finset (Domain b V M)
  zero : 0 ∈ centers
  own : ∀ u ∈ centers, u ∈ members u
  cover : centers.biUnion members = level A D p n r b M K
  disjoint : (centers : Set (Domain b V M)).PairwiseDisjoint members
  low : ∀ u ∈ centers, ∀ a ∈ members u, action A D p (angles a) ≤ K * n * r
  least : ∀ u ∈ centers, ∀ a ∈ members u, action A D p (angles u) ≤ action A D p (angles a)
  near : ∀ u ∈ centers, ∀ a ∈ members u, ∃ g : Domain b V M, GridGauge Γ g ∧
    distSq (angles (a - u - g)) ≤ C * r
  count : (centers.card : ℝ) ≤ Real.exp (C * (r : ℝ) ^ 2)
  perturb : ∀ u ∈ centers, ∀ z g : Domain b V M, GridGauge Γ g →
    distSq (angles (z - g)) ≤ (r : ℝ) ^ 10 →
      action A D p (angles u) ≤ action A D p (angles (u + z)) ∧
        (action A D p (angles (u + z)) ≤ K * n * r → u + z ∈ members u)

end ProperPlex.Fourier

end
