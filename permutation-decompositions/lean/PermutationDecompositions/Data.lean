module

public import PermutationDecompositions.Statement

@[expose] public section

/-! Coordinate moves and the two unnormalized energy bounds. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V A ι : Type}

/-- An indexing of the neighbours by permutations, with their moved coordinates. -/
structure Moves (G : SimpleGraph V) (A ι : Type) where
  step : A → Equiv.Perm V
  coord : V → ι → ℕ
  supp : A → Finset ι
  separate : Function.Injective coord
  changes : ∀ t x i, coord (step t x) i ≠ coord x i ↔ i ∈ supp t
  moves : ∀ t, (supp t).Nonempty
  commute : ∀ t u, Disjoint (supp t) (supp u) → Commute (step t) (step u)
  adjacent : ∀ t x, G.Adj x (step t x)
  all : ∀ x y, G.Adj x y → ∃ t, step t x = y
  distinct : ∀ x, Function.Injective (fun t => step t x)

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V}

/-- One fixed support rules out few choices of another axis. -/
def Moves.Room (M : Moves G A ι) (b : ℕ) : Prop :=
  ∀ t, 2 * b * (univ.filter fun u => ¬ Disjoint (M.supp t) (M.supp u)).card ≤ Fintype.card A

/-- Some coordinate has low incidence among moves internal to any nonempty range. -/
def Moves.Thin (M : Moves G A ι) (H : ℝ) : Prop :=
  ∀ X : Finset ι, X.Nonempty → ∃ i ∈ X,
    ((univ.filter fun t => i ∈ M.supp t ∧ M.supp t ⊆ X).card : ℝ) ≤ H

def TwoSides (G : SimpleGraph V) : Prop :=
  ∃ I : Finset V, ∀ x y, G.Adj x y → (x ∈ I ↔ y ∉ I)

/-- Either both copies of all vertices or two parts interchanged along edges. -/
structure Sides (G : SimpleGraph V) (I J : Finset V) : Prop where
  shape : (I = univ ∧ J = univ) ∨ (J = Iᶜ ∧ ∀ x y, G.Adj x y → (x ∈ I ↔ y ∈ J))
  inhabited : I.Nonempty
  equal : I.card = J.card

/-- Edge sum over both orientations. -/
def edges (G : SimpleGraph V) (F : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then F x y else 0

def energy (G : SimpleGraph V) (σ : ℝ) (f : V → ℝ) : ℝ :=
  edges G (fun x y => (f x - σ * f y)^2)

/-- The ordinary and signless estimates before normalization. -/
structure Control (G : SimpleGraph V) (L : ℝ) : Prop where
  pos : 0 ≤ L
  ordinary : ∀ f : V → ℝ, ∃ m : ℝ, ∑ x, (f x - m)^2 ≤ L * energy G 1 f
  signless : ¬ TwoSides G → ∀ f : V → ℝ, ∑ x, f x ^ 2 ≤ L * energy G (-1) f

end

end PermutationDecompositions
