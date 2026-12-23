module

public import GrayCodes.ProductBound
public import GrayCodes.PermutationInjectivity

@[expose] public section

/-!
# Common definitions

The hypercube, allowed permutations, the number of cycles of a permutation, and the statements of the two classical permanent
bounds (Brégman, van der Waerden).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GrayCodes

open Equiv SimpleGraph

/-- The hypercube `Q_n`: two binary words are adjacent if they differ in exactly one bit. -/
def Q (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

instance (n : ℕ) : DecidableRel (Q n).Adj :=
  fun x y => inferInstanceAs (Decidable (hammingDist x y = 1))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The allowed permutations of `G`: every arc `v → π v` follows an edge. -/
def allowed (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Perm V) :=
  Finset.univ.filter fun π => ∀ v, G.Adj v (π v)

/-- Number of cycles of a permutation, fixed points included: the number of classes of the relation "lie on the same cycle". -/
noncomputable def numCycles (π : Perm V) : ℕ := by
  classical
  exact (Finset.univ.image fun v => Finset.univ.filter fun w => π.SameCycle v w).card

/-- Allowed permutations with at most `t` cycles. -/
noncomputable def allowedLe (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    Finset (Perm V) := by
  classical
  exact (allowed G).filter fun π => numCycles π ≤ t

/-- The arcs (ordered pairs of adjacent vertices). -/
def arcs (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p => G.Adj p.1 p.2

/-- **Brégman bound** (formerly the Minc conjecture), in the form "row sums at most `d`". It follows from Brégman's theorem
`per A ≤ ∏ (rᵢ!)^(1/rᵢ)`, since `r ↦ (r!)^(1/r)` is increasing. Proved in `GrayCodes/Bregman.lean`. -/
def BregmanBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (d : ℕ),
    0 < d → (∀ a, (Finset.univ.filter (R a)).card ≤ d) →
      ((Finset.univ.filter fun σ : Perm α => ∀ a, R a (σ a)).card : ℝ) ≤
        ((d.factorial : ℕ) : ℝ) ^ ((Fintype.card α : ℝ) / d)

/-- **Van der Waerden bound** (theorem of Egorychev and Falikman), in the weak form `per A ≥ (d/e)^n` for a `d`-regular 0-1
matrix. Proved in `GrayCodes/VanDerWaerden.lean`. -/
def VdWBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (d : ℕ),
    (∀ a, (Finset.univ.filter (R a)).card = d) →
    (∀ b, (Finset.univ.filter fun a => R a b).card = d) →
      ((d : ℝ) / Real.exp 1) ^ (Fintype.card α) ≤
        ((Finset.univ.filter fun σ : Perm α => ∀ a, R a (σ a)).card : ℝ)

end GrayCodes
