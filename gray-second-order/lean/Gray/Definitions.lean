module

public import Gray.ProductBound
public import Gray.PermutationInjectivity

/-!
# The hypercube, allowed permutations and their cycles
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gray3

open Equiv SimpleGraph

def Q (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

instance (n : ℕ) : DecidableRel (Q n).Adj :=
  fun x y => inferInstanceAs (Decidable (hammingDist x y = 1))

variable {V : Type*} [Fintype V] [DecidableEq V]

def allowed (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Perm V) :=
  Finset.univ.filter fun π => ∀ v, G.Adj v (π v)

noncomputable def numCycles (π : Perm V) : ℕ := by
  classical
  exact (Finset.univ.image fun v => Finset.univ.filter fun w => π.SameCycle v w).card

noncomputable def allowedLe (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    Finset (Perm V) := by
  classical
  exact (allowed G).filter fun π => numCycles π ≤ t

def arcs (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p => G.Adj p.1 p.2

def BregmanBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (d : ℕ),
    0 < d → (∀ a, (Finset.univ.filter (R a)).card ≤ d) →
      ((Finset.univ.filter fun σ : Perm α => ∀ a, R a (σ a)).card : ℝ) ≤
        ((d.factorial : ℕ) : ℝ) ^ ((Fintype.card α : ℝ) / d)

def VdWBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R] (d : ℕ),
    (∀ a, (Finset.univ.filter (R a)).card = d) →
    (∀ b, (Finset.univ.filter fun a => R a b).card = d) →
      ((d : ℝ) / Real.exp 1) ^ (Fintype.card α) ≤
        ((Finset.univ.filter fun σ : Perm α => ∀ a, R a (σ a)).card : ℝ)

end Gray3
