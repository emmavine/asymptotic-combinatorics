module

public import ArcMarginals.Toolbox.Defs.Landmarks

@[expose] public section

/-!
# Definitions: circuits of a matching
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Toolbox

open Finset SimpleGraph ArcMarginals Filter Topology

variable {n : ℕ}

/-! ## Matrix powers -/

/-- Entry `(x, y)` of the power `P^j`. -/
def powM {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ι → ℝ) (j : ℕ) (x y : ι) : ℝ :=
  iterP P j (indS {y}) x

/-! ## Local actions -/

/-- An action: index, support, local states before and after (read on the support), number `p`. -/
structure LocalAction (Vs : Type) (St : Vs → Type) where
  idx : Vs
  supp : Finset Vs
  pre : ∀ v, St v
  post : ∀ v, St v
  p : ℝ

open Classical in
/-- Result of the action `a` at `ω`. -/
noncomputable def LocalAction.app {Vs : Type} {St : Vs → Type} (a : LocalAction Vs St)
    (ω : ∀ v, St v) : ∀ v, St v := fun v => if v ∈ a.supp then a.post v else ω v

open Classical in
/-- Preimage of `y` under the action `a`. -/
noncomputable def LocalAction.back {Vs : Type} {St : Vs → Type} (a : LocalAction Vs St)
    (y : ∀ v, St v) : ∀ v, St v := fun v => if v ∈ a.supp then a.pre v else y v

/-! ## Reversible circuits -/

/-- A circuit on the rows `ρ`: a cyclic permutation with its support, or a loop at one row. `σ u` is the row that
follows `u`. -/
structure Circuit (ρ : Type) [DecidableEq ρ] [Fintype ρ] where
  σ : Equiv.Perm ρ
  rows : Finset ρ
  valid : (σ.IsCycle ∧ rows = σ.support) ∨ (σ = 1 ∧ ∃ u, rows = {u})

/-- Reversed circuit. -/
def Circuit.rev {ρ : Type} [DecidableEq ρ] [Fintype ρ] (c : Circuit ρ) : Circuit ρ where
  σ := c.σ⁻¹
  rows := c.rows
  valid := by
    rcases c.valid with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.inv, by rw [h2, Equiv.Perm.support_inv]⟩
    · exact Or.inr ⟨by rw [h1, inv_one], h2⟩

/-- `h^C`: each row of the circuit takes the column of the next one. -/
def Circuit.act {ρ χ : Type} [DecidableEq ρ] [Fintype ρ] (c : Circuit ρ) (h : ρ ≃ χ) : ρ ≃ χ :=
  c.σ.trans h

/-- Check: the reversed circuit undoes the circuit. -/
theorem Circuit.act_rev {ρ χ : Type} [DecidableEq ρ] [Fintype ρ] (c : Circuit ρ) (h : ρ ≃ χ) :
    c.rev.act (c.act h) = h := by
  ext u
  simp [Circuit.act, Circuit.rev]

/-! ## Squares -/

/-- The four pieces of a square. -/
def SkelSquare.pieces {ι : Type} [DecidableEq ι] (q : SkelSquare ι) : Finset ι :=
  {q.s₁, q.t₁, q.s₂, q.t₂}

/-- The set `S` of all the pieces of the retained squares. -/
def Retained.all {ι : Type} [DecidableEq ι] (A Z Mn : Finset ι) (sqA sqZ sqM : ι → SkelSquare ι) :
    Finset ι :=
  A.biUnion (fun u => (sqA u).pieces) ∪ Z.biUnion (fun u => (sqZ u).pieces) ∪
    Mn.biUnion (fun u => (sqM u).pieces)

end Toolbox
