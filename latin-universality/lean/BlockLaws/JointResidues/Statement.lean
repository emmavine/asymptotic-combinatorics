module

public import BlockLaws.Boxes.Statement
public import BlockLaws.Residues.Statement

@[expose] public section

namespace BlockLaws.JointResidues

open Finset Filter
open scoped Topology

variable {n D i j k : ℕ}

noncomputable section


open Boxes

/-- Uniform joint residues on the free blocks, with one modulus per block. -/
def Critical : Prop :=
  ∀ (i j k : ℕ), 0 < i → 0 < j → 0 < k → ∀ η : ℝ, 0 < η →
    ∀ (n : ℕ → ℕ) (ℓ : ℕ → Block 1 i j k → ℕ), Tendsto n atTop atTop →
    ∀ (Q : (m : ℕ) → Square (n m)) (s : ℕ → Sizes i) (t : ℕ → Sizes j) (u : ℕ → Sizes k),
      (∀ᶠ m in atTop, Latin (Q m) ∧ Interior (n m) η (s m) ∧
        Interior (n m) η (t m) ∧ Interior (n m) η (u m) ∧ (∀ b, 2 ≤ ℓ m b)) →
      ((∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a,
        |(volume (ℓ m) : ℝ) * residue (Q m) (s m) (t m) (u m) (ℓ m) a - 1| ≤ ε) ↔
        Tendsto (fun m => (peak (ℓ m) : ℝ) / (n m : ℝ)) atTop (𝓝 0))

/-- Keep only the selected class. -/
def reduce (a : Fin i) (X : Paint n i) : Paint n 1 :=
  fun x => if X x = some a then some 0 else none

def binary (n : ℕ) (a : Fin i) (s : Sizes i) : Sizes 1
  | none => n - s (some a)
  | some _ => s (some a)

example (ℓ : Block 1 1 1 1 → ℕ) : peak ℓ = ℓ ((0,0,0),0) := by
  have hx : (univ : Finset (Block 1 1 1 1)) = {((0,0,0),0)} := by
    ext b
    simp [Subsingleton.elim b ((0,0,0),0)]
  rw [peak,hx,sup_singleton]

end
end BlockLaws.JointResidues
