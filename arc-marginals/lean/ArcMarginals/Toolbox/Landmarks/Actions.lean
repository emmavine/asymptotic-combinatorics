module

public import ArcMarginals.Toolbox.Landmarks.Frame
public import ArcMarginals.Toolbox.Landmarks.Witness

@[expose] public section

/-!
# Actions given by data: the system for the local lemma for replacements
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Toolbox.Landmarks

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n k : ℕ}

structure Defects (F : Frame ι κ n k) (D : Type) where
  valid : Equiv.Perm ι → D → Prop
  supp : Equiv.Perm ι → D → Finset ι
  circ : D → List κ
  coef : D → ℝ
  idx : D → ι
  coef0 : ∀ d, 0 ≤ coef d
  nodup : ∀ w d, valid w d → ((circ d).map F.lvl).Nodup
  live : ∀ w d, valid w d → ∀ c ∈ circ d, F.K w c ≠ 0 ∧ F.rows c ⊆ F.U c ∧ F.U c ⊆ supp w d
  idx_mem : ∀ w d, valid w d → idx d ∈ supp w d
  loc : ∀ w ∈ F.Om, ∀ w' ∈ F.Om, ∀ d, valid w d → (∀ x ∈ supp w d, w x = w' x) →
    valid w' d ∧ supp w' d = supp w d

def rst (S : Finset ι) (w : ι → ι) : ι → ι := fun x => if x ∈ S then w x else x

end

end Toolbox.Landmarks
