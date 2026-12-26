module

public import Groups.Main

/-!
# Second phase: all finite groups, and the chromatic number

The labels are in the abelianization. Compared with the abelian case only the paths are new: `PathsGroup` replaces
`PathsAbelian`, and the lower bound `CoreLower` is used without any change.
-/

@[expose] public section

namespace Groups

open Finset

theorem fiber_card (G : Type) [Group G] [Fintype G] [Fintype (Group.Abelianization G)] [DecidableEq (Group.Abelianization G)]
    (h : Group.Abelianization G) : (univ.filter fun x : G => Abelianization.of x = h).card * Fintype.card (Group.Abelianization G) =
      Fintype.card G := by
  classical
  have same : ∀ h', (univ.filter fun x : G => Abelianization.of x = h').card =
      (univ.filter fun x : G => Abelianization.of x = h).card := by
    intro h'
    obtain ⟨g, hg⟩ : ∃ g : G, Abelianization.of g = h * h'⁻¹ := QuotientGroup.mk_surjective _
    refine card_equiv (Equiv.mulLeft g) fun x => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, map_mul, hg]
    constructor
    · rintro rfl; rw [inv_mul_cancel_right]
    · intro e
      rw [mul_assoc, mul_eq_left, inv_mul_eq_one] at e
      exact e.symm
  have s := card_eq_sum_card_fiberwise (f := fun x : G => Abelianization.of x) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [sum_congr rfl fun h' _ => same h', sum_const, smul_eq_mul, card_univ, card_univ] at s
  rw [s, mul_comm]

/-- The table of a finite group, with the labels in the abelianization, written additively. -/
@[reducible] noncomputable def grModel (G : Type) [Group G] [Fintype G] [DecidableEq G] : Model where
  α := G
  H := Additive (Group.Abelianization G)
  fH := Fintype.ofFinite (Group.Abelianization G)
  dH := fun a b => Classical.propDecidable (a = b)
  L := fun x y => x * y
  π := fun x => Additive.ofMul (Abelianization.of x)
  row x := (Equiv.mulLeft x).bijective
  col y := (Equiv.mulRight y).bijective
  hom x y := by rw [map_mul, ofMul_mul]
  fib h := @fiber_card G _ _ (Fintype.ofFinite (Group.Abelianization G)) (fun a b => Classical.propDecidable (a = b))
    (Additive.toMul h)

/-- **All groups**: random paths (section 10). -/
def PathsGroup : Prop :=
  ∀ Ck : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], n₀ ≤ Fintype.card G →
    HasPaths (grModel G) Ck C

def StepCompletionGroup : Prop := UpperCompletion → CoreLower → PathsGroup → TheoremCompletion
def StepCountGroup : Prop := TheoremCompletion → TheoremGroup
def StepChromatic : Prop := TheoremCompletion → TheoremGroup → TheoremChromatic

/-- What the second phase adds to `Results`. -/
structure ResultsGroup : Prop where
  paths : PathsGroup
  completion : StepCompletionGroup
  count : StepCountGroup
  chromatic : StepChromatic

variable (R : Results) (R' : ResultsGroup)

include R R'

theorem completion_of : TheoremCompletion := R'.completion R.upper (coreLower_of R) R'.paths

theorem group_of : TheoremGroup := R'.count (completion_of R R')

theorem chromatic_of : TheoremChromatic := R'.chromatic (completion_of R R') (group_of R R')

end Groups
