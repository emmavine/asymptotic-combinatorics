module

public import BlockLaws.Examples.Skeleton
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! # Incidence identities for a family sharing three colourings -/

@[expose] public section

namespace BlockLaws.Examples

open Finset
noncomputable section

variable {n D i j k : ℕ} {S : Family n D}

/-- Summing all symbols selects the unique symbol at the cell. -/
theorem table_eq_blocks (S : Family n D) (X : Paint n i) (Y : Paint n j) (Z : Paint n k) :
    table (synchronized S) X Y Z = blocks S X Y Z := by
  funext b
  unfold table blocks
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem (S b.1 x y) (mem_univ _)]
  · simp [synchronized]
  · intro z _ hne
    simp [synchronized, Ne.symm hne]

theorem law_eq_joint (S : Family n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    law (synchronized S) s t u = jointLaw S s t u := by
  funext E
  simp only [law, jointLaw, table_eq_blocks]

theorem synchronized_lines (hS : LatinFamily S) :
    Lines (synchronized S) (fun _ => 1) :=
  ⟨fun y z d => (hS d).lines.1 y z 0, fun x z d => (hS d).lines.2.1 x z 0,
    fun x y d => (hS d).lines.2.2 x y 0⟩

theorem synchronized_weight (S : Family n D) (x y z : Fin n) :
    weight (synchronized S x y z) = ∑ d, weight (incidence (S d) x y z) := by
  simp only [weight, synchronized, incidence, Fintype.sum_unique]

theorem synchronized_bounded (hS : LatinFamily S) : Bounded (synchronized S) D := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩ <;>
    simp only [synchronized_weight] <;> rw [sum_comm]
  · simpa using sum_le_sum (s := univ) (fun d _ => (hS d).bounded.1 y z)
  · simpa using sum_le_sum (s := univ) (fun d _ => (hS d).bounded.2.1 x z)
  · simpa using sum_le_sum (s := univ) (fun d _ => (hS d).bounded.2.2 x y)

/-- No Latin assumption is needed to interpret the Gram entries. -/
theorem synchronized_gram (S : Family n D) :
    gram (synchronized S) = agreement S := by
  funext d e
  rw [gram, agreement, agreeing, card_filter, Fintype.sum_prod_type]
  simp [synchronized, ite_mul, mul_ite, eq_comm]

def unitMark (d e : Fin D) : ℤ := if d = e then 1 else 0

/-- An isolated unit entry records exactly a private cell and its symbol. -/
theorem unit_iff (S : Family n D) (d : Fin D) (x y z : Fin n) :
    synchronized S x y z = unitMark d ↔ S d x y = z ∧ (x, y) ∈ proper S d := by
  simp only [proper, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have hz : S d x y = z := by simpa [synchronized, unitMark] using congrFun h d
    refine ⟨hz, ?_⟩
    intro e hne he
    have hz' : S e x y = z := he.symm.trans hz
    simpa [synchronized, unitMark, hz', hne] using congrFun h e
  · rintro ⟨rfl, hp⟩
    funext e
    by_cases h : d = e
    · subst e
      simp [synchronized, unitMark]
    · simp [synchronized, unitMark, h, (hp e h).symm]

theorem unit_occurrences (S : Family n D) (d : Fin D) :
    occurrences (synchronized S) (unitMark d) = (proper S d).card := by
  rw [occurrences]
  conv_rhs => rw [proper, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem (S d x y) (mem_univ _)]
  · simp [unit_iff, proper]
  · intro z _ hne
    simp [unit_iff, Ne.symm hne]

theorem synchronized_generates {δ : ℝ} (hD : 0 < D) (hp : Private S δ) :
    Generates (synchronized S) D δ := by
  intro d
  refine ⟨1, fun _ => unitMark d, fun _ => 1, ?_, ?_, ?_⟩
  · intro a
    rw [unit_occurrences]
    exact hp d
  · simpa using (show (1 : ℝ) ≤ D by exact_mod_cast hD)
  · intro e
    simp [unitMark]

theorem family_input (S : Family n D) {δ : ℝ} (hD : 0 < D)
    (hS : LatinFamily S) (hp : Private S δ) : FamilyInput S δ :=
  ⟨synchronized_bounded hS, synchronized_lines hS, synchronized_generates hD hp,
    synchronized_gram S, law_eq_joint S⟩

end
end BlockLaws.Examples
