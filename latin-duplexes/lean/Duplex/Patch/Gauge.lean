module

public import Mathlib

@[expose] public section

/-!
# One number for the error of a signature

A signature has a finite part, which has to be exact, and some angles, each with its own unit of length.
A gauge collects the allowed errors in increasing sets `ball r`.
-/

namespace Duplex.Patch
open Finset

structure Gauge (G : Type*) [AddCommGroup G] where
  ball : ℝ → Set G
  zero_mem : 0 ∈ ball 0
  neg_mem : ∀ {r g}, g ∈ ball r → -g ∈ ball r
  add_mem : ∀ {r r' g h}, g ∈ ball r → h ∈ ball r' → g + h ∈ ball (r + r')
  mono : ∀ {r r'}, r ≤ r' → ball r ⊆ ball r'

namespace Gauge

variable {G : Type*} [AddCommGroup G] (B : Gauge G)

theorem sum_mem {ι : Type*} (s : Finset ι) {g : ι → G} {r : ι → ℝ} (h : ∀ i ∈ s, g i ∈ B.ball (r i)) :
    ∑ i ∈ s, g i ∈ B.ball (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.zero_mem
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact B.add_mem (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A finite part which is exact, and circles with the units `t j`. -/
noncomputable def circles (H : Type*) [AddCommGroup H] {ι : Type*} (t : ι → ℝ) (ht : ∀ j, 0 ≤ t j) :
    Gauge (H × (ι → UnitAddCircle)) where
  ball r := {g | g.1 = 0 ∧ ∀ j, ‖g.2 j‖ ≤ r * t j}
  zero_mem := by simp
  neg_mem := by
    rintro r g ⟨h1, h2⟩
    exact ⟨by simp [h1], fun j => by simpa using h2 j⟩
  add_mem := by
    rintro r r' g h ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], fun j => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h2 j) (h4 j))⟩
  mono := by
    rintro r r' h g ⟨h1, h2⟩
    exact ⟨h1, fun j => (h2 j).trans (mul_le_mul_of_nonneg_right h (ht j))⟩

end Gauge

end Duplex.Patch
