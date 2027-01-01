module

/- Adapted from ProperPlex/GridBox/Translation.lean of the library ProperPlex. -/

public import Splitting.Port.GridBox.Base

/-! # Translation of boxes and their boundary layer -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

section Translation

variable {I : Type} [AddCommGroup I] [DecidableEq I]

/-- Translation of a finite set. -/
def shiftSet (z : I) (S : Finset I) : Finset I := S.image fun a => z + a

@[simp] theorem mem_shiftSet {a z : I} {S : Finset I} :
    a ∈ shiftSet z S ↔ a - z ∈ S := by
  rw [shiftSet, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [add_sub_cancel_left]
  · intro h
    exact ⟨a - z, h, add_sub_cancel _ _⟩

@[simp] theorem zero_shiftSet (S : Finset I) : shiftSet 0 S = S := by
  ext a
  simp

theorem sum_shiftSet {R : Type} [AddCommMonoid R] (z : I) (S : Finset I) (f : I → R) :
    (∑ a ∈ shiftSet z S, f a) = ∑ a ∈ S, f (z + a) :=
  sum_image (fun _ _ _ _ h => add_left_cancel h)

end Translation

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {m M : ℕ} [NeZero M] {b : Fin m}
    {A : E → Finset V} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {h t : ℝ} {a z : Domain b V M}

theorem angles_dist (a : Domain b V M) (i : Free b) (v : V) :
    turnDist (angles a i v) = |angles a i v| := coord_dist _

theorem angles_add_le (a z : Domain b V M) (i : Free b) (v : V) :
    |angles (a + z) i v| ≤ |angles a i v| + |angles z i v| := by
  rw [← angles_dist, ← angles_dist, ← angles_dist, (angles_add a z i v).turnDist_eq]
  exact turnDist_add_le _ _

theorem angles_sub_le (a z : Domain b V M) (i : Free b) (v : V) :
    |angles (a - z) i v| ≤ |angles a i v| + |angles z i v| := by
  rw [← angles_dist, ← angles_dist, ← angles_dist, (angles_sub a z i v).turnDist_eq]
  exact turnDist_sub_le _ _

theorem box_add (ha : a ∈ box Γ b M h) (hz : z ∈ box Γ b M t) :
    a + z ∈ box Γ b M (h + t) := by
  obtain ⟨g, hg, hx⟩ := mem_box.mp ha
  obtain ⟨f, hf, hy⟩ := mem_box.mp hz
  refine mem_box.mpr ⟨g + f, hg.add hf, fun i v => ?_⟩
  rw [add_sub_add_comm]
  exact (angles_add_le _ _ i v).trans (add_le_add (hx i v) (hy i v))

theorem box_sub (ha : a ∈ box Γ b M h) (hz : z ∈ box Γ b M t) :
    a - z ∈ box Γ b M (h + t) := by
  obtain ⟨g, hg, hx⟩ := mem_box.mp ha
  obtain ⟨f, hf, hy⟩ := mem_box.mp hz
  refine mem_box.mpr ⟨g - f, hg.sub hf, fun i v => ?_⟩
  rw [sub_sub_sub_comm]
  exact (angles_sub_le _ _ i v).trans (add_le_add (hx i v) (hy i v))

theorem small_box_subset_shift (hz : z ∈ box Γ b M (h / 2)) :
    box Γ b M (h / 2) ⊆ shiftSet z (box Γ b M h) := by
  intro a ha
  exact mem_shiftSet.mpr (by simpa only [add_halves] using box_sub ha hz)

theorem shift_subset_large_box (hh : 0 ≤ h) (hz : z ∈ box Γ b M (h / 2)) :
    shiftSet z (box Γ b M h) ⊆ box Γ b M (2 * h) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  exact box_mono _ _ _ (by linarith : h / 2 + h ≤ 2 * h) (box_add hz hx)

/-- Both one-sided differences are contained in the same boundary layer. -/
theorem boundary_subset (hh : 0 ≤ h) (hz : z ∈ box Γ b M (h / 2)) :
    (shiftSet z (box Γ b M h) \ box Γ b M h) ∪
      (box Γ b M h \ shiftSet z (box Γ b M h)) ⊆
        box Γ b M (2 * h) \ box Γ b M (h / 2) := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨shift_subset_large_box hh hz h₁,
      fun h₃ => h₂ (box_mono _ _ _ (by linarith : h / 2 ≤ h) h₃)⟩
  · obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨box_mono _ _ _ (by linarith : h ≤ 2 * h) h₁,
      fun h₃ => h₂ (small_box_subset_shift hz h₃)⟩

end ProperPlex.Fourier

end
