module

/- Adapted from ProperPlex/GridBox/Main.lean of the library ProperPlex. -/

public import Splitting.Port.GridBox.Lifts
public import Splitting.Port.GridBox.Size

/-! # Canonical cell phases and the weighted cost of a translation -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Covariance

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r M : ℕ} [NeZero M] {b : Fin m} {A : E → Finset V} {ok : ℕ → Prop} {Γ : Gauges A ok}
    {a z : Domain b V M} {h : ℝ}

/-- Canonical real angles of the cells, in radians. -/
def cellLift (A : E → Finset V) (a : Domain b V M) (e : E) (i : Fin m) : ℝ :=
  2 * Real.pi * center (cell A (angles a) e i)

@[simp] theorem cellLift_b (A : E → Finset V) (a : Domain b V M) (e : E) :
    cellLift A a e b = 0 := by simp [cellLift, center]

theorem box_lift (hs : Scale n r) (ht : triples A) (ha : a ∈ box Γ b M (2 * width n r)) :
    ∃ g, GridGauge Γ g ∧ (∀ i v, |angles (a - g) i v| ≤ 2 * width n r) ∧
      (∀ e i, cellLift A a e i = radians A (angles (a - g)) e i) ∧
      (∀ e i j, d A (angles a) e i j = increment A (angles (a - g)) e i j) := by
  obtain ⟨g, hg, hx⟩ := mem_box.mp ha
  have hw := (growth_of_scale hs).width_pos
  have hc := (growth_of_scale hs).width_cell
  refine ⟨g, hg, hx, fun e i => ?_, fun e i j => hg.d_eq ht (by positivity) hc hx e i j⟩
  rw [cellLift, radians, hg.center_cell ht (by positivity) (by linarith only [hw, hc]) hx e i]

theorem box_d (hs : Scale n r) (ht : triples A) (ha : a ∈ box Γ b M (2 * width n r))
    (e : E) (i j : Fin m) :
    d A (angles a) e i j = cellLift A a e i - cellLift A a e j ∧
      |d A (angles a) e i j| ≤ 1 / 16 := by
  obtain ⟨g, _, hx, hc, hd⟩ := box_lift hs ht ha
  have hw := (growth_of_scale hs).width_pos
  rw [hd, hc, hc]
  exact ⟨rfl, (increment_abs_le ht (by positivity) hx e i j).trans (growth_of_scale hs).width_increment⟩

/-- A weighted boundary estimate ready for the two terms in a change of variables. -/
theorem sum_boundary_le (hh : 0 ≤ h) (hz : z ∈ box Γ b M (h / 2))
    (w : Domain b V M → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a ∈ shiftSet z (box Γ b M h) \ box Γ b M h, w a) +
      (∑ a ∈ box Γ b M h \ shiftSet z (box Γ b M h), w a) ≤
        ∑ a ∈ box Γ b M (2 * h) \ box Γ b M (h / 2), w a := by
  have hd : Disjoint (shiftSet z (box Γ b M h) \ box Γ b M h)
      (box Γ b M h \ shiftSet z (box Γ b M h)) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (boundary_subset hh hz) (fun a _ _ => hw a)

end ProperPlex.Fourier

end
