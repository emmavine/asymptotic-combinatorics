module

/- Adapted from ProperPlex/Move/Lifts.lean of the library ProperPlex. -/

public import Splitting.Port.Move.Size

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

variable {f : E} {N R P : ℝ} {h : Fine (n : ℝ) r M}

/-- A representative which is valid on every cell. -/
def Represents (A : E → Finset V) (a : Domain b V M) (y : Angles b V) : Prop :=
  ∀ e i, Turns (cell A (angles a) e i) (cell A y e i)

theorem represents_box (ha : a ∈ box Γ b M (width n r)) :
    ∃ y : Angles b V, (∀ i v, |y i v| ≤ width n r) ∧ Represents A a y := by
  obtain ⟨g,hg,hx⟩ := mem_box.mp ha
  exact ⟨angles (a-g),hx,hg.sub_cell a⟩

theorem Represents.add (ha : Represents A a y) (z : Domain b V M) :
    Represents A (z+a) (angles z + y) := by
  intro e i
  apply ((angles_add z a).cell A e i).trans
  rw [cell_add,cell_add]
  exact (Turns.refl _).add (ha e i)

theorem Represents.lift (ha : Represents A a y) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hy : ∀ i v, |y i v| ≤ 2*width n r) (e : E) (i : Fin m) :
    cellLift A a e i = radians A y e i := by
  have hw := h.width_pos
  rw [cellLift,radians,(ha e i).center_of_small]
  exact (cell_abs_le ht (by positivity) hy e i).trans_lt (by linarith only [h.width_upper])

theorem Represents.diff (ha : Represents A a y) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hy : ∀ i v, |y i v| ≤ 2*width n r) (e : E) (i j : Fin m) :
    d A (angles a) e i j = increment A y e i j := by
  have hw := h.width_pos
  rw [d,increment_eq,((ha e i).sub (ha e j)).center_of_small]
  exact (cell_diff_le ht (by positivity) hy e i j).trans_lt (by linarith only [h.width_upper])

theorem Rounded.double_bound (hz : Rounded n x z) (h : Fine (n : ℝ) r M) (i v) :
    |angles z i v| ≤ 2*width n r :=
  (hz.bound i v).trans (h.half_width.trans (by linarith only [h.width_pos]))

theorem Rounded.diff (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (e : E) (i j : Fin m) :
    d A (angles z) e i j = increment A (angles z) e i j :=
  Represents.diff (fun _ _ => Turns.refl _) h ht (hz.double_bound h) e i j

theorem Rounded.noise_add (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (ha : a ∈ box Γ b M (width n r))
    (p : E → Fin m → ℝ) (e : E) (i : Fin m) :
    noise A p (z+a) e i = form A p e i (angles z) + noise A p a e i := by
  obtain ⟨y,hy,hc⟩ := represents_box ha
  have he (j v) : |(angles z + y) j v| ≤ 2*width n r :=
    (abs_add_le _ _).trans ((add_le_add (hz.bound j v) (hy j v)).trans
      (by linarith only [h.half_width,h.width_pos]))
  have hf (j v) : |y j v| ≤ 2*width n r :=
    (hy j v).trans (by linarith only [h.width_pos])
  rw [noise_lift ((hc.add z).lift h ht he e),noise_lift (hc.lift h ht hf e),form_add]

end

end ProperPlex.Central
