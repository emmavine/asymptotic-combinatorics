module

/- Adapted from ProperPlex/Ratios/Comparison.lean of the library ProperPlex. -/

public import Splitting.Port.Ratios.Product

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

variable {T : ℝ} {w₁ w₂ : E → ℝ}

def expense (A : E → Finset V) (D : Finset E) (z : Domain b V M) (T : ℝ) :=
  ∑ e ∈ D, 8 * mixedError (envelope A z e) T

/-- The perturbation z may be a small step or a representative of a low class. -/
theorem weight_comparison (h : Fine (n : ℝ) r M) (ht : triples A)
    (hl : Law A n r ρ α k b D G p)
    (hy : ∀ i v, |y i v| ≤ width n r) (ha : Represents A a y)
    (hδ : ∀ e ∈ D, ∀ i j, |d A (angles z) e i j| ≤ envelope A z e)
    (hshort : ∀ e ∈ D, envelope A z e ≤ 1/16) :
    ∃ t : ℝ, gridWeight A k p (z+a) = gridWeight A k p a * Real.exp t ∧
      |t + (action A D p (angles z) / 2 + Fourier.slope A D p (angles z) y / 2)| ≤
        expense A D z (96*width n r) := by
  have hw := h.width_pos
  rw [← quadratic_eq,gridWeight_prod hl,gridWeight_prod hl]
  apply compare_products
  intro e he
  rw [ha.factor,(ha.add z).factor]
  have hi (i j) : |increment A y e i j| ≤ 96*width n r :=
    (increment_abs_le ht hw.le hy e i j).trans (by linarith only [hw])
  exact cell_B (hl.nonneg e) (hl.total e) (hδ e he) hi (envelope_nonneg _ _ _)
    (by positivity) (hshort e he) h.width_upper

theorem Rounded.d_bound (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (e : E) (i j : Fin m) :
    |d A (angles z) e i j| ≤ envelope A z e := by
  have he : Represents A z (angles z) := fun _ _ => Turns.refl _
  have hh := he.lift h ht (hz.double_bound h) e
  have hu := diff_le_envelope A z e i j
  rw [hh,hh] at hu
  rw [hz.diff h ht]
  exact hu

end

end ProperPlex.Central
