module

/- Adapted from ProperPlex/Ratios/Product.lean of the library ProperPlex. -/

public import Splitting.Port.Move.Boundary
public import Splitting.Port.CellBounds.Cells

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

theorem compare_products {f g : E → ℝ}
    (hc : ∀ e ∈ D, 0 < w₁ e ∧ 0 < w₂ e ∧
      |Real.log (w₂ e) - Real.log (w₁ e) + f e| ≤ g e) :
    ∃ t : ℝ, (∏ e ∈ D, w₂ e) = (∏ e ∈ D, w₁ e) * Real.exp t ∧
      |t + ∑ e ∈ D, f e| ≤ ∑ e ∈ D, g e := by
  have ha (e) (he : e ∈ D) := (hc e he).1
  have hb (e) (he : e ∈ D) := (hc e he).2.1
  refine ⟨Real.log (∏ e ∈ D, w₂ e) - Real.log (∏ e ∈ D, w₁ e),?_,?_⟩
  · have hh := prod_pos ha
    rw [Real.exp_sub,Real.exp_log hh,Real.exp_log (prod_pos hb)]
    field_simp
  · rw [Real.log_prod (fun e he => (hb e he).ne'),
      Real.log_prod (fun e he => (ha e he).ne'),← sum_sub_distrib,← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => (hc e he).2.2)

def quadratic (A : E → Finset V) (p : E → Fin m → ℝ)
    (x y : Angles b V) (e : E) :=
  pairAvg (p e) (fun i j => d A x e i j ^ 2 +
    2 * d A x e i j * increment A y e i j) / 4

theorem quadratic_eq (A : E → Finset V) (p : E → Fin m → ℝ) (D : Finset E)
    (x y : Angles b V) :
    (∑ e ∈ D, quadratic A p x y e) = action A D p x / 2 + Fourier.slope A D p x y / 2 := by
  rw [action,Fourier.slope]
  simp only [quadratic,pairAvg,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Represents.factor (ha : Represents A a y) (p : E → Fin m → ℝ) (e : E) :
    Fourier.char (p e) (cell A (angles a) e) = Fourier.char (p e) (cell A y e) :=
  char_congr (p e) (ha e)

end

end ProperPlex.Central
