module

/- Adapted from ProperPlex/Linear/Factor.lean of the library ProperPlex. -/

public import Splitting.Port.Linear.Balance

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

open Transfer

variable {g : Domain b V M}

def together (A : E → Finset V) (p : E → Fin m → ℝ)
    (a z : Domain b V M) (e : E) (i : Fin m) :=
  noise A p a e i + noise A p z e i

def third (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (a z : Domain b V M) :=
  ∑ e ∈ D, cubicCell (p e) (together A p a z e)

theorem together_zero (hl : Law A n r ρ α k b D G p) (a z : Domain b V M) (e : E) :
    ∑ i, p e i * together A p a z e i = 0 := by
  simp only [together,noise,mul_add,sum_add_distrib,centered_mean (hl.total e),add_zero]

theorem branch_angle (hy : ∀ i, cellLift A z e i = radians A y e i)
    (a : Domain b V M) (i : Fin m) :
    2 * Real.pi * branch A a y e i = cellLift A a e i + cellLift A z e i := by
  rw [branch,mul_add,hy]
  rfl

theorem branch_center (hy : ∀ i, cellLift A z e i = radians A y e i)
    (a : Domain b V M) (p : E → Fin m → ℝ) (i : Fin m) :
    2 * Real.pi * (branch A a y e i - Covariance.mean (p e) (branch A a y e)) =
      together A p a z e i := by
  rw [mul_sub,branch_angle hy a i]
  unfold together noise centered Covariance.mean
  rw [mul_sum]
  simp_rw [mul_left_comm (2 * Real.pi) (p e _),branch_angle hy,mul_add,sum_add_distrib]
  ring

theorem factor (hy : ∀ i, cellLift A z e i = radians A y e i)
    (a : Domain b V M) (p : E → Fin m → ℝ) :
    Fourier.char (p e) (cell A (angles a + y) e) =
      centerChar (p e) (together A p a z e) * wave (Covariance.mean (p e) (branch A a y e)) := by
  rw [char_congr _ (branch_congr A a y e),Fourier.char,centerChar,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,← branch_center hy a p i]
  change _ = (p e i : ℂ) * (wave (_ - _) * wave _)
  rw [← wave_add,sub_add_cancel]

end

end ProperPlex.Central
