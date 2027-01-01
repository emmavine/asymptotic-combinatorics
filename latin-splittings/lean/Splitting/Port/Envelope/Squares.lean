module

/- Adapted from ProperPlex/Envelope/Squares.lean of the library ProperPlex. -/

public import Splitting.Port.Envelope.Base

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

variable {H : E → ℝ} {T : ℝ}

theorem envelope_sq (A : E → Finset V) (a : Domain b V M) (e : E) :
    envelope A a e ^ 2 ≤ 256 * ∑ i, turnDist (cell A (angles a) e i)^2 := by
  rw [envelope,cellLift,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi),← mul_assoc,mul_pow]
  exact mul_le_mul (by nlinarith only [Real.pi_pos,Real.pi_lt_four] :
    (2 * (2 * Real.pi))^2 ≤ 256)
    (single_le_sum (f := fun i => turnDist (cell A (angles a) e i)^2) (fun _ _ =>
      sq_nonneg _) (mem_univ (peak A a e))) (sq_nonneg _) (by norm_num)

theorem Low.envelope_sq_sum (h : Low A D r a) :
    ∑ e ∈ D, envelope A a e ^ 2 ≤ 256 * (r : ℝ)^4 := by
  apply (sum_le_sum (fun e (_ : e ∈ D) => envelope_sq A a e)).trans
  rw [← mul_sum, ← sumEnergy_cells]
  exact mul_le_mul_of_nonneg_left h.energy (by norm_num)

theorem cells_count (hg : Geometry A n ρ q w) (D : Finset E) :
    (D.card : ℝ) ≤ (n : ℝ)^2 := by
  exact_mod_cast (card_le_univ D).trans hg.size_hi

theorem Low.envelope_sum (h : Low A D r a) (hg : Geometry A n ρ q w) :
    ∑ e ∈ D, envelope A a e ≤ 16 * (n : ℝ) * (r : ℝ)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (sum_sq_bound D (envelope A a)).trans ((mul_le_mul (cells_count hg D)
    h.envelope_sq_sum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))

end

end ProperPlex.Central
