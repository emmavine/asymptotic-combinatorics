module

/- Adapted from ProperPlex/CellBounds/Main.lean of the library ProperPlex. -/

public import Splitting.Port.CellBounds.Global

/-! # The multiplicative comparison for small perturbations of arbitrary grid points -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ M : ℕ} [NeZero M] {α T : ℝ} {b : Fin m} {k : Fin m → ℕ} {A : E → Finset V}
    {p : E → Fin m → ℝ} {D G : Finset E} {y : Domain b V M} {x : Angles b V}

theorem gridWeight_tilt (hp : Law A n r ρ α k b D G p) (u : Domain b V M)
    (hx : Congruent (angles y) x) (ht : ∀ e i j, |increment A x e i j| ≤ T) (hT : T ≤ 1 / 16) :
    gridWeight A k p (u + y) ≤ gridWeight A k p y * Real.exp
      (-action A D p (angles u) / 16 - slope A D p (angles u) x / 2 + 16 * D.card * T ^ 6) := by
  have hc := (angles_add u y).trans ((Congruent.refl _).add hx)
  rw [gridWeight_prod hp, gridWeight_prod hp]
  calc
    _ ≤ ∏ e ∈ D, ‖char (p e) (cell A (angles y) e)‖ * Real.exp
        (-(pairAvg (p e) (fun i j => d A (angles u) e i j ^ 2)) / 32 -
          pairAvg (p e) (fun i j => d A (angles u) e i j * increment A x e i j) / 2 +
            16 * T ^ 6) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_
      rw [hc.char, hx.char]
      exact cell_A (hp.nonneg e) (hp.total e) (ht e) hT (angles u)
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, sum_add_distrib, sum_sub_distrib,
        ← sum_div, ← sum_div, sum_neg_distrib, sum_const, nsmul_eq_mul]
      simp only [pairAvg, action, slope, mul_assoc]
      congr 2
      ring

end ProperPlex.Fourier

end
