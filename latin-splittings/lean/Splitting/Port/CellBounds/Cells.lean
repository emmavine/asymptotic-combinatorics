module

/- Adapted from ProperPlex/CellBounds/Cells.lean of the library ProperPlex. -/

public import Splitting.Port.CellBounds.Comparison

/-! # Comparisons of the modulus of one cell factor -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m : ℕ} {b : Fin m} {A : E → Finset V} {p : Fin m → ℝ} {θ x : Angles b V} {e : E}
    {D T : ℝ}

theorem cell_A (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : ∀ i j, |increment A x e i j| ≤ T) (hT : T ≤ 1 / 16) (θ : Angles b V) :
    ‖char p (cell A (θ + x) e)‖ ≤ ‖char p (cell A x e)‖ * Real.exp
      (-(pairAvg p (fun i j => d A θ e i j ^ 2)) / 32 -
        pairAvg p (fun i j => d A θ e i j * increment A x e i j) / 2 + 16 * T ^ 6) := by
  rw [show cell A (θ + x) e = cell A θ e + cell A x e from funext (cell_add A θ x e)]
  exact char_A hp hs (differences_d A θ e) (differences_increment A x e) (d_bound A θ e) ht hT

theorem cell_B (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hd : ∀ i j, |d A θ e i j| ≤ D) (ht : ∀ i j, |increment A x e i j| ≤ T)
    (hd₀ : 0 ≤ D) (ht₀ : 0 ≤ T) (hD : D ≤ 1 / 16) (hT : T ≤ 1 / 16) :
    0 < ‖char p (cell A x e)‖ ∧ 0 < ‖char p (cell A (θ + x) e)‖ ∧
      |Real.log ‖char p (cell A (θ + x) e)‖ - Real.log ‖char p (cell A x e)‖ +
        pairAvg p (fun i j => d A θ e i j ^ 2 + 2 * d A θ e i j * increment A x e i j) / 4| ≤
          8 * mixedError D T := by
  rw [show cell A (θ + x) e = cell A θ e + cell A x e from funext (cell_add A θ x e)]
  exact char_B hp hs (differences_d A θ e) (differences_increment A x e) hd ht hd₀ ht₀ hD hT

end ProperPlex.Fourier

end
