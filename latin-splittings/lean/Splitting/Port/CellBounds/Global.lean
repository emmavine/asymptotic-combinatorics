module

/- Adapted from ProperPlex/CellBounds/Global.lean of the library ProperPlex. -/

public import Splitting.Port.CellBounds.Cells

/-! # Decay of the Fourier weight with the action -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset

variable {m : ℕ} {p x : Fin m → ℝ} {δ : Fin m → Fin m → ℝ}

theorem char_decay (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : Differences x δ) (hd : ∀ i j, |δ i j| ≤ Real.pi) :
    ‖char p x‖ ≤ Real.exp (-(pairAvg p (fun i j => δ i j ^ 2)) / 16) := by
  have he : pairAvg p (fun i j => (1 / 8 : ℝ) * δ i j ^ 2) ≤
      pairAvg p (fun i j => 1 - Real.cos (δ i j)) :=
    pairAvg_mono hp fun i j => by linarith only [cos_defect_lower (hd i j)]
  rw [pairAvg_mul, pairAvg_sub, pairAvg_const hs, ← hx.char_sq] at he
  have h := square_exp_bound (a := ‖char p x‖) (u := (1 / 8 : ℝ) * pairAvg p (fun i j => δ i j ^ 2))
    (by norm_num : (0 : ℝ) ≤ 1) (by simpa using he)
  rw [one_mul] at h
  exact h.trans_eq (by congr 1; ring)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {n r ρ M : ℕ} [NeZero M] {α : ℝ} {b : Fin m} {k : Fin m → ℕ} {A : E → Finset V}
    {p : E → Fin m → ℝ} {D G : Finset E}

theorem gridWeight_decay (hp : Law A n r ρ α k b D G p) (a : Domain b V M) :
    gridWeight A k p a ≤ Real.exp (-action A D p (angles a) / 8) := by
  rw [gridWeight_prod hp]
  calc
    _ ≤ ∏ e ∈ D, Real.exp (-(pairAvg (p e) (fun i j => d A (angles a) e i j ^ 2)) / 16) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ =>
        char_decay (hp.nonneg e) (hp.total e) (differences_d _ _ _) (d_bound _ _ _)
    _ = _ := by
      rw [← Real.exp_sum, ← sum_div, sum_neg_distrib]
      simp only [pairAvg, action]
      congr 1
      ring

end ProperPlex.Fourier

end
