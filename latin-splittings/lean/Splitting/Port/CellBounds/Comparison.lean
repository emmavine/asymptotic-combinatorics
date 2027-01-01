module

/- Adapted from ProperPlex/CellBounds/Comparison.lean of the library ProperPlex. -/

public import Splitting.Port.CellBounds.Pairs
public import ProperPlex.CellBounds.Log
public import ProperPlex.CellBounds.Tilt

/-! # One-sided and two-sided comparisons of the cell modulus -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

variable {m : ℕ} {p x y : Fin m → ℝ} {δ t : Fin m → Fin m → ℝ} {D T : ℝ}

theorem Differences.near_one (hy : Differences y t) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : ∀ i j, |t i j| ≤ T) : 1 - T ^ 2 / 2 ≤ ‖char p y‖ ^ 2 ∧ ‖char p y‖ ^ 2 ≤ 1 := by
  rw [hy.char_sq]
  exact ⟨(pairAvg_const hs _).symm.le.trans (pairAvg_mono hp fun i j => cos_small (ht i j)),
    (pairAvg_mono hp (g := fun _ _ => 1) fun _ _ => Real.cos_le_one _).trans_eq
      (pairAvg_const hs 1)⟩

theorem Differences.change (hx : Differences x δ) (hy : Differences y t) (p : Fin m → ℝ) :
    ‖char p y‖ ^ 2 - ‖char p (x + y)‖ ^ 2 =
      pairAvg p (fun i j => Real.cos (t i j) - Real.cos (δ i j + t i j)) := by
  rw [hy.char_sq, (hx.add hy).char_sq, pairAvg_sub]

theorem square_exp_bound {a w u : ℝ} (hw : 0 ≤ w)
    (h : w ^ 2 * u ≤ w ^ 2 - a ^ 2) : a ≤ w * Real.exp (-u / 2) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  have he : Real.exp (-u / 2) ^ 2 = Real.exp (-u) := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [mul_pow, he]
  exact le_trans (by linarith only [h] : a ^ 2 ≤ w ^ 2 * (-u + 1))
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _))

/-- The first character may be anywhere on the circle. The shifted one may vanish. -/
theorem char_A (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : Differences x δ) (hy : Differences y t) (hd : ∀ i j, |δ i j| ≤ Real.pi)
    (ht : ∀ i j, |t i j| ≤ T) (hT : T ≤ 1 / 16) :
    ‖char p (x + y)‖ ≤ ‖char p y‖ * Real.exp
      (-(pairAvg p (fun i j => δ i j ^ 2)) / 32 -
        pairAvg p (fun i j => δ i j * t i j) / 2 + 16 * T ^ 6) := by
  obtain ⟨h₁, h₂⟩ := hy.near_one hp hs ht
  have he : pairAvg p (fun i j => ‖char p y‖ ^ 2 *
        (δ i j ^ 2 / 16 + δ i j * t i j - 32 * T ^ 6)) ≤ ‖char p y‖ ^ 2 - ‖char p (x + y)‖ ^ 2 := by
    rw [hx.change hy]
    exact pairAvg_mono hp fun i j => tilt_cosine (hd i j) (ht i j) hT h₁ h₂
  rw [pairAvg_mul, pairAvg_sub, pairAvg_add, pairAvg_const hs,
    show (fun i j => δ i j ^ 2 / 16) = (fun i j => (1 / 16 : ℝ) * δ i j ^ 2) by
      funext i j; ring, pairAvg_mul] at he
  refine (square_exp_bound (norm_nonneg _) he).trans_eq ?_
  congr 2
  ring

/-- Two-sided logarithmic comparison with a uniform mixed fourth-order remainder. -/
theorem char_B (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : Differences x δ) (hy : Differences y t)
    (hd : ∀ i j, |δ i j| ≤ D) (ht : ∀ i j, |t i j| ≤ T)
    (hd₀ : 0 ≤ D) (ht₀ : 0 ≤ T) (hD : D ≤ 1 / 16) (hT : T ≤ 1 / 16) :
    0 < ‖char p y‖ ∧ 0 < ‖char p (x + y)‖ ∧
      |Real.log ‖char p (x + y)‖ - Real.log ‖char p y‖ +
        pairAvg p (fun i j => δ i j ^ 2 + 2 * δ i j * t i j) / 4| ≤
          8 * mixedError D T := by
  obtain ⟨h₁, h₂⟩ := hy.near_one hp hs ht
  have hu : |‖char p y‖ ^ 2 - ‖char p (x + y)‖ ^ 2| ≤ D ^ 2 / 2 + D * T := by
    rw [hx.change hy]
    exact pairAvg_abs hp hs fun i j => cos_change (hd i j) (ht i j)
  have he : |‖char p y‖ ^ 2 - ‖char p (x + y)‖ ^ 2 -
      pairAvg p (fun i j => δ i j ^ 2 / 2 + δ i j * t i j)| ≤ mixedError D T := by
    rw [hx.change hy, ← pairAvg_sub]
    exact pairAvg_abs hp hs fun i j => cos_change_error (hd i j) hD (ht i j)
  have heq : pairAvg p (fun i j => δ i j ^ 2 + 2 * δ i j * t i j) / 4 =
      pairAvg p (fun i j => δ i j ^ 2 / 2 + δ i j * t i j) / 2 := by
    rw [show (fun i j => δ i j ^ 2 + 2 * δ i j * t i j) =
        (fun i j => 2 * (δ i j ^ 2 / 2 + δ i j * t i j)) by funext i j; ring, pairAvg_mul]
    ring
  rw [heq]
  exact log_comparison hd₀ ht₀ hD hT (norm_nonneg _) (norm_nonneg _) h₁ h₂ hu he

end ProperPlex.Fourier

end
