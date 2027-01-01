module

/- Adapted from ProperPlex/Assembly/Loss.lean of the library ProperPlex. -/

public import Splitting.Port.Assembly.Scale

/-! # Absorption of all tails after the class count -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K L η : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem Classes.count_tail
    (s : Classes A D p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) :
    (s.centers.card : ℝ) ≤ Real.exp (tailCost α r) := by
  apply s.count.trans
  rw [Real.exp_le_exp]
  have he := mul_le_mul_of_nonneg_right (tailOrder_C hr) (sq_nonneg (r : ℝ))
  linarith only [he, tailCost_large hs ha hr, show 0 ≤ (r : ℝ) ^ 3 by positivity]

theorem total_loss {T R H : ℝ} (hT : 1 ≤ T) (hr : R ≤ T)
    (hH : H ≤ Real.exp T) :
    H * Real.exp (-5 * T) + Real.exp (-6 * T) ≤ Real.exp (-R) := by
  have he : 2 ≤ Real.exp T := by linarith only [hT, Real.add_one_le_exp T]
  calc
    _ ≤ Real.exp T * Real.exp (-5 * T) + Real.exp (-4 * T) :=
      add_le_add (mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr (by linarith only [hT]))
    _ = 2 * Real.exp (-4 * T) := by
      rw [← Real.exp_add, show T + -5 * T = -4 * T by ring, two_mul]
    _ ≤ Real.exp T * Real.exp (-4 * T) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hT, hr]

theorem Classes.loss
    (s : Classes A D p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r)
    (hL : cost L + 100 ≤ (r : ℝ)) {Z : ℝ} (hz : 0 ≤ Z) :
    s.centers.card * (Real.exp (-5 * tailCost α r) * Z) + Real.exp (-6 * tailCost α r) * Z ≤
      gain L / 4 * Z := by
  have he := total_loss (tailCost_one hs ha hr)
    (by linarith only [tailCost_linear hs ha hr, Nat.cast_nonneg (α := ℝ) r] :
      (r : ℝ) ≤ tailCost α r) (s.count_tail hs ha hr)
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (he.trans (gain_quarter hL)) hz

end ProperPlex.Fourier

end
