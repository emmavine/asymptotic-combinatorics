module

/- Adapted from ProperPlex/Ratios/Expense.lean of the library ProperPlex. -/

public import Splitting.Port.Ratios.Gram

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

theorem mixed_small {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    8 * mixedError s t ≤ 32 * s * t^3 := by
  have hu := hs.trans ht
  have h1 : s^4 ≤ s*t^3 := by rw [pow_succ']; gcongr
  have h2 : s^3*t ≤ s*t^3 := by
    calc
      _ = s*s^2*t := by ring
      _ ≤ s*t^2*t := by gcongr
      _ = _ := by ring
  have h3 : s^2*t^2 ≤ s*t^3 := by
    calc
      _ = s*s*t^2 := by ring
      _ ≤ s*t*t^2 := by gcongr
      _ = _ := by ring
  unfold mixedError
  linarith only [h1,h2,h3]

theorem Rounded.env (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (e : E) :
    envelope A z e ≤ 96*width n r := by
  have he := h.step_pos
  exact (envelope_max ht (by positivity) hz.bound e).trans
    (by linarith only [h.half_width,h.width_pos])

theorem Rounded.expense (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (hx : sizeOne x ≤ (r : ℝ)/n) (hm : (m : ℝ) ≤ r)
    (hV : Fintype.card V ≤ 3*n) (hg : Geometry A n ρ q w) (D : Finset E) :
    Central.expense A D z (96*width n r) ≤ step n * (radius n r ^ 3 / 64) := by
  have hw := h.width_pos
  apply (sum_le_sum fun e _ => mixed_small (envelope_nonneg A z e) (hz.env h hg.three e)).trans
  rw [← sum_mul,← mul_sum]
  apply le_trans _ h.fourth_budget
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hz.mass h hx hm hV hg D) (by norm_num)) (by positivity)

end

end ProperPlex.Central
