module

public import BlockLaws.Damping.Statement
public import BlockLaws.Model.Stitch
public import BlockLaws.High.Separation

@[expose] public section

/-!
# Small block frequencies

A uniform quarter-unit error reduces the problem to the last margin.
The lower bound for large margins remains valid even when the perturbed
angle crosses the endpoint of the principal interval.
-/

namespace BlockLaws.Damping

open Finset Transform Model Real

noncomputable section

variable {n D i j k : ℕ} {ι : Type} [Fintype ι]

theorem margin_loss {x y : ℝ} (h : 1 ≤ |y|) (hπ : |y| ≤ π) (he : |x - y| ≤ 1 / 4) :
    1 / 32 ≤ 1 - cos x := by
  have hh : 1 / 4 ≤ |sin (y/2)| :=
    (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 4)).trans
      ((div_le_div_of_nonneg_left (abs_nonneg _) pi_pos pi_le_four).trans
        (High.half_sin_lower rfl hπ))
  have hd : |sin (x/2) - sin (y/2)| ≤ 1/8 := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hx : 1/8 ≤ |sin (x/2)| := by
    have ha := abs_abs_sub_abs_le_abs_sub (sin (x/2)) (sin (y/2))
    linarith [(abs_le.mp (ha.trans hd)).1]
  rw [High.half_loss]
  nlinarith [pow_le_pow_left₀ (by norm_num) hx 2]

theorem phase_split (F : Fin n → Colour k → ι → ℝ) (t : ι → ℝ)
    (v : Fin k → ℝ) (hπ : ∀ c, |v c| ≤ π)
    (he : ∀ z c, |t ⬝ᵥ F z (some c) - t ⬝ᵥ F z none - v c| ≤ 1/4) :
    (∀ z c d, |t ⬝ᵥ F z c - t ⬝ᵥ F z d| ≤ 3) ∨ ∃ c, (n:ℝ)/32 ≤ contrast F t c := by
  by_cases hs : ∀ c, |v c| ≤ 1
  · left
    have hd (z : Fin n) (c : Colour k) : |t ⬝ᵥ F z c - t ⬝ᵥ F z none| ≤ 5/4 := by
      cases c with
      | none => norm_num
      | some c =>
        have ha := abs_add_le (t ⬝ᵥ F z (some c) - t ⬝ᵥ F z none - v c) (v c)
        rw [sub_add_cancel] at ha
        linarith [he z c, hs c]
    intro z c d
    rw [← sub_sub_sub_cancel_right (t ⬝ᵥ F z c) (t ⬝ᵥ F z d) (t ⬝ᵥ F z none)]
    exact (abs_sub _ _).trans ((add_le_add (hd z c) (hd z d)).trans (by norm_num))
  · right
    push Not at hs
    obtain ⟨c,hc⟩ := hs
    refine ⟨c, ?_⟩
    have ha := sum_le_sum (s := univ) (fun z _ => margin_loss hc.le (hπ c) (he z c))
    refine le_trans ?_ ha
    simp [div_eq_mul_inv]

variable {U : Slices n D i j} {C H : ℝ}

theorem obs_error (r : Colour k → ℝ) (v : Coord D i j k → ℝ)
    (hU : ∀ z, ∑ e, |U z e| ≤ C * sqrt n * H)
    (hv : ∀ b, |v (.inl b)| ≤ 1 / (4 * C * sqrt n * H))
    (z : Fin n) (c : Fin k) :
    |v ⬝ᵥ observation U r z (some c) - v ⬝ᵥ observation U r z none - v (.inr c)| ≤ 1/4 := by
  rw [obs_diff,add_sub_cancel_left]
  let R := C * sqrt n * H
  have hr : 0 ≤ R := (sum_nonneg (fun e _ => abs_nonneg (U z e))).trans (hU z)
  have he (e : Pair D i j) : |strand v c e| ≤ 1 / (4 * R) := by
    unfold strand R
    rw [show (4:ℝ) * (C * sqrt n * H) = 4*C*sqrt n*H by ring]
    exact hv _
  calc
    _ ≤ ∑ e, 1 / (4*R) * |U z e| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro e _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he e) (abs_nonneg _)
    _ ≤ 1 / (4*R) * R := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hU z) (by positivity)
    _ ≤ 1/4 := by
      rcases hr.eq_or_lt with hz | hp
      · rw [← hz]
        norm_num
      · exact le_of_eq (by field_simp)

theorem low_blocks (r : Colour k → ℝ) (v : Coord D i j k → ℝ)
    (hU : ∀ z, ∑ e, |U z e| ≤ C * sqrt n * H)
    (hv : ∀ b, |v (.inl b)| ≤ 1 / (4 * C * sqrt n * H))
    (hπ : ∀ c, |v (.inr c)| ≤ π) :
    (∀ z c d, |v ⬝ᵥ observation U r z c - v ⬝ᵥ observation U r z d| ≤ 3) ∨
      ∃ c, (n:ℝ)/32 ≤ contrast (observation U r) v c :=
  phase_split (observation U r) v (fun c => v (.inr c)) hπ (obs_error r v hU hv)

theorem low_margin (n : ℕ) (r : Colour k → ℝ) (v : Fin k → ℝ)
    (hπ : ∀ c, |v c| ≤ π) :
    (∀ z c d, |v ⬝ᵥ marginObs n r z c - v ⬝ᵥ marginObs n r z d| ≤ 3) ∨
      ∃ c, (n:ℝ)/32 ≤ contrast (marginObs n r) v c := by
  apply phase_split (marginObs n r) v v hπ
  intro z c
  rw [margin_diff,sub_self,abs_zero]
  norm_num

end
end BlockLaws.Damping
