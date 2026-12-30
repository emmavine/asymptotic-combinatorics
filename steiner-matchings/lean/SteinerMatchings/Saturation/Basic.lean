module

public import SteinerMatchings.Directions.Charge

@[expose] public section

/-! Coordinates, phases and the pointwise stationary equation. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}

theorem phase_unit (v : Vec (Fin n)) (x : Fin n) : ‖phase v x‖ = 1 := by
  unfold Directions.phase
  split_ifs with h
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

theorem recompose (v : Vec (Fin n)) (x : Fin n) :
    (amplitude v x : ℂ) * phase v x = Directions.scaled v x := by
  unfold Directions.phase Directions.amplitude
  split_ifs with h
  · simp [h]
  · have hh : (‖Directions.scaled v x‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    exact mul_div_cancel₀ _ hh

theorem amplitude_nonneg (v : Vec (Fin n)) (x : Fin n) : 0 ≤ amplitude v x := norm_nonneg _

theorem amplitude_eq (v : Vec (Fin n)) (x : Fin n) :
    amplitude v x = √(n : ℝ) * ‖v x‖ := by
  rw [Directions.amplitude, Directions.scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem sum_amplitude_sq (hv : energy v = 1) :
    ∑ x, amplitude v x ^ 2 = (n : ℝ) := by
  simp only [amplitude_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_sum]
  change (n : ℝ) * energy v = _
  rw [hv, mul_one]

theorem sum_scaled_zero (hv : Laws.linear v = 0) : ∑ x, Directions.scaled v x = 0 := by
  by_cases hn : 0 < n
  · rw [Laws.linear, ← sum_div, div_eq_zero_iff] at hv
    simp only [Directions.scaled, ← mul_sum, hv.resolve_right (root_ne hn), mul_zero]
  · have he : n = 0 := by omega
    subst n
    simp

theorem phase_distance (v : Vec (Fin n)) (x : Fin n) :
    ‖phase v x - Directions.scaled v x‖ = |amplitude v x - 1| := by
  rw [← recompose, ← one_sub_mul, norm_mul, phase_unit, mul_one, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

def spike (x : Fin n) (y : Fin n) : ℂ :=
  if y = x then (√(n : ℝ) : ℂ) else 0

theorem spike_herm (x : Fin n) (v : Vec (Fin n)) :
    herm v (spike x) = conj (Directions.scaled v x) := by
  simp [herm, spike, Directions.scaled, mul_ite, mul_comm]

theorem spike_evaluation {w : Table (r + 1) n} (hn : 0 < n) (x : Fin n) (v : Vec (Fin n)) :
    atPlace w 0 (spike x) v = Laws.form (fun y => w (Laws.cons x y)) v := by
  rw [cons_eval, Laws.sum_cons, Laws.form, Laws.evaluate, sum_eq_single x]
  · apply sum_congr rfl
    intro y _
    have hs := root_ne hn
    simp only [coefficient, cons_zero, cons_succ, spike, if_true, Complex.ofReal_mul, Complex.ofReal_pow, pow_succ]
    field_simp
  · intro j _ hj
    simp [spike, hj]
  · simp

theorem peak_amplitude (hd : 4 ≤ d) (hn : 0 < n) (hw : Laws.Balanced w)
    (hv : Peak w ε v) (x : Fin n) : value w v * amplitude v x ≤ 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  have he := hv.stationary 0 (spike x)
  rw [spike_evaluation hn, spike_herm] at he
  have hh := (hw.tail x).form_bound hn (by omega) v
  rw [he, unit_norm hv.unit, one_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj] at hh
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (amplitude_nonneg v x)).trans hh

theorem peak_value (hd : 3 ≤ d) (hn : 0 < n) (hw : Laws.Balanced w)
    (hv : Peak w ε v) : value w v ≤ 1 := by
  have he := hw.form_bound hn hd v
  rw [unit_norm hv.unit, one_pow] at he
  exact (Complex.re_le_norm _).trans he

theorem peak_two (hd : 4 ≤ d) (hn : 0 < n) (hw : Laws.Balanced w)
    (hv : Peak w (1/4) v) (x : Fin n) : amplitude v x ≤ 2 := by
  nlinarith [peak_amplitude hd hn hw hv x, mul_le_mul_of_nonneg_right hv.high (amplitude_nonneg v x)]

end

end SteinerMatchings.Saturation
