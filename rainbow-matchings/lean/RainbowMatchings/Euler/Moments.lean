module

public import RainbowMatchings.Euler.Shift
public import RainbowMatchings.Multiplier.Majorants

@[expose] public section

/-! Comparing the shifted moments of the truncated sum and the exponential. -/

namespace RainbowMatchings.Euler

open Finset
open scoped BigOperators Classical

noncomputable section

variable {h L : ℕ} {C R : ℝ} {f w : ℕ → ℝ}

open Equation

def measured (L : ℕ) (f : ℕ → ℝ) (r s : ℕ) : ℝ :=
  moment L f (fun j => ((j:ℝ)+s)^r)

def probe (r s j : ℕ) : ℝ := ((j:ℝ)+s+1)^r

lemma probe_bound (r s : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ j, |probe r s j| ≤ W * (2:ℝ)^j := by
  obtain ⟨W, hW, hv⟩ := OrderPoly.majorant ((Polynomial.X + Polynomial.C (s:ℝ) + 1)^r)
  exact ⟨W, hW, fun j => by simpa [probe] using hv j⟩

lemma probe_left (L : ℕ) (f : ℕ → ℝ) (r s : ℕ) :
    moment L f (fun j => (j:ℝ)*probe r s (j-1)) =
      measured L f (r+1) s - (s:ℝ)*measured L f r s := by
  simp only [measured, moment, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases j with
  | zero => simp [pow_succ]; ring
  | succ j =>
    simp only [probe, Nat.succ_sub_one, Nat.cast_succ, pow_succ _ r]
    ring

lemma probe_right (L : ℕ) (f : ℕ → ℝ) (r s i : ℕ) :
    moment L f (fun j => probe r s (j+i)) = measured L f r (s+i+1) := by
  unfold measured moment
  refine sum_congr rfl fun j _ => ?_
  simp only [probe, Nat.cast_add, Nat.cast_one]
  ring

lemma probe_test (h L : ℕ) (w f : ℕ → ℝ) (r s : ℕ) :
    test h L w f (probe r s) =
      measured L f (r+1) s - shift h w (measured L f r) s := by
  rw [test_eq, probe_left, shift, sub_add_eq_sub_sub]
  simp only [probe_right]

lemma shift_error (d : Orders.Data h L C R f w) (F H T : ℕ → ℝ) (s : ℕ)
    (ht : ∀ t, |F t - H t| ≤ T t * R) :
    |shift h w F s - shift h w H s| ≤
      ((s:ℝ) * T s + C * ∑ i ∈ range (4*h+2), T (s+i+1)) * R := by
  have hc : 0 ≤ C := zero_le_one.trans d.big
  rw [shift, shift, add_sub_add_comm, ← mul_sub, ← sum_sub_distrib, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht _) (by positivity)
  · rw [mul_sum, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul (d.bounded i (mem_range.mp hi)) (ht _) (abs_nonneg _) hc

/-- Each constant is independent of the window, the sequences and the error scale. -/
theorem compare (h : ℕ) (C : ℝ) (hc : 1 ≤ C) (r : ℕ) :
    ∀ s : ℕ, ∃ U : ℝ, 0 ≤ U ∧
      ∀ {L : ℕ} {R : ℝ} {f w : ℕ → ℝ}, Orders.Data h L C R f w →
        |measured L f r s - value h w r s 1| ≤ U * R := by
  have hc' : 0 ≤ C := zero_le_one.trans hc
  induction r with
  | zero =>
    intro s
    refine ⟨valueCost h C, valueCost_nonneg h hc', ?_⟩
    intro L R f w d
    simpa only [measured, pow_zero, value_zero, one_pow, one_mul, B] using at_one d
  | succ r ih =>
    choose T hT ht using ih
    intro s
    obtain ⟨W, hW, hprobe⟩ := probe_bound r s
    have hm := errorCost_nonneg h hc'
    have hsum : 0 ≤ ∑ i ∈ range (4*h+2), T (s+i+1) :=
      sum_nonneg fun i _ => hT _
    have hs := hT s
    refine ⟨2 * errorCost h C * W +
      ((s:ℝ) * T s + C * ∑ i ∈ range (4*h+2), T (s+i+1)), by positivity, ?_⟩
    intro L R f w d
    have hh := test_bound d (probe r s) hW hprobe
    rw [probe_test] at hh
    rw [value_next, add_mul]
    exact (abs_sub_le _ (shift h w (measured L f r) s) _).trans
      (add_le_add hh (shift_error d _ _ T s (fun t => ht t d)))

theorem moment_error (h : ℕ) (C : ℝ) (hc : 1 ≤ C) (r : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {L : ℕ} {R : ℝ} {f w : ℕ → ℝ}, Orders.Data h L C R f w →
      |moment L f (fun j => (j:ℝ)^r) - (euler^[r]) (profile h w) 1| ≤ U * R := by
  obtain ⟨U, hU, hu⟩ := compare h C hc r 0
  refine ⟨U, hU, ?_⟩
  intro L R f w d
  rw [profile_iterate h d.zero]
  simpa only [measured, Nat.cast_zero, add_zero] using hu d

end

end RainbowMatchings.Euler
