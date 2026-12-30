module

public import Decomp.Count.Peel

@[expose] public section

/-!
# The numbers of the count

`prof u = (u / 2) (log u - 2)`. Its increment from `u - 2` to `u` is `log u - 1` up to `2 / u`, by convexity (`prof_step_le`, `le_prof_step`).
-/

namespace Decomp.Count

open Finset Filter Topology

noncomputable section

/-- The main term, divided by the number of vertices. -/
def prof (u : ℝ) : ℝ := u / 2 * (Real.log u - 2)

lemma prof_step {v : ℝ} (hv : 0 < v) : prof (v + 2) - prof v = Real.log (v + 2) - 2 + v / 2 * Real.log ((v + 2) / v) := by
  unfold prof
  rw [Real.log_div (by linarith) hv.ne']
  ring

lemma prof_step_le {v : ℝ} (hv : 0 < v) : prof (v + 2) - prof v ≤ Real.log (v + 2) - 1 := by
  rw [prof_step hv]
  have h := Real.log_le_sub_one_of_pos (show 0 < (v + 2) / v by positivity)
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ v / 2 by positivity)
  have e : v / 2 * ((v + 2) / v - 1) = 1 := by field_simp; ring
  linarith

lemma le_prof_step {v : ℝ} (hv : 0 < v) : Real.log (v + 2) - 1 - 2 / (v + 2) ≤ prof (v + 2) - prof v := by
  rw [prof_step hv]
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < (v + 2) / v by positivity)
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ v / 2 by positivity)
  have e : v / 2 * (1 - ((v + 2) / v)⁻¹) = 1 - 2 / (v + 2) := by field_simp; ring
  linarith

/-- The main term does not change much when a small part of the degree is lost. -/
lemma prof_loss {u v : ℝ} (hv : 0 < v) (huv : v ≤ u) : prof u - prof v ≤ (u - v) / 2 * Real.log u := by
  have hu : 0 < u := hv.trans_le huv
  have h := Real.log_le_sub_one_of_pos (show 0 < u / v by positivity)
  rw [Real.log_div hu.ne' hv.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ v / 2 by positivity)
  have e : v / 2 * (u / v - 1) = (u - v) / 2 := by field_simp
  unfold prof
  nlinarith

/-- The sum over the steps. -/
lemma lowSum_ge {N q r k : ℕ} {ε Λ : ℝ} (hq : 0 < q) (hΛ : ∀ i < k, Real.log (2 * q + 2 * (i + 1) + 2 * r : ℕ) ≤ Λ) :
    N * (prof (2 * q + 2 * k) - prof (2 * q)) - k * (ε * N + Λ) ≤ lowSum N q r ε k := by
  induction k with
  | zero => simp [lowSum]
  | succ k ih =>
    have h1 := ih fun i hi => hΛ i (by omega)
    have h2 := hΛ k (by omega)
    have q0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h3 := prof_step_le (v := 2 * (q : ℝ) + 2 * k) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) N)
    have e : ((2 * q + 2 * (k + 1) : ℕ) : ℝ) = 2 * (q : ℝ) + 2 * k + 2 := by push_cast; ring
    have e' : 2 * (q : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) = 2 * (q : ℝ) + 2 * k + 2 := by push_cast; ring
    have h5 : lowSum N q r ε (k + 1) = lowSum N q r ε k + (N * (Real.log (2 * q + 2 * (k + 1) : ℕ) - 1 - ε) - Real.log (2 * q + 2 * (k + 1) + 2 * r : ℕ)) :=
      sum_range_succ _ _
    rw [h5, e, e']
    push_cast at h2 ⊢
    linarith

/-- For large degrees the lost part of the degree and the orders of the cycles do not count. -/
lemma small_terms {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ d₀ : ℕ, ∀ d ≥ d₀, 1 ≤ d ∧ 11 * (d : ℝ) ^ (1 - c) * Real.log d ≤ ε * d ∧ Real.log d ≤ ε * d := by
  have t : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop, Real.log d ≤ η * (d : ℝ) ^ x := fun x hx η hη => by
    have h := ((isLittleO_log_rpow_atTop hx).bound hη).natCast_atTop
    filter_upwards [h] with d hd
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) x)] at hd
    exact (le_abs_self _).trans hd
  obtain ⟨d₀, h⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((t c hc (ε / 11) (by positivity)).and (t 1 one_pos ε hε)))
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h d hd
  rw [Real.rpow_one] at h3
  refine ⟨h1, ?_, h3⟩
  have p : (0 : ℝ) < d := by exact_mod_cast h1
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 11 * (d : ℝ) ^ (1 - c) by positivity)
  have e : (d : ℝ) ^ (1 - c) * (d : ℝ) ^ c = d := by rw [← Real.rpow_add p, sub_add_cancel, Real.rpow_one]
  refine h4.trans (le_of_eq ?_)
  calc 11 * (d : ℝ) ^ (1 - c) * (ε / 11 * (d : ℝ) ^ c) = ε * ((d : ℝ) ^ (1 - c) * (d : ℝ) ^ c) := by ring
    _ = _ := by rw [e]

end

end Decomp.Count
