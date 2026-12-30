module

public import PositivePermanents.Rates.Bounds

@[expose] public section

/-! Both disappearance thresholds and the two finite scaling windows. -/

namespace PositivePermanents.Rates

open Filter Topology

noncomputable section

variable {δ : ℕ → ℝ} {c : ℝ}

theorem negative_exp_iff (f : ℕ → ℝ) :
    Tendsto (fun n => Real.exp (-f n)) atTop (𝓝 0) ↔ Tendsto f atTop atTop := by
  rw [Real.tendsto_exp_comp_nhds_zero,tendsto_neg_atBot_iff]

theorem unscaled_limit (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1) :
    Tendsto (fun n : ℕ => Real.exp (-(n*δ n)) - (1-δ n)^n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat (27:ℝ))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (unscaled_error hn (h n).1 (h n).2).1
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (unscaled_error hn (h n).1 (h n).2).2

theorem weighted_limit (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1)
    (hx : Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop atTop) :
    Tendsto (fun n : ℕ => Real.exp (-(n*δ n-Real.log n)) - n*(1-δ n)^n)
      atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => 1+(n:ℝ)*δ n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hx
  refine squeeze_zero' ?_ ?_ (hh.const_div_atTop 27)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (weighted_error hn (h n).1 (h n).2).1
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (weighted_error hn (h n).1 (h n).2).2

theorem disappear (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1) :
    Tendsto (fun n : ℕ => (1-δ n)^n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop atTop := by
  rw [← negative_exp_iff]
  constructor
  · intro hp
    simpa only [sub_add_cancel,zero_add] using (unscaled_limit h).add hp
  intro he
  simpa only [sub_sub_cancel,sub_zero] using he.sub (unscaled_limit h)

theorem threshold (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-δ n)^n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (n:ℝ)*δ n - Real.log n) atTop atTop := by
  rw [← negative_exp_iff]
  have hp (n : ℕ) : 0 ≤ (1-δ n)^n := pow_nonneg (sub_nonneg.mpr (h n).2) _
  constructor
  · intro hn
    have hu : Tendsto (fun n : ℕ => (1-δ n)^n) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall hp) ?_ hn
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n h'
      exact le_mul_of_one_le_left (hp n) (by exact_mod_cast h')
    have he := weighted_limit h ((disappear h).mp hu)
    simpa only [sub_add_cancel,zero_add] using he.add hn
  intro he
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (hp n)) ?_ he
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact sub_nonneg.mp (weighted_error hn (h n).1 (h n).2).1

theorem critical (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1)
    (hc : Tendsto (fun n : ℕ => (n:ℝ)*δ n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-δ n)^n) atTop (𝓝 (Real.exp (-c))) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop atTop := by
    simpa only [add_sub_cancel] using hl.atTop_add hc
  simpa only [sub_sub_cancel,sub_zero] using hc.neg.rexp.sub (weighted_limit h hx)

theorem low (h : ∀ n, 0 ≤ δ n ∧ δ n ≤ 1)
    (hc : Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (1-δ n)^n) atTop (𝓝 (Real.exp (-c))) := by
  simpa only [sub_sub_cancel,sub_zero] using hc.neg.rexp.sub (unscaled_limit h)

theorem scalar_rates : ScalarRates :=
  fun _ h => ⟨threshold h,disappear h,fun _ => ⟨critical h,low h⟩⟩

end

end PositivePermanents.Rates
