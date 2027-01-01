module

public import DesignCount.Identify

@[expose] public section

/-!
# The size of the corrections

The constant of the normal form is holomorphic in the scale on a disc whose radius does not depend on
the number of points. Cauchy's estimate gives the correction of order `j` up to a constant factor,
without logarithms (`correction_size`).
-/

namespace DesignCount

open Metric Set Filter Topology

noncomputable section

/-- A disc which works for every number of points and every density. -/
theorem uniform_disc {t q k : ℕ} (htq : t < q) (hk : 1 ≤ k) : ∃ Z : ℝ, 0 < Z ∧
    ∀ n ≥ 4 * q, ∀ p : ℝ, 0 < p → p < 1 → DifferentiableOn ℂ (logConst t q n k p) (ball 0 Z) ∧
      ∀ z ∈ ball (0 : ℂ) Z, (logConst t q n k p z).re ≤ n.choose t * (q.choose t + 2) := by
  obtain ⟨x, f₁, f₂, f₃, f₄, f₅, hx1, f₆⟩ := ((eventually_ge_atTop (16 * k * (inverseConst t q t *
      (4 * (q.choose t : ℝ) ^ 2)) + 1)).and ((eventually_ge_atTop (rateConst t q k)).and
    ((eventually_ge_atTop
      (2 * (1 + 0) * (64 * (k : ℝ) ^ 2 * inverseConst t q t * (q.choose t : ℝ) ^ 2) + 1)).and
    ((eventually_ge_atTop (4 * (q.choose t : ℝ) + 4 * period' t q + 2)).and
    ((eventually_ge_atTop (4 * (q.choose t : ℝ) ^ 2)).and ((eventually_ge_atTop 1).and
    (eventually_ge_atTop (spreadBound t q)))))))).exists
  have hx0 : 0 < x := by linarith
  have hx8 : 0 < x ^ 8 := by positivity
  have hZ0 : 0 < 2 / x ^ 8 := by positivity
  have hZx : 2 / x ^ 8 * x ^ 8 ≤ 2 := by rw [div_mul_cancel₀ _ hx8.ne']
  obtain ⟨s₁, s₂, s₃, s₄, -, -, s₇⟩ :=
    sizes_of_large htq hZ0 hx1 hZx hk le_rfl f₁ f₂ f₃ f₄ f₆
  have hsz : sizeR t q (2 / x ^ 8) x ≤ 1 :=
    (sizeR_le hZ0 hx1 hZx).trans (by rw [div_le_one hx0]; exact f₅)
  exact ⟨2 / x ^ 8, hZ0, fun n hn p h₀ h₁ =>
    logConst_disc h₀ h₁ htq hn hk hZ0 hx0 s₁ s₂ s₃ (by linarith) s₇ hsz⟩

/-- One term of a Taylor series. -/
theorem taylor_term {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (h₀ : F 0 = 0) (hre : ∀ z ∈ ball (0 : ℂ) R, (F z).re ≤ M)
    (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R / 4) :
    ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 * z ^ m‖ ≤ 8 * M * (2 * ‖z‖ / R) ^ m := by
  have h₁ := taylor_bound hR hM hF h₀ hre m hz
  have h₂ := taylor_bound hR hM hF h₀ hre (m + 1) hz
  rw [Finset.sum_range_succ] at h₂
  set y := 2 * ‖z‖ / R with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hR]; linarith
  have h₃ : y ^ (m + 1) ≤ y ^ m := pow_le_pow_of_le_one hy0 hy1 (by omega)
  have h₄ : 4 * M * y ^ (m + 1) ≤ 4 * M * y ^ m := by gcongr
  set S := ∑ j ∈ Finset.range m, (j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0 * z ^ j
  set a := (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 * z ^ m
  have e : a = (F z - S) - (F z - (S + a)) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **The size of the corrections.** -/
theorem correction_size : CorrectionBound := by
  intro t q ht htq α hα hα' j hj
  set k := 8 * (2 * j + 1) with hk
  obtain ⟨Z, hZ, H⟩ := uniform_disc htq (show 1 ≤ k by omega)
  set b : ℝ := (q.choose t : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((power_tendsto hα).eventually_ge_atTop (32 / Z ^ 2))
  refine ⟨8 * (b + 2) * (8 / Z ^ 2) ^ j, max n₀ (4 * q + 1), fun n hn lam h₀ h₁ => ?_⟩
  have hn1 : 4 * q + 1 ≤ n := (le_max_right _ _).trans hn
  have hbig := hn₀ n ((le_max_left _ _).trans hn)
  obtain ⟨hl, hl'⟩ := index_range (by omega) h₀ h₁
  obtain ⟨hp₀, hp₁⟩ := density_range hl hl'
  obtain ⟨-, -, -, hs⟩ := scaleOf_facts htq (by omega) hl hl' h₀ h₁
  obtain ⟨m₁, -, hz, m₃⟩ := scale_margin htq (by omega) h₀ h₁
  set z := scaleOf t q n lam with hzdef
  set μ := margin t q n lam with hμ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hμ0 : 0 < μ := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 α) m₁
  obtain ⟨hd, hre⟩ := H n (by omega) _ hp₀ hp₁
  have hN : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hzsq : z ^ 2 ≤ 2 / μ := by rw [le_div_iff₀ hμ0]; exact m₃
  have hz4 : z ≤ Z / 4 := by
    refine (pow_le_pow_iff_left₀ hz.le (by positivity) two_ne_zero).mp (hzsq.trans ?_)
    rw [div_le_iff₀ hμ0]
    have h₂ : 32 / Z ^ 2 ≤ μ := hbig.trans m₁
    rw [div_le_iff₀ (by positivity)] at h₂
    linarith
  have hnz : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz.le]
  have key := taylor_term hZ (show (0 : ℝ) < n.choose t * (b + 2) by positivity) hd
    (logConst_zero hp₀.le hp₁.le) hre (2 * j) (z := z) (by rw [hnz]; exact hz4)
  rw [hnz] at key
  rw [correction, ← coef_formal (k := k) htq (by omega) hl hl' hz hs (M := 2 * j) (by omega) le_rfl]
  refine (Complex.abs_re_le_norm _).trans (key.trans ?_)
  have h₃ : (2 * z / Z) ^ (2 * j) ≤ (8 / Z ^ 2) ^ j / μ ^ j := by
    rw [pow_mul, ← div_pow]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ j
    calc (2 * z / Z) ^ 2 = 4 / Z ^ 2 * z ^ 2 := by ring
      _ ≤ 4 / Z ^ 2 * (2 / μ) := by gcongr
      _ = _ := by ring
  calc 8 * (n.choose t * (b + 2)) * (2 * z / Z) ^ (2 * j)
      ≤ 8 * (n.choose t * (b + 2)) * ((8 / Z ^ 2) ^ j / μ ^ j) := by gcongr
    _ = 8 * (b + 2) * (8 / Z ^ 2) ^ j * n.choose t / μ ^ j := by ring

end

end DesignCount
