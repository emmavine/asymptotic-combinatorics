module

public import DesignCount.Identify

@[expose] public section

/-!
# The number of designs to any polynomial precision

The constant of the normal form is replaced by its Taylor polynomial of degree `2 J + 1`. The odd
coefficients vanish and the even ones are the corrections of the statement. This proves `MainTheorem`.
-/

namespace DesignCount

open Filter Topology

noncomputable section

variable {t q n k lam : ℕ}

/-- The Taylor polynomial of the constant in terms of the corrections. -/
theorem taylor_corrections (htq : t < q) (hn : 4 * q ≤ n) (hl : 0 < lam)
    (hl' : lam < topIndex t q n) {z : ℝ} (hz0 : 0 < z)
    (hz : z ^ 2 * (variance t q n lam * topIndex t q n) = 1) {J : ℕ} (hk : 8 * (2 * J + 1) ≤ k) :
    (∑ j ∈ Finset.range (2 * (J + 1)), coefC t q n k (density t q n lam) j * (z : ℂ) ^ j).re =
      ∑ j ∈ Finset.Icc 1 J, correction t q n lam j := by
  obtain ⟨h₀, h₁⟩ := density_range hl hl'
  have hodd : ∀ j, coefC t q n k (density t q n lam) (2 * j + 1) = 0 := fun j => by
    rw [coefC, logConst_odd ⟨j, rfl⟩, mul_zero]
  have hzero : coefC t q n k (density t q n lam) 0 = 0 := by
    rw [coefC, iteratedDeriv_zero, logConst_zero h₀.le h₁.le, mul_zero]
  have hsum : ∀ m, ∑ j ∈ Finset.range (2 * m), coefC t q n k (density t q n lam) j * (z : ℂ) ^ j =
      ∑ j ∈ Finset.range m, coefC t q n k (density t q n lam) (2 * j) * (z : ℂ) ^ (2 * j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        hodd, zero_mul, add_zero, Finset.sum_range_succ]
  rw [hsum, Complex.re_sum]
  symm
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (Finset.sum_subset
    (s₁ := Finset.Icc 1 J) (fun j hj => ?_) fun j hj hj' => ?_)
  · have hj' := Finset.mem_Icc.mp hj
    rw [correction, ← coef_formal htq hn hl hl' hz0 hz hk (show 2 * j ≤ 2 * J by omega)]
  · have := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · have h₂ := Finset.mem_range.mp hj
    have h₃ : j = 0 := by
      by_contra h
      exact hj' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    subst h₃
    rw [Nat.mul_zero, hzero]; simp

/-- **The number of simple designs to any polynomial precision.** -/
theorem main_result : MainTheorem := by
  intro t q ht htq α hα hα' P hP J hJ
  have hJ1 : 1 ≤ J := by
    by_contra h
    have : J = 0 := by omega
    rw [this, Nat.cast_zero] at hJ
    have : 0 < (P + t) / α := by positivity
    linarith
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJα : P + t < α * J := by rw [div_lt_iff₀ hα] at hJ; linarith
  set β := α / (16 * (J + 1)) with hβdef
  have hβ : 0 < β := by positivity
  have hβJ : 16 * β * (J + 1) = α := by rw [hβdef]; field_simp
  have hαβ : 16 * β ≤ α := by nlinarith
  set γ := α - 16 * β with hγ
  have hγ0 : 0 < γ := by nlinarith
  have hγJ : P + t ≤ γ * (J + 1) := by rw [hγ, sub_mul, hβJ]; linarith
  obtain ⟨k₀, hk₀, H⟩ := count_normal htq hβ hαβ hP.le
  set k := max k₀ (8 * (2 * J + 1)) with hk
  obtain ⟨n₀, H⟩ := H k (le_max_left _ _)
  set b : ℝ := (q.choose t : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  set C₁ : ℝ := 4 * (b + 2) * 2 ^ (J + 1) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  obtain ⟨n₁, T⟩ := eventually_atTop.mp ((logConst_taylor htq (hk₀.trans (le_max_left _ _) :
    1 ≤ k) hβ).and (((power_tendsto hγ0).eventually_ge_atTop 8).and
      ((power_tendsto hP).eventually_ge_atTop (C₁ + 2))))
  refine ⟨2 * (C₁ + 2), max (max n₀ n₁) (4 * q + 2), fun n hn lam hdiv h₀ h₁ => ?_⟩
  have hn₀ : n₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₁ : n₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn2 : 4 * q + 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  obtain ⟨T, h8, hPbig⟩ := T n hn₁
  obtain ⟨hG, key⟩ := H n hn₀ lam hdiv h₀ h₁
  obtain ⟨hl, hl'⟩ := index_range (by omega) h₀ h₁
  obtain ⟨hp₀, hp₁⟩ := density_range hl hl'
  obtain ⟨hz, hz2, -, hs⟩ := scaleOf_facts htq (by omega) hl hl' h₀ h₁
  set z := scaleOf t q n lam with hzdef
  set x := (n : ℝ) ^ β with hx
  -- the relation between the scales
  have hsq : (z * x ^ 8) ^ 2 ≤ 2 * (n : ℝ) ^ (-γ) := by
    have h₂ : x ^ 16 = (n : ℝ) ^ (16 * β) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    calc (z * x ^ 8) ^ 2 = z ^ 2 * x ^ 16 := by ring
      _ ≤ 2 * (n : ℝ) ^ (-α) * (n : ℝ) ^ (16 * β) := by rw [h₂]; gcongr
      _ = 2 * (n : ℝ) ^ (-γ) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; rw [hγ]; ring
  have hhalf : z * x ^ 8 ≤ 1 / 2 := by
    have h₃ : (n : ℝ) ^ (-γ) ≤ 1 / 8 := by
      rw [Real.rpow_neg hn0.le, show (1 : ℝ) / 8 = 8⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h8
    have h₅ : (z * x ^ 8) ^ 2 ≤ (1 / 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp h₅
  have hnz : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz.le]
  have hT := T (density t q n lam) hp₀ hp₁ (2 * (J + 1)) z (by rw [hnz]; exact hhalf)
  rw [hnz] at hT
  set Y := (n : ℝ) ^ (-P) with hY
  have hY0 : 0 < Y := by positivity
  have hYsmall : (C₁ + 2) * Y ≤ 1 := by
    rw [hY, Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hPbig
  have htail : 4 * (n.choose t * (b + 2)) * (z * x ^ 8) ^ (2 * (J + 1)) ≤ C₁ * Y := by
    have h₂ : (z * x ^ 8) ^ (2 * (J + 1)) ≤ 2 ^ (J + 1) * (n : ℝ) ^ (-(γ * (J + 1))) := by
      rw [pow_mul]
      refine (pow_le_pow_left₀ (sq_nonneg _) hsq (J + 1)).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-γ)), ← Real.rpow_mul hn0.le]
      congr 2; push_cast; ring
    have h₃ : (n.choose t : ℝ) ≤ (n : ℝ) ^ (t : ℝ) := by
      rw [Real.rpow_natCast]; exact choose_le_pow_real n t
    calc _ ≤ 4 * ((n : ℝ) ^ (t : ℝ) * (b + 2)) *
          (2 ^ (J + 1) * (n : ℝ) ^ (-(γ * (J + 1)))) := by gcongr
      _ = C₁ * ((n : ℝ) ^ (t : ℝ) * (n : ℝ) ^ (-(γ * (J + 1)))) := by rw [hC₁]; ring
      _ = C₁ * (n : ℝ) ^ ((t : ℝ) + -(γ * (J + 1))) := by rw [Real.rpow_add hn0]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) hC₁0
          linarith
  set C := logConst t q n k (density t q n lam) z with hC
  have hcorr := taylor_corrections (k := k) htq (by omega) hl hl' hz hs (J := J) (le_max_right _ _)
  set Γ := ∑ j ∈ Finset.Icc 1 J, correction t q n lam j with hΓ
  have hCre : |C.re - Γ| ≤ C₁ * Y := by
    rw [← hcorr, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hT.trans htail)
  have hQ0 : 0 ≤ (count t q n lam : ℝ) / gaussFactor t q n lam := by positivity
  have hYhalf : Y ≤ 1 / 2 := by nlinarith
  obtain ⟨hpos, hlog⟩ := log_close hQ0 hY0.le hYhalf key
  set Q := (count t q n lam : ℝ) / gaussFactor t q n lam with hQ
  have hdiff : |Real.log Q - Γ| ≤ (C₁ + 2) * Y := by
    have e : Real.log Q - Γ = (Real.log Q - C.re) + (C.re - Γ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hfin : (count t q n lam : ℝ) / (gaussFactor t q n lam * Real.exp Γ) =
      Real.exp (Real.log Q - Γ) := by
    rw [Real.exp_sub, Real.exp_log hpos, hQ, div_div]
  rw [hfin]
  refine (Real.abs_exp_sub_one_le (hdiff.trans hYsmall)).trans ?_
  calc 2 * |Real.log Q - Γ| ≤ 2 * ((C₁ + 2) * Y) := by gcongr
    _ = _ := by ring

end

end DesignCount
