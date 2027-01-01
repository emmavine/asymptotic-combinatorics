module

public import Mathlib

@[expose] public section

/-!
# Taylor series of analytic functions at the origin

The Taylor series `tay f` is multiplicative. A function which is `O(z^(m+1))` along some points
which tend to `0` has no Taylor coefficients up to order `m` (`tay_vanish`). This gives the
coefficients of an exponential and of a logarithm by the formal series (`tay_exp`, `tay_log`).
-/

namespace DesignCount

open Filter Topology Finset

noncomputable section

/-- The Taylor series at the origin. -/
def tay (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0

theorem coeff_tay (f : ℂ → ℂ) (m : ℕ) :
    PowerSeries.coeff m (tay f) = (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 := by simp [tay]

variable {f g : ℂ → ℂ}

theorem tay_congr (h : f =ᶠ[𝓝 0] g) : tay f = tay g := by
  ext m; rw [coeff_tay, coeff_tay, h.iteratedDeriv_eq]

theorem tay_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tay (fun z => f z + g z) = tay f + tay g := by
  ext m
  rw [map_add, coeff_tay, coeff_tay, coeff_tay, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,
    mul_add]

theorem tay_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tay (fun z => f z * g z) = tay f * tay g := by
  ext m
  have h := iteratedDeriv_mul (n := m) hf.contDiffAt hg.contDiffAt
  change iteratedDeriv m (fun z => f z * g z) 0 = _ at h
  rw [coeff_tay, h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [coeff_tay, coeff_tay, Nat.cast_choose ℂ hi']
  have h₁ : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h₂ : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h₃ : ((m - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (m - i).factorial_ne_zero
  field_simp

theorem tay_const (c : ℂ) : tay (fun _ => c) = PowerSeries.C c := by
  ext m
  rw [coeff_tay, PowerSeries.coeff_C]
  rcases m with _ | m
  · simp
  · rw [iteratedDeriv_const]; simp

theorem tay_pow (hf : AnalyticAt ℂ f 0) (k : ℕ) : tay (fun z => f z ^ k) = tay f ^ k := by
  induction k with
  | zero => simpa using tay_const 1
  | succ k ih =>
    simp only [pow_succ]
    rw [tay_mul (hf.fun_pow k) hf, ih]

theorem tay_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    tay (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, tay (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tay_const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [tay_add (h a (mem_insert_self _ _)) (Finset.analyticAt_fun_sum _ fun i hi =>
      h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem tay_id : tay (fun z => z) = PowerSeries.X := by
  ext m
  rw [coeff_tay, PowerSeries.coeff_X]
  rcases m with _ | _ | m
  · simp
  · simp [iteratedDeriv_one]
  · have h : iteratedDeriv (m + 1 + 1) (fun z : ℂ => z) 0 = 0 := by
      rw [iteratedDeriv_succ']
      have : deriv (fun z : ℂ => z) = fun _ => 1 := by funext z; simp
      rw [this, iteratedDeriv_const]; simp
    rw [h]; simp

/-- The coefficients of a polynomial. -/
theorem coeff_tay_poly (a : ℕ → ℂ) (m i : ℕ) :
    PowerSeries.coeff i (tay fun z => ∑ j ∈ range m, a j * z ^ j) = if i < m then a i else 0 := by
  have h : ∀ j ∈ range m, AnalyticAt ℂ (fun z : ℂ => a j * z ^ j) 0 := fun j _ => by fun_prop
  rw [tay_sum _ h, map_sum]
  have h₁ : ∀ j, PowerSeries.coeff i (tay fun z : ℂ => a j * z ^ j) = if i = j then a j else 0 := by
    intro j
    rw [tay_mul (f := fun _ => a j) (g := fun z => z ^ j) analyticAt_const (by fun_prop),
      tay_const, tay_pow (f := fun z => z) (by fun_prop), tay_id, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp only [h₁, Finset.sum_ite_eq, mem_range]

/-- **Vanishing of Taylor coefficients.** -/
theorem tay_vanish (hf : AnalyticAt ℂ f 0) {α : Type*} {l : Filter α} [l.NeBot] {φ : α → ℂ}
    (hφ : Tendsto φ l (𝓝 0)) (hφ0 : ∀ᶠ a in l, φ a ≠ 0) {m : ℕ} {K : ℝ}
    (h : ∀ᶠ a in l, ‖f (φ a)‖ ≤ K * ‖φ a‖ ^ (m + 1)) :
    PowerSeries.X ^ (m + 1) ∣ tay f := by
  by_cases htop : analyticOrderAt f 0 = ⊤
  · have h₀ : f =ᶠ[𝓝 0] fun _ => 0 := analyticOrderAt_eq_top.mp htop
    rw [tay_congr h₀, tay_const, map_zero]
    exact dvd_zero _
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hn.symm
    simp only [sub_zero, smul_eq_mul] at hfg
    have hle : m + 1 ≤ n := by
      by_contra hlt
      push Not at hlt
      have hlim : Tendsto (fun a => ‖g (φ a)‖) l (𝓝 ‖g 0‖) :=
        (hg.continuousAt.tendsto.comp hφ).norm
      have hlim0 : Tendsto (fun a => K * ‖φ a‖ ^ (m + 1 - n)) l (𝓝 0) := by
        have h₁ : Tendsto (fun a => ‖φ a‖ ^ (m + 1 - n)) l (𝓝 0) := by
          have := (hφ.norm).pow (m + 1 - n)
          rwa [norm_zero, zero_pow (by omega)] at this
        simpa using h₁.const_mul K
      have hb : ∀ᶠ a in l, ‖g (φ a)‖ ≤ K * ‖φ a‖ ^ (m + 1 - n) := by
        filter_upwards [h, hφ0, hφ.eventually hfg] with a h₁ h₂ h₃
        have hp : 0 < ‖φ a‖ ^ n := pow_pos (norm_pos_iff.mpr h₂) n
        rw [h₃, norm_mul, norm_pow] at h₁
        refine le_of_mul_le_mul_left (h₁.trans (le_of_eq ?_)) hp
        rw [mul_left_comm, ← pow_add]; congr 2; omega
      have := le_of_tendsto_of_tendsto hlim hlim0 hb
      exact hg0 (norm_le_zero_iff.mp this)
    rw [tay_congr hfg, tay_mul (f := fun z => z ^ n) (by fun_prop) hg,
      tay_pow (f := fun z => z) (by fun_prop), tay_id]
    exact (pow_dvd_pow _ hle).mul_right _

/-- The same conclusion from a bound near the origin. -/
theorem tay_vanish_nhds (hf : AnalyticAt ℂ f 0) {m : ℕ} {K : ℝ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ ≤ K * ‖z‖ ^ (m + 1)) : PowerSeries.X ^ (m + 1) ∣ tay f :=
  tay_vanish hf (l := 𝓝[≠] (0 : ℂ)) (φ := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
    self_mem_nhdsWithin (h.filter_mono nhdsWithin_le_nhds)

theorem coeff_eq_of_dvd {a b : PowerSeries ℂ} {m : ℕ} (h : PowerSeries.X ^ (m + 1) ∣ a - b) {i : ℕ}
    (hi : i ≤ m) : PowerSeries.coeff i a = PowerSeries.coeff i b := by
  have := PowerSeries.X_pow_dvd_iff.mp h i (by omega)
  rw [map_sub] at this
  exact sub_eq_zero.mp this

theorem tay_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tay (fun z => f z - g z) = tay f - tay g := by
  have h := tay_add (f := fun z => f z - g z) (hf.fun_sub hg) hg
  simp only [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- An analytic function which vanishes at the origin is of first order. -/
theorem first_order (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ ≤ K * ‖z‖ := by
  have h := hf.differentiableAt.hasFDerivAt.isBigO_sub
  obtain ⟨K, hK, hb⟩ := h.exists_nonneg
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb.bound] with z hz
  simpa [h₀] using hz

/-- **The Taylor coefficients of an exponential.** -/
theorem tay_exp (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) (m : ℕ) :
    PowerSeries.coeff m (tay fun z => Complex.exp (f z)) =
      ∑ k ∈ range (m + 1), PowerSeries.coeff m (tay f ^ k) / k.factorial := by
  obtain ⟨K, hK, hb⟩ := first_order hf h₀
  have he : AnalyticAt ℂ (fun z => Complex.exp (f z)) 0 := hf.cexp
  have hp : ∀ k ∈ range (m + 1), AnalyticAt ℂ (fun z => f z ^ k / (k.factorial : ℂ)) 0 := fun k _ => by
    simp only [div_eq_mul_inv]; exact (hf.fun_pow k).mul analyticAt_const
  have hs := Finset.analyticAt_fun_sum (range (m + 1)) hp
  have hd := tay_vanish_nhds (m := m) (K := K ^ (m + 1) * Real.exp 1) (he.fun_sub hs) (by
    have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ < 1 := by
      have := hf.continuousAt.norm.tendsto
      rw [h₀, norm_zero] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [hb, hsmall] with z hz hz1
    have h₁ := Complex.norm_exp_sub_sum_le_norm_mul_exp (f z) (m + 1)
    refine h₁.trans ?_
    calc ‖f z‖ ^ (m + 1) * Real.exp ‖f z‖ ≤ (K * ‖z‖) ^ (m + 1) * Real.exp 1 := by gcongr
      _ = _ := by rw [mul_pow]; ring)
  rw [tay_sub he hs] at hd
  rw [coeff_eq_of_dvd hd le_rfl, tay_sum _ hp, map_sum]
  refine sum_congr rfl fun k _ => ?_
  have : tay (fun z => f z ^ k / (k.factorial : ℂ)) =
      tay f ^ k * PowerSeries.C ((k.factorial : ℂ)⁻¹) := by
    simp only [div_eq_mul_inv]
    rw [tay_mul (f := fun z => f z ^ k) (g := fun _ => (k.factorial : ℂ)⁻¹) (hf.fun_pow k)
      analyticAt_const, tay_pow hf, tay_const]
  rw [this, PowerSeries.coeff_mul_C, div_eq_mul_inv]

/-- **The Taylor coefficients of a function from those of its exponential.** -/
theorem tay_log (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) {b : PowerSeries ℂ} {m : ℕ}
    (hb : PowerSeries.X ^ (m + 1) ∣ (tay fun z => Complex.exp (f z)) - b) :
    PowerSeries.coeff m (tay f) =
      ∑ k ∈ Icc 1 m, (-1 : ℂ) ^ (k + 1) / k * PowerSeries.coeff m ((b - 1) ^ k) := by
  have he : AnalyticAt ℂ (fun z => Complex.exp (f z)) 0 := hf.cexp
  have hw : AnalyticAt ℂ (fun z => Complex.exp (f z) - 1) 0 := he.fun_sub analyticAt_const
  have hw0 : Complex.exp (f 0) - 1 = 0 := by rw [h₀]; simp
  obtain ⟨K, hK, hKb⟩ := first_order hw hw0
  let P : ℂ → ℂ := fun z => ∑ k ∈ range (m + 1), (-1 : ℂ) ^ (k + 1) / k * (Complex.exp (f z) - 1) ^ k
  have hp : ∀ k ∈ range (m + 1), AnalyticAt ℂ
      (fun z => (-1 : ℂ) ^ (k + 1) / k * (Complex.exp (f z) - 1) ^ k) 0 := fun k _ =>
    analyticAt_const.mul (hw.fun_pow k)
  have hP : AnalyticAt ℂ P 0 := Finset.analyticAt_fun_sum _ hp
  have hd := tay_vanish_nhds (m := m) (K := K ^ (m + 1) * 2) (hf.fun_sub hP) (by
    have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖Complex.exp (f z) - 1‖ < 1 / 2 := by
      have := hw.continuousAt.norm.tendsto
      simp only [hw0, norm_zero] at this
      exact this.eventually_lt_const (by norm_num)
    have hsmall' : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ < 1 := by
      have := hf.continuousAt.norm.tendsto
      rw [h₀, norm_zero] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [hKb, hsmall, hsmall'] with z hz hz1 hz2
    have him : |(f z).im| < 1 := (Complex.abs_im_le_norm _).trans_lt hz2
    have him' := abs_lt.mp him
    have hlog : Complex.log (1 + (Complex.exp (f z) - 1)) = f z := by
      rw [add_sub_cancel, Complex.log_exp (by linarith [Real.pi_gt_three])
        (by linarith [Real.pi_gt_three])]
    have h₁ := Complex.norm_log_sub_logTaylor_le m (z := Complex.exp (f z) - 1) (by linarith)
    rw [hlog] at h₁
    have h₂ : Complex.logTaylor (m + 1) (Complex.exp (f z) - 1) = P z := by
      rw [Complex.logTaylor]
      exact sum_congr rfl fun k _ => by ring
    rw [h₂] at h₁
    refine h₁.trans ?_
    have h₃ : (1 - ‖Complex.exp (f z) - 1‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h₄ : 0 ≤ (1 - ‖Complex.exp (f z) - 1‖)⁻¹ := inv_nonneg.mpr (by linarith)
    calc _ ≤ ‖Complex.exp (f z) - 1‖ ^ (m + 1) * (1 - ‖Complex.exp (f z) - 1‖)⁻¹ :=
          div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      _ ≤ (K * ‖z‖) ^ (m + 1) * 2 := by gcongr
      _ = _ := by rw [mul_pow]; ring)
  rw [tay_sub hf hP] at hd
  rw [coeff_eq_of_dvd hd le_rfl, tay_sum _ hp, map_sum]
  have hterm : ∀ k : ℕ, PowerSeries.coeff m (tay fun z => (-1 : ℂ) ^ (k + 1) / k *
      (Complex.exp (f z) - 1) ^ k) =
      (-1 : ℂ) ^ (k + 1) / k * PowerSeries.coeff m ((b - 1) ^ k) := by
    intro k
    rw [tay_mul (f := fun _ => (-1 : ℂ) ^ (k + 1) / k) (g := fun z => (Complex.exp (f z) - 1) ^ k)
      analyticAt_const (hw.fun_pow k), tay_const, tay_pow hw, PowerSeries.coeff_C_mul]
    congr 1
    refine coeff_eq_of_dvd (m := m) (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ k)) le_rfl
    rw [tay_sub he analyticAt_const, tay_const, map_one, sub_sub_sub_cancel_right]
    exact hb
  rw [sum_congr rfl fun k _ => hterm k]
  refine (sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · have := mem_Icc.mp hk
    exact mem_range.mpr (by omega)
  · have h₁ := mem_range.mp hk
    have h₂ : k = 0 := by
      by_contra h
      exact hk' (mem_Icc.mpr ⟨by omega, by omega⟩)
    subst h₂; simp

end

end DesignCount
