module

public import LargeDegrees.Imported.Main

@[expose] public section

/-!
# The localisation theorem
-/

namespace LargeDegrees.Imported

open Finset BoundedDegree BoundedDegree.Local MeasureTheory LargeDegrees.Spectral Filter
open scoped Classical Real ENNReal

noncomputable section

variable {N s d : ℕ}

/-- All angles within `a` of `0`. -/
def box0 (N : ℕ) (a : ℝ) : Set (Fin N → ℝ) := {θ | ∀ v, |θ v| ≤ a}

/-- All angles within `a` of `±π`. -/
def boxPi (N : ℕ) (a : ℝ) : Set (Fin N → ℝ) := {θ | ∀ v, π - a ≤ |θ v|}

lemma measurableSet_box0 (a : ℝ) : MeasurableSet (box0 N a) := by
  have : box0 N a = ⋂ v, {θ : Fin N → ℝ | |θ v| ≤ a} := by ext; simp [box0]
  rw [this]
  exact MeasurableSet.iInter fun v => measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

lemma measurableSet_boxPi (a : ℝ) : MeasurableSet (boxPi N a) := by
  have : boxPi N a = ⋂ v, {θ : Fin N → ℝ | π - a ≤ |θ v|} := by ext; simp [boxPi]
  rw [this]
  exact MeasurableSet.iInter fun v => measurableSet_le measurable_const (Continuous.measurable (by fun_prop))

lemma abs_turn {x a : ℝ} (hx : x ∈ Set.Ioc (-π) π) : |turn x| ≤ a ↔ π - a ≤ |x| := by
  obtain ⟨h1, h2⟩ := hx
  unfold turn
  split_ifs with h
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + π), abs_of_nonpos h]; constructor <;> intro <;> linarith
  · push Not at h
    rw [abs_of_nonpos (by linarith : x - π ≤ 0), abs_of_pos h]; constructor <;> intro <;> linarith

lemma turn_mem {x : ℝ} (hx : x ∈ Set.Ioc (-π) π) : turn x ∈ Set.Ioc (-π) π := by
  have := Real.pi_pos
  obtain ⟨h1, h2⟩ := hx
  unfold turn
  split_ifs with h
  · constructor <;> linarith
  · push Not at h; constructor <;> linarith

lemma eventually_cond (ω : ℕ → ℝ) (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 10 ≤ Real.log N ∧ ω N ≤ Real.log N ∧
      100000 * Real.log N ^ 2 ≤ (N : ℝ) ^ (ε / 8) := by
  have h1 : ∀ᶠ N : ℕ in atTop, 10 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10
  have h2 := hω.isLittleO.def one_pos
  have h3 := ((isLittleO_log_rpow_rpow_atTop 2 (show 0 < ε / 8 by positivity)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show (0 : ℝ) < 1 / 100000 by norm_num)
  filter_upwards [h1, h2, h3] with N a b c
  have L0 : (0 : ℝ) ≤ Real.log N := by linarith
  refine ⟨a, ?_, ?_⟩
  · rw [one_mul, Real.norm_of_nonneg L0] at b
    exact le_trans (Real.le_norm_self _) b
  · simp only [Function.comp_apply] at c
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at c
    linarith

set_option maxHeartbeats 2000000 in
/-- **Localisation.** -/
theorem localisation (ω : ℕ → ℝ) (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d →
      ∀ H ∈ regs N s, SpecBound H (specT N) →
        0 < d ∧ d < s ∧ s ≤ N ∧
        ∫⁻ θ in (box0 N ((N : ℝ) ^ (-1 / 2 + ε)) ∪ boxPi N ((N : ℝ) ^ (-1 / 2 + ε)))ᶜ,
            fE H ((d : ℝ) / s) θ ∂cubeM N
          ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) ^ ε) * Gm H (Lam s d)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_cond ω hω hε)
  refine ⟨N₀, fun N hN s d hd hsd H hHm hr => ?_⟩
  obtain ⟨hL10, hωL, hx⟩ := hN₀ N hN
  have hH : IsRegular H s := (mem_filter.1 hHm).2
  set L := Real.log N with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hN1 : 1 < (N : ℝ) := by
    by_contra h
    have : L ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (not_lt.1 h)
    linarith
  have hN0 : 0 < (N : ℝ) := by linarith
  have hNnat : 0 < N := by exact_mod_cast hN0
  have hNbig : (40 : ℝ) ≤ N := by
    have h1 := Real.exp_le_exp.2 (show (4 : ℝ) ≤ L by linarith)
    rw [hLdef, Real.exp_log hN0] at h1
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    norm_num at h3
    linarith
  have hN2 : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ N by linarith)
  -- degrees
  have hω0 : 0 < ω N := lt_of_lt_of_le one_pos (hω.one_le N)
  have hNL : (N : ℝ) / L ≤ N / ω N := div_le_div_of_nonneg_left hN0.le hω0 hωL
  have hdL : (N : ℝ) / L ≤ d := hNL.trans hd
  have hsdL : (N : ℝ) / L ≤ (s : ℝ) - d := hNL.trans hsd
  have hNL0 : 0 < (N : ℝ) / L := by positivity
  have hd0R : (0 : ℝ) < d := lt_of_lt_of_le hNL0 hdL
  have hsdR : (d : ℝ) < s := by linarith
  have hd0 : 0 < d := by exact_mod_cast hd0R
  have hds : d < s := by exact_mod_cast hsdR
  have hs0 : 0 < s := by omega
  have hs0R : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsN : s ≤ N := by
    have h1 := isRegular_iff_degree.1 hH ⟨0, hNnat⟩
    have h2 := H.degree_lt_card_verts ⟨0, hNnat⟩
    rw [h1, Fintype.card_fin] at h2
    omega
  have hsNR : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hs2 : 2 * ((N : ℝ) / L) ≤ s := by linarith
  set l : ℝ := (d : ℝ) / s with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [hl, div_lt_one hs0R]; exact hsdR
  have hLam : Lam s d = l * (1 - l) := rfl
  have hLam0 : 0 < l * (1 - l) := mul_pos hl0 (by linarith)
  have hLam4 : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
  have hLs : (N : ℝ) / (2 * L) ≤ l * (1 - l) * s := by
    have e : l * (1 - l) * s = d * ((s : ℝ) - d) / s := by rw [hl]; field_simp
    have e2 : (N : ℝ) / (2 * L) = (N / L) / 2 := by field_simp
    rw [e, e2, le_div_iff₀ hs0R]
    rcases le_total (d : ℝ) ((s : ℝ) - d) with h | h
    · have h1 := mul_le_mul hdL (show (s : ℝ) / 2 ≤ (s : ℝ) - d by linarith) (by positivity) hd0R.le
      linarith
    · have h1 := mul_le_mul (show (s : ℝ) / 2 ≤ (d : ℝ) by linarith) hsdL hNL0.le hd0R.le
      linarith
  have hLsN : l * (1 - l) * s ≤ N := by
    have h := mul_le_mul_of_nonneg_right hLam4 hs0R.le
    linarith
  -- the scale
  set x : ℝ := (N : ℝ) ^ (ε / 8) with hxdef
  have hx5 : 100000 ≤ x := by
    have := one_le_pow₀ (n := 2) hL1
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxL : 100000 * L ≤ x := by
    have : L ≤ L ^ 2 := le_self_pow₀ hL1 two_ne_zero
    linarith
  have hpow : ∀ n : ℕ, x ^ n = (N : ℝ) ^ (ε / 8 * n) := fun n => by
    rw [hxdef, ← Real.rpow_mul_natCast hN0.le]
  set a : ℝ := (N : ℝ) ^ (-1 / 2 + ε) with ha
  set b : ℝ := (N : ℝ) ^ (-1 / 2 + ε / 4) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hN0.le _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hN0.le _
  have hbpow : ∀ (t : ℝ) (n : ℕ), ((N : ℝ) ^ t) ^ n = (N : ℝ) ^ (t * n) := fun t n => by
    rw [← Real.rpow_mul_natCast hN0.le]
  have hNadd : ∀ (m : ℕ) (t : ℝ), (N : ℝ) ^ m * (N : ℝ) ^ t = (N : ℝ) ^ ((m : ℝ) + t) := fun m t => by
    rw [Real.rpow_add hN0, Real.rpow_natCast]
  have hNa : (N : ℝ) * a ^ 2 = x ^ 16 := by
    have h := hNadd 1 ((-1 / 2 + ε) * (2 : ℕ))
    rw [pow_one] at h
    rw [ha, hbpow, h, hpow]; congr 1; push_cast; ring
  have hNb : (N : ℝ) * b ^ 2 = x ^ 4 := by
    have h := hNadd 1 ((-1 / 2 + ε / 4) * (2 : ℕ))
    rw [pow_one] at h
    rw [hb, hbpow, h, hpow]; congr 1; push_cast; ring
  have hNb4 : (N : ℝ) ^ 2 * b ^ 4 = x ^ 8 := by
    rw [hb, hbpow, hNadd, hpow]; congr 1; push_cast; ring
  have hx8 : x ^ 8 = (N : ℝ) ^ ε := by rw [hpow]; congr 1; push_cast; ring
  have hsmall : ∀ t : ℝ, t ≤ -1 / 4 → (N : ℝ) ^ t ≤ 1 / 2 := by
    intro t ht
    refine (Real.rpow_le_rpow_of_exponent_le hN1.le ht).trans ?_
    have h1 : (N : ℝ) ^ (-1 / 4 : ℝ) = ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hN0.le]; congr 1; ring
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 : ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) (show (2 : ℝ) ^ 4 ≤ N by rw [show (2 : ℝ) ^ 4 = 16 by norm_num]; linarith) (by norm_num)
    rw [h1]
    exact (inv_anti₀ two_pos h2).trans (le_of_eq (one_div _).symm)
  have ha1 : a ≤ 1 / 2 := hsmall _ (by linarith)
  have hb1 : b ≤ 1 / 2 := hsmall _ (by linarith)
  have hxp : ∀ n : ℕ, 1 ≤ n → x ≤ x ^ n := fun n hn => le_self_pow₀ hx1 (by omega)
  have hx3N : x ^ 3 ≤ N := by
    rw [hpow]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hN1.le (show ε / 8 * (3 : ℕ) ≤ 1 by push_cast; linarith)) ?_
    rw [Real.rpow_one]
  -- spectral bound
  set r := specT N with hrdef
  have hr0 : 0 ≤ r := by
    rw [hrdef, specT, ← hLdef]; positivity
  have hr2 : r ≤ s / 2 := by
    have h1 : L ^ 2 ≤ √(N : ℝ) := by
      have h2 : x ≤ √(N : ℝ) := by
        rw [Real.sqrt_eq_rpow, hxdef]
        exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      have := sq_nonneg L
      linarith
    have h3 : √(N : ℝ) * L ≤ N / L := by
      rw [le_div_iff₀ hL0, mul_assoc, ← sq]
      refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      exact Real.mul_self_sqrt hN0.le
    rw [hrdef, specT, ← hLdef]
    linarith
  have hrs : r < s := by linarith
  -- conditions of the vertex step
  have hLx : 100000 * L ^ 2 ≤ x := hx
  have vert : ∀ h k : ℝ, h ≤ 1 → x ^ 4 ≤ N * h ^ 2 → 1 ≤ k → k ≤ 4 * x → 0 ≤ h →
      512 * k ≤ s * h ^ 2 ∧ 8 * k ≤ s ∧ 8 / (N : ℝ) ≤ h ∧
      N * delt N s l k h ≤ N * Real.exp (-(N * h ^ 2 / (256 * L))) := by
    intro h k hh1 hNh hk1 hk4 hh
    have hsh : 2 * (x ^ 4 / L) ≤ s * h ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg h)
      have h2 := div_le_div_of_nonneg_right hNh hL0.le
      have e : 2 * ((N : ℝ) / L) * h ^ 2 = 2 * (N * h ^ 2 / L) := by ring
      linarith
    have hx4 : x * (1024 * L) ≤ x ^ 4 / L := by
      rw [le_div_iff₀ hL0]
      have h1 : 1024 * L ^ 2 ≤ x := by have := sq_nonneg L; linarith
      have h2 : x * x ≤ x ^ 4 := by
        rw [← sq]; exact pow_le_pow_right₀ hx1 (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
      have e : x * (1024 * L) * L = x * (1024 * L ^ 2) := by ring
      linarith
    have c1 : 512 * k ≤ s * h ^ 2 := by
      have h1 : x * 1024 ≤ x * (1024 * L) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
      have h2 : 0 ≤ x ^ 4 / L := by positivity
      linarith
    refine ⟨c1, ?_, ?_, ?_⟩
    · have h1 : (s : ℝ) * h ^ 2 ≤ s * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hh hh1) hs0R.le
      linarith
    · rw [div_le_iff₀ hN0]
      have h1 : 64 ≤ x ^ 4 := by have := hxp 4 (by norm_num); linarith
      by_contra hc
      push Not at hc
      have h2 := pow_le_pow_left₀ (mul_nonneg hh hN0.le) hc.le 2
      have e : (h * N) ^ 2 = N * (N * h ^ 2) := by ring
      have h3 := mul_le_mul_of_nonneg_left (h1.trans hNh) hN0.le
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ hN0.le
      have h2π : 2 * π * N ≤ Real.exp (2 * L) := by
        have h1 : Real.exp (2 * L) = (N : ℝ) * N := by
          rw [two_mul, Real.exp_add, hLdef, Real.exp_log hN0]
        rw [h1]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hN0.le
      have hlog : Real.log (16 * π * k * N) ≤ 3 * L := by
        have h1 : 16 * π * k ≤ (N : ℝ) ^ 2 := by
          have h2 : 16 * π * k ≤ 256 * x := by
            have := mul_le_mul (show 16 * π ≤ 64 by linarith [Real.pi_lt_four]) hk4 (by linarith)
              (by norm_num : (0 : ℝ) ≤ 64)
            linarith
          have h3 : 256 * x ≤ x ^ 6 := by
            have h4 : 256 ≤ x ^ 5 := by have := hxp 5 (by norm_num); linarith
            have := mul_le_mul_of_nonneg_right h4 hx0.le
            rwa [← pow_succ] at this
          have h5 := pow_le_pow_left₀ (by positivity) hx3N 2
          rw [← pow_mul] at h5
          exact h2.trans (h3.trans h5)
        have h6 : 16 * π * k * N ≤ (N : ℝ) ^ 3 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h1 hN0.le
        have hk0 : 0 < k := by linarith
        refine (Real.log_le_log (by positivity) h6).trans (le_of_eq ?_)
        rw [Real.log_pow, hLdef]; norm_num
      have hmain : N * h ^ 2 / (128 * L) ≤ l * (1 - l) * s * h ^ 2 / 64 := by
        have := mul_le_mul_of_nonneg_right hLs (sq_nonneg h)
        have e : N * h ^ 2 / (128 * L) = N / (2 * L) * h ^ 2 / 64 := by ring
        rw [e]; exact div_le_div_of_nonneg_right this (by norm_num)
      have herr : 55 * x * L ≤ N * h ^ 2 / (256 * L) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 14080 * L ^ 2 ≤ x := by have := sq_nonneg L; linarith
        have h2 : x * x ≤ x ^ 4 := by
          rw [← sq]; exact pow_le_pow_right₀ hx1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
        have e : 55 * x * L * (256 * L) = x * (14080 * L ^ 2) := by ring
        linarith
      have h4k : 4 * k * Real.log (16 * π * k * N) ≤ 48 * x * L := by
        have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * k by linarith)
        have h2 := mul_le_mul_of_nonneg_right hk4 hL0.le
        linarith
      have hk5 : k + 1 ≤ 5 * x * L := by
        have := le_mul_of_one_le_right (show 0 ≤ 5 * x by linarith) hL1
        linarith
      have h2L : 2 * L ≤ 2 * x * L := by
        have := le_mul_of_one_le_left (show 0 ≤ 2 * L by linarith) hx1
        linarith
      unfold delt
      refine (mul_le_mul_of_nonneg_right h2π (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have e : N * h ^ 2 / (128 * L) = 2 * (N * h ^ 2 / (256 * L)) := by ring
      linarith
  -- the masses
  set J : ℝ → ℝ≥0∞ := fun k => ∫⁻ θ in Rk N k, fE H l θ ∂cubeM N with hJ
  have hfle : ∀ θ, fE H l θ ≤ 1 := by
    intro θ
    refine ENNReal.ofReal_le_one.2 ?_
    exact prod_le_one₀ (fun _ _ => psi_nonneg _ _) fun _ _ => psi_le_one hl0.le hl1.le _
  have hall : ∀ S : Set (Fin N → ℝ), ∫⁻ θ in S, fE H l θ ∂cubeM N ≤ ENNReal.ofReal ((2 * π) ^ N) := by
    intro S
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono hfle).trans (le_of_eq ?_))
    rw [lintegral_one, cubeM_univ]
  set G := Gm H (l * (1 - l)) with hG
  have hGge : Real.exp (-(N * L / 2)) ≤ G := by
    refine le_trans ?_ (Gm_ge hH hNnat hs0 hr hr0 hrs hLam0)
    have h1 : Real.exp (-(L / 2)) ≤ √(π / (l * (1 - l) * s)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_nat_mul]
      have e : ((2 : ℕ) : ℝ) * -(L / 2) = -L := by push_cast; ring
      rw [e, Real.exp_neg, hLdef, Real.exp_log hN0, inv_eq_one_div]
      have h0 : 0 < l * (1 - l) * s := mul_pos hLam0 hs0R
      rw [div_le_div_iff₀ hN0 h0, one_mul]
      exact hLsN.trans (le_mul_of_one_le_left hN0.le (by linarith [Real.pi_gt_three]))
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 N
    rw [← Real.exp_nat_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1; ring
  have hG0 : 0 < G := lt_of_lt_of_le (Real.exp_pos _) hGge
  have h2πN : (2 * π) ^ N ≤ Real.exp (N * L) * G := by
    have h1 : 2 * π ≤ Real.exp (L / 2) := by
      have h2 : 2 * π ≤ √(N : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h3 := pow_le_pow_left₀ (by positivity) (show 2 * π ≤ 2 * 3.15 by linarith [Real.pi_lt_d2]) 2
        norm_num at h3 ⊢; linarith
      refine h2.trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, hLdef]; congr 1; ring
    have h4 := pow_le_pow_left₀ (by positivity) h1 N
    rw [← Real.exp_nat_mul] at h4
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_left hGge (Real.exp_pos (N * L)).le
    rw [← Real.exp_add] at h5
    refine le_trans (le_of_eq ?_) h5
    congr 1; ring
  set B := Real.exp (x ^ 8) * G with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.exp_pos _).le hG0.le
  have hBb : ∫⁻ θ in Small N b, fE H l θ ∂cubeM N ≤ ENNReal.ofReal B :=
    box_le hH hNnat hr hr0 hrs hl0 hl1 hsN hb0 hb1 hNb4.le
  -- the iteration
  set q : ℝ := N * Real.exp (-(x ^ 4 / (256 * L))) with hq
  have hq0 : 0 ≤ q := by positivity
  have hx4L : 512 * L ^ 2 ≤ x ^ 4 := by
    have h1 := hxp 4 (by norm_num)
    have := sq_nonneg L; linarith
  have hqe : q ≤ Real.exp (-(x ^ 4 / (512 * L))) := by
    have e : q = Real.exp (L - x ^ 4 / (256 * L)) := by
      rw [hq, sub_eq_add_neg, Real.exp_add, hLdef, Real.exp_log hN0]
    rw [e, Real.exp_le_exp]
    have h1 : L ≤ x ^ 4 / (512 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have e : L * (512 * L) = 512 * L ^ 2 := by ring
      linarith
    have e2 : x ^ 4 / (256 * L) = 2 * (x ^ 4 / (512 * L)) := by ring
    linarith
  have hq2 : q ≤ 1 / 2 := by
    refine hqe.trans ?_
    have h1 : 1 ≤ x ^ 4 / (512 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : L ≤ L ^ 2 := le_self_pow₀ hL1 two_ne_zero
      linarith
    refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  set M : ℕ := ⌊(N : ℝ) / x ^ 3⌋₊ with hM
  have hx30 : 0 < x ^ 3 := by positivity
  have hMle : (M : ℝ) ≤ N / x ^ 3 := Nat.floor_le (by positivity)
  have hMge : N / x ^ 3 / 2 ≤ (M : ℝ) := by
    have h1 : 1 ≤ N / x ^ 3 := by rw [le_div_iff₀ hx30, one_mul]; exact hx3N
    have h2 := Nat.lt_floor_add_one ((N : ℝ) / x ^ 3)
    have h3 : 1 ≤ M := by
      rw [hM]; exact Nat.le_floor (by exact_mod_cast h1)
    have h4 : (1 : ℝ) ≤ M := by exact_mod_cast h3
    rw [← hM] at h2
    linarith
  have hMh : (M : ℝ) * (b ^ 2 / 4) ≤ x / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hMle (show 0 ≤ b ^ 2 / 4 by positivity)
    refine h1.trans (le_of_eq ?_)
    have e : N / x ^ 3 * (b ^ 2 / 4) = (N * b ^ 2) / x ^ 3 / 4 := by ring
    rw [e, hNb]; field_simp
  have hqM : q ^ M ≤ Real.exp (-(2 * (N * L))) := by
    refine (pow_le_pow_left₀ hq0 hqe M).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right hMge (show 0 ≤ x ^ 4 / (512 * L) by positivity)
    have e : N / x ^ 3 / 2 * (x ^ 4 / (512 * L)) = N * x / (1024 * L) := by field_simp; ring
    have h2 : 2 * (N * L) ≤ N * x / (1024 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : 2048 * L ^ 2 ≤ x := by have := sq_nonneg L; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hN0.le
      have e2 : 2 * (N * L) * (1024 * L) = N * (2048 * L ^ 2) := by ring
      linarith
    linarith
  have hb4 : x ^ 4 ≤ N * b ^ 2 := hNb.ge
  have hb1' : b ≤ 1 := by linarith
  have ha1' : a ≤ 1 := by linarith
  have ha4 : x ^ 4 ≤ N * a ^ 2 := by rw [hNa]; exact pow_le_pow_right₀ hx1 (by norm_num)
  have step : ∀ k, 1 ≤ k → k ≤ 4 * x →
      J k ≤ ENNReal.ofReal B + ENNReal.ofReal q * J (k + b ^ 2 / 4) := by
    intro k hk1 hk4
    obtain ⟨c1, c2, c3, c4⟩ := vert b k hb1' hb4 hk1 hk4 hb0
    have hsub : Rk N k ⊆ Small N b ∪ (Rk N k \ Small N b) := fun θ h => by
      by_cases hS : θ ∈ Small N b
      · exact Or.inl hS
      · exact Or.inr ⟨h, hS⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add hBb ?_))
    refine far_sum hH hl0.le hl1.le hN2 hs0 hsN hk1 hb0 hb1' c1 c2 c3 (c4.trans (le_of_eq ?_))
    rw [hq, hNb]
  have h2q : 2 * ENNReal.ofReal q ≤ 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  have hJ2 : J (2 * x) ≤ ENNReal.ofReal (3 * B) := by
    have h1 := iterate (J := J) (U := ENNReal.ofReal ((2 * π) ^ N)) (T := 4 * x) (by positivity) h2q
      (fun k => hall _) step M (2 * x) (by linarith) (by linarith)
    refine h1.trans ?_
    have h2 : q ^ M * (2 * π) ^ N ≤ B := by
      have h3 := mul_le_mul hqM h2πN (by positivity) (Real.exp_pos _).le
      refine h3.trans ?_
      rw [← mul_assoc, ← Real.exp_add, hB]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hG0.le
      have h4 : 0 ≤ (N : ℝ) * L := by positivity
      have h5 : 0 ≤ x ^ 8 := by positivity
      linarith
    rw [← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_mul (pow_nonneg hq0 _), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- outside the box of radius `a`
  set qa : ℝ := N * Real.exp (-(x ^ 16 / (256 * L))) with hqa
  have hqa0 : 0 ≤ qa := by positivity
  have houtA : ∫⁻ θ in Rk N x \ Small N a, fE H l θ ∂cubeM N ≤ ENNReal.ofReal (qa * (3 * B)) := by
    obtain ⟨c1, c2, c3, c4⟩ := vert a x ha1' ha4 hx1 (by linarith) ha0
    have h1 := far_sum hH hl0.le hl1.le hN2 hs0 hsN hx1 ha0 ha1' c1 c2 c3 (q := qa) (c4.trans (le_of_eq (by rw [hqa, hNa])))
    have h2 : J (x + a ^ 2 / 4) ≤ J (2 * x) := by
      refine lintegral_mono_set fun θ (h : ∑ v, chord (θ v) ^ 2 ≤ x + a ^ 2 / 4) => ?_
      have h' : x + a ^ 2 / 4 ≤ 2 * x := by
        have := pow_le_one₀ (n := 2) ha0 ha1'
        linarith
      exact le_trans h h'
    rw [ENNReal.ofReal_mul hqa0]
    exact h1.trans (mul_le_mul_right (h2.trans hJ2) _)
  -- outside the coarse boxes
  set C : Set (Fin N → ℝ) := {θ | θ ∉ Rk N x ∧ Turn θ ∉ Rk N x} with hC
  have hTm : Measurable (Turn (N := N)) := measurePreserving_Turn.measurable
  have hCm : MeasurableSet C :=
    (measurableSet_Rk x).compl.inter (hTm (measurableSet_Rk x)).compl
  set cc0 : ℝ := Real.exp (-(l * (1 - l) * s * x / 32)) with hcc
  have houtC : ∫⁻ θ in C, fE H l θ ∂cubeM N ≤ ENNReal.ofReal (cc0 * (2 * π) ^ N) := by
    have h1 : ∀ θ ∈ C, fE H l θ ≤ ENNReal.ofReal cc0 := fun θ h =>
      ENNReal.ofReal_le_ofReal (coarse hH hNnat hr hr0 hr2 hx0.le hl0.le hl1.le h.1 h.2)
    refine (setLIntegral_mono' hCm h1).trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_mul (Real.exp_pos _).le, ← cubeM_univ]
    exact mul_le_mul_right (measure_mono (Set.subset_univ _)) _
  -- the decomposition
  set OUT := (box0 N a ∪ boxPi N a)ᶜ with hOUT
  set S1 := Rk N x \ Small N a with hS1
  have hS1m : MeasurableSet S1 := (measurableSet_Rk x).diff (measurableSet_Small a)
  have hdec : OUT ≤ᵐ[cubeM N] (C ∪ (S1 ∪ Turn ⁻¹' S1) : Set (Fin N → ℝ)) := by
    filter_upwards [ae_cube (N := N)] with θ hθ
    intro hθO
    have hθO' : θ ∉ box0 N a ∧ θ ∉ boxPi N a := by
      have h : θ ∉ box0 N a ∪ boxPi N a := hθO
      exact ⟨fun h0 => h (Or.inl h0), fun h0 => h (Or.inr h0)⟩
    change θ ∈ C ∪ (S1 ∪ Turn ⁻¹' S1)
    have hcube : ∀ v, θ v ∈ Set.Ioc (-π) π := fun v => hθ v (Set.mem_univ _)
    have habs : ∀ t ∈ Set.Ioc (-π) π, chord t < a / 2 → |t| ≤ a := by
      intro t ht hc
      have := abs_le_chord (abs_le.2 ⟨ht.1.le, ht.2⟩)
      linarith
    by_cases h1 : θ ∈ Rk N x
    · exact Or.inr (Or.inl ⟨h1, fun hS => hθO'.1 fun v => habs _ (hcube v) (hS v)⟩)
    by_cases h2 : Turn θ ∈ Rk N x
    · exact Or.inr (Or.inr ⟨h2, fun hS => hθO'.2 fun v =>
        (abs_turn (hcube v)).1 (habs _ (turn_mem (hcube v)) (hS v))⟩)
    exact Or.inl ⟨h1, h2⟩
  have htot : ∫⁻ θ in OUT, fE H l θ ∂cubeM N
      ≤ ENNReal.ofReal (cc0 * (2 * π) ^ N + (qa * (3 * B) + qa * (3 * B))) := by
    refine (lintegral_mono_set' hdec).trans ((lintegral_union_le _ _ _).trans ?_)
    refine (add_le_add houtC ((lintegral_union_le _ _ _).trans (add_le_add houtA
      (le_of_eq_of_le (setLIntegral_Turn H l hS1m) houtA)))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- numerics
  refine ⟨hd0, hds, hsN, htot.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [hLam, ← hG, ← hx8]
  have hx80 : 1 ≤ x ^ 8 := one_le_pow₀ hx1
  have part1 : cc0 * (2 * π) ^ N ≤ Real.exp (-x ^ 8) / 2 * G := by
    have h1 : cc0 ≤ Real.exp (-(2 * (N * L))) := by
      rw [hcc, Real.exp_le_exp, neg_le_neg_iff]
      have h2 : 128 * L ^ 2 ≤ x := by have := sq_nonneg L; linarith
      have h3 := mul_le_mul_of_nonneg_right hLs hx0.le
      have h4 : 2 * (N * L) ≤ N / (2 * L) * x / 32 := by
        have e : N / (2 * L) * x / 32 = N * x / (64 * L) := by ring
        rw [e, le_div_iff₀ (by positivity)]
        have h5 := mul_le_mul_of_nonneg_left h2 hN0.le
        have e2 : 2 * (N * L) * (64 * L) = N * (128 * L ^ 2) := by ring
        linarith
      linarith
    have h6 := mul_le_mul h1 h2πN (by positivity) (Real.exp_pos _).le
    refine h6.trans ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ hG0.le
    have h7 : x ^ 8 + 1 ≤ N * L := by
      have h8 : x ^ 8 ≤ N := by
        rw [hx8]
        refine (Real.rpow_le_rpow_of_exponent_le hN1.le (show ε ≤ 1 by linarith)).trans ?_
        rw [Real.rpow_one]
      have h9 := mul_le_mul_of_nonneg_left hL10 hN0.le
      linarith
    have e : Real.exp (-x ^ 8) / 2 = Real.exp (-x ^ 8 - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log two_pos]
    rw [e, Real.exp_le_exp]
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    linarith
  have part2 : qa * (3 * B) + qa * (3 * B) ≤ Real.exp (-x ^ 8) / 2 * G := by
    have e : qa * (3 * B) + qa * (3 * B) = (12 * (qa * Real.exp (x ^ 8))) * (G / 2) := by
      rw [hB]; ring
    have e' : Real.exp (-x ^ 8) / 2 * G = Real.exp (-x ^ 8) * (G / 2) := by ring
    rw [e, e']
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h12 : (12 : ℝ) ≤ Real.exp 3 := by
      have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
      norm_num at h2; linarith
    have e2 : qa * Real.exp (x ^ 8) = Real.exp (L - x ^ 16 / (256 * L) + x ^ 8) := by
      rw [hqa, Real.exp_add, sub_eq_add_neg, Real.exp_add, hLdef, Real.exp_log hN0]
    rw [e2]
    refine (mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : 6 * x ^ 8 * L ≤ x ^ 16 / (256 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : 1536 * L ^ 2 ≤ x ^ 8 := by
        have h5 := hxp 8 (by norm_num)
        have := sq_nonneg L; linarith
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ x ^ 8 by positivity)
      have e3 : 6 * x ^ 8 * L * (256 * L) = x ^ 8 * (1536 * L ^ 2) := by ring
      have e4 : x ^ 16 = x ^ 8 * x ^ 8 := by ring
      linarith
    have h7 : x ^ 8 * 10 ≤ x ^ 8 * L := mul_le_mul_of_nonneg_left hL10 (by positivity)
    have h8 : L * 1 ≤ L * x ^ 8 := mul_le_mul_of_nonneg_left hx80 hL0.le
    linarith
  have e : Real.exp (-x ^ 8) * G = Real.exp (-x ^ 8) / 2 * G + Real.exp (-x ^ 8) / 2 * G := by ring
  rw [e]
  exact add_le_add part1 part2

end

end LargeDegrees.Imported
