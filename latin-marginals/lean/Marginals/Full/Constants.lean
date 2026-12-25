module

public import Marginals.Full.Common

@[expose] public section

/-!
# The constants exist; the potential is tiny at the start; a small potential means a good state
-/

namespace Marginals.Full
open Finset

/-! ## The constants -/

theorem constants : Constants := by
  intro a ha ha2
  obtain ⟨s, hs⟩ : ∃ s, s = a / 100 * a := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsa : s ≤ a := by rw [hs]; nlinarith
  have hs1 : s ≤ 1 / 2 := hsa.trans ha2
  obtain ⟨K, hK⟩ : ∃ K, K = 54 / (a / 100 * s ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = s ^ 2 / 100 * (a / 100 * s ^ 2) / (18 * Real.exp K) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le (by linarith)
  have hθ1 : θ ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp hK0.le
    have h2 : s ^ 2 / 100 * (a / 100 * s ^ 2) ≤ 1 := by
      have : a / 100 * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
      have h3 : 0 ≤ a / 100 * s ^ 2 := by positivity
      nlinarith [sq_nonneg s]
    rw [hθ, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = θ ^ 2 * s ^ 3 / 256 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have e1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 (max (2 * κ / s) (50 * κ / s ^ 4)))
  have e2 := (Real.isLittleO_log_id_atTop.bound (c := θ * s ^ 4 / 14400) (by positivity)).natCast_atTop
  have e3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max (400 / a) (a * (2 / s + 2)))
  obtain ⟨n₀, h⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨κ, hκ0, n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h n hn
  simp only [Function.comp_apply, max_le_iff] at h1 h3
  obtain ⟨hl1, hl2, hl3⟩ := h1
  obtain ⟨hn1, hn2⟩ := h3
  have hl0 : 0 < Real.log n := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hn0' : 0 < n := by exact_mod_cast hn0
  have hln : Real.log n ≤ θ * s ^ 4 / 14400 * n := by
    simpa [abs_of_pos hl0] using h2
  have hna : 400 ≤ a * n := by rw [div_le_iff₀ ha] at hn1; linarith
  -- the number of symbols left
  obtain ⟨q, hq⟩ : ∃ q, q = ⌈a / 100 * n⌉₊ := ⟨_, rfl⟩
  have hq1 : a / 100 * n ≤ q := hq ▸ Nat.le_ceil _
  have hq2 : (q : ℝ) < a / 100 * n + 1 := hq ▸ Nat.ceil_lt_add_one (by positivity)
  have hqn : q ≤ n := by
    have : (q : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
    exact_mod_cast this
  have hqc : (n : ℝ) - ((n - q : ℕ) : ℝ) = q := by rw [Nat.cast_sub hqn]; ring
  -- the two terms which tend to zero
  have hω1 : κ / Real.log n ≤ s / 2 := by
    rw [div_le_iff₀ hs0] at hl2
    rw [div_le_iff₀ hl0]; linarith
  have hω2 : 4 * (κ / Real.log n) / s ^ 4 ≤ 8 / 100 := by
    rw [div_le_iff₀ (by positivity)] at hl3 ⊢
    rw [mul_div_assoc', div_le_iff₀ hl0]; linarith
  have hL : 8 * Real.log n / θ ≤ s ^ 4 / 1800 * n := by
    rw [div_le_iff₀ hθ0]; linarith
  have hPs : Pars.s ⟨a, a / 100, θ, K, s ^ 2 / 100, 8 * Real.log n / θ, κ / Real.log n, n - q⟩ = s := hs.symm
  refine ⟨⟨a, a / 100, θ, K, s ^ 2 / 100, 8 * Real.log n / θ, κ / Real.log n, n - q⟩, rfl, rfl, ?_⟩
  constructor <;> (try rw [hPs]) <;> dsimp only
  · exact ha
  · exact ha2
  · positivity
  · linarith
  · omega
  · rw [hqc]; exact hq1
  · rw [hqc]
    have h4 : (q : ℝ) / n ≤ a / 100 + 1 / n := by
      rw [div_le_iff₀ hn0]; field_simp; linarith
    have h5 : 1 / (n : ℝ) ≤ a / 400 := by
      rw [div_le_iff₀ hn0]; linarith
    have h6 : 0 < 1 / a := by positivity
    have h7 : a * (1 / a) = 1 := by field_simp
    calc (q : ℝ) / n * (1 + 1 / a) + 1 / n ≤ (a / 100 + a / 400) * (1 + 1 / a) + a / 400 := by gcongr; linarith
      _ = a / 80 + a * (1 / a) / 80 + a / 400 := by ring
      _ ≤ _ := by rw [h7]; linarith
  · exact hθ0
  · exact hθ1
  · exact hK.ge
  · refine le_of_eq ?_
    rw [hθ]; field_simp
  · nlinarith
  · exact div_pos (by linarith) hθ0
  · exact (div_pos hκ0 hl0).le
  · refine le_of_eq ?_
    rw [hκ]; field_simp; ring
  · exact hω1
  · have h4 : 8 * (s ^ 2 / 100) / s ^ 2 = 8 / 100 := by field_simp
    have h5 : 144 * (8 * Real.log n / θ) / (s ^ 4 * n) ≤ 8 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [h4]; linarith
  · have h4 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
    have h5 : s ^ 4 * n ≤ s ^ 2 * n := by gcongr
    have h6 : 0 ≤ s ^ 4 * n := by positivity
    linarith
  · rw [le_div_iff₀ ha]; linarith
  · have h4 : Real.exp (-(8 * Real.log n / θ * θ / 2)) = ((n : ℝ) ^ 4)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log (pow_pos hn0 4), Real.log_pow]
      congr 2
      push_cast; field_simp; ring
    rw [h4]
    have h5 : 4 * (n : ℝ) / a * (5 * n ^ 2 * ((n : ℝ) ^ 4)⁻¹) = 20 / (a * n) := by field_simp; ring
    rw [h5, div_le_iff₀ (by positivity)]; linarith

/-! ## The potential -/

variable {n : ℕ} {P : Pars} {Y : Fin n → Fin n → ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin n)} {k : ℕ}

theorem tail_nonneg (hP : P.Valid n) (hY : Weight P.a P.ω Y) (k : ℕ) (x u : Fin n) : 0 ≤ tail Y k x u :=
  sum_nonneg fun _ hj => (weight_pos hP hY (mem_Ico.1 hj).2 x u).le

theorem varExtra_nonneg (hP : P.Valid n) (hk : k ≤ n) : 0 ≤ 6 * P.φ * P.ω * ((n : ℝ) - k) / (P.s * n) := by
  have h1 := hP.phi_pos
  have h2 := hP.omega_nonneg
  have h3 := hP.s_pos
  have h4 : (0 : ℝ) ≤ n - k := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  positivity

theorem rowVar_nonneg (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k ≤ n) (x : Fin n) (c : ℕ) :
    0 ≤ rowVar P Y k x c := by
  have h3 := hP.s_pos
  exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun u _ => mul_nonneg (tail_nonneg hP hY k x u) (sq_nonneg _)))
    (varExtra_nonneg hP hk)

theorem colVar_nonneg (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k ≤ n) (u : Fin n) (c : ℕ) :
    0 ≤ colVar P Y k u c := by
  have h3 := hP.s_pos
  exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (tail_nonneg hP hY k x u) (sq_nonneg _)))
    (varExtra_nonneg hP hk)

theorem coStep_nonneg (hP : P.Valid n) : 0 ≤ coStep P n := by
  have h1 := hP.phi_pos
  have h2 := hP.omega_nonneg
  have h3 := hP.s_pos
  have h4 := hP.L_pos
  unfold coStep
  positivity

/-- An exponential which is at most `1` with a nonnegative compensator. -/
theorem dev_le_of_exp {L t v : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (h : Real.exp (L * t + v) ≤ 1) : t ≤ 0 := by
  have h1 := Real.exp_le_one_iff.1 h
  by_contra hc
  have := mul_pos hL (not_le.1 hc)
  linarith

theorem potentialGood : PotentialGood := by
  intro n P hP Y hY σ k hk hσ hpot
  have hkn : k ≤ n := hk.trans hP.m_lt.le
  have hL := hP.L_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have pr : ∀ e x c, 0 ≤ rowPot P Y e σ k x c := fun e x c => (Real.exp_pos _).le
  have pc : ∀ e x c, 0 ≤ colPot P Y e σ k x c := fun e x c => (Real.exp_pos _).le
  have pd : ∀ x x', 0 ≤ if x ≠ x' then coPot P Y σ k x x' else 0 := fun x x' => by
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have s1 : 0 ≤ ∑ x, ∑ c ∈ range n, (rowPot P Y 1 σ k x c + rowPot P Y (-1) σ k x c) :=
    sum_nonneg fun x _ => sum_nonneg fun c _ => add_nonneg (pr _ _ _) (pr _ _ _)
  have s2 : 0 ≤ ∑ u, ∑ c ∈ range n, (colPot P Y 1 σ k u c + colPot P Y (-1) σ k u c) :=
    sum_nonneg fun x _ => sum_nonneg fun c _ => add_nonneg (pc _ _ _) (pc _ _ _)
  have s3 : 0 ≤ ∑ x, ∑ x', if x ≠ x' then coPot P Y σ k x x' else 0 :=
    sum_nonneg fun x _ => sum_nonneg fun x' _ => pd x x'
  unfold pot at hpot
  have two : ∀ {F G : ℕ → ℝ} {c : ℕ}, c < n → (∀ c, 0 ≤ F c) → (∀ c, 0 ≤ G c) →
      F c + G c ≤ ∑ c ∈ range n, (F c + G c) := fun hc hF hG =>
    single_le_sum (f := fun c => _) (fun c _ => add_nonneg (hF c) (hG c)) (mem_range.2 hc)
  have hrow : ∀ x, ∀ c < n, rowPot P Y 1 σ k x c + rowPot P Y (-1) σ k x c ≤ 1 := by
    intro x c hc
    have h1 := two hc (pr 1 x) (pr (-1) x)
    have h2 := single_le_sum (f := fun x => ∑ c ∈ range n, (rowPot P Y 1 σ k x c + rowPot P Y (-1) σ k x c))
      (fun x _ => sum_nonneg fun c _ => add_nonneg (pr _ _ _) (pr _ _ _)) (mem_univ x)
    linarith
  have hcol : ∀ u, ∀ c < n, colPot P Y 1 σ k u c + colPot P Y (-1) σ k u c ≤ 1 := by
    intro x c hc
    have h1 := two hc (pc 1 x) (pc (-1) x)
    have h2 := single_le_sum (f := fun x => ∑ c ∈ range n, (colPot P Y 1 σ k x c + colPot P Y (-1) σ k x c))
      (fun x _ => sum_nonneg fun c _ => add_nonneg (pc _ _ _) (pc _ _ _)) (mem_univ x)
    linarith
  refine ⟨hσ, fun x c hc => ?_, fun u c hc => ?_, fun x x' hx => ?_⟩
  · have h := hrow x c hc
    have hv := mul_nonneg (sq_nonneg P.L) (rowVar_nonneg hP hY hkn x c)
    have h1 := dev_le_of_exp hL hv (by have := pr (-1) x c; unfold rowPot at *; linarith :
      Real.exp (P.L * (1 * (rowSum Y σ k x c - 1) - P.env n k) + P.L ^ 2 * rowVar P Y k x c) ≤ 1)
    have h2 := dev_le_of_exp hL hv (by have := pr 1 x c; unfold rowPot at *; linarith :
      Real.exp (P.L * (-1 * (rowSum Y σ k x c - 1) - P.env n k) + P.L ^ 2 * rowVar P Y k x c) ≤ 1)
    rw [abs_le]; constructor <;> linarith
  · have h := hcol u c hc
    have hv := mul_nonneg (sq_nonneg P.L) (colVar_nonneg hP hY hkn u c)
    have h1 := dev_le_of_exp hL hv (by have := pc (-1) u c; unfold colPot at *; linarith :
      Real.exp (P.L * (1 * (colSum Y σ k u c - 1) - P.env n k) + P.L ^ 2 * colVar P Y k u c) ≤ 1)
    have h2 := dev_le_of_exp hL hv (by have := pc 1 u c; unfold colPot at *; linarith :
      Real.exp (P.L * (-1 * (colSum Y σ k u c - 1) - P.env n k) + P.L ^ 2 * colVar P Y k u c) ≤ 1)
    rw [abs_le]; constructor <;> linarith
  · have h1 : coPot P Y σ k x x' ≤ 1 := by
      have h2 := single_le_sum (f := fun x' => if x ≠ x' then coPot P Y σ k x x' else 0) (fun x' _ => pd x x')
        (mem_univ x')
      have h3 := single_le_sum (f := fun x => ∑ x', if x ≠ x' then coPot P Y σ k x x' else 0)
        (fun x _ => sum_nonneg fun x' _ => pd x x') (mem_univ x)
      rw [if_pos hx] at h2
      linarith
    have h4 : (0 : ℝ) ≤ n - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    have h5 := dev_le_of_exp hL (mul_nonneg h4 (coStep_nonneg hP)) h1
    rw [sub_nonpos, le_div_iff₀ hn] at h5
    linarith

theorem tail_zero (hY : Weight P.a P.ω Y) (x u : Fin n) : tail Y 0 x u = 1 := by
  rw [← hY.cell x u, tail, range_eq_Ico]

theorem dens_zero (hY : Weight P.a P.ω Y) (x u : Fin n) : dens Y σ 0 x u = 1 := by
  simp [dens, Free, tail_zero hY]

/-- The compensator of the variance at time `0`, multiplied by `L²`, is at most half of the allowed deviation. -/
theorem var_start (hP : P.Valid n) {S : ℝ} (hS : S ≤ P.ω) :
    P.L ^ 2 * (10 / P.s ^ 3 * S + 6 * P.φ * P.ω * ((n : ℝ) - (0 : ℕ)) / (P.s * n)) ≤ P.L * P.θ / 2 := by
  have hs := hP.s_pos
  have hs1 := s_le_half hP
  have hL := hP.L_pos
  have hω := hP.omega_nonneg
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have h1 : 6 * P.φ * P.ω * ((n : ℝ) - (0 : ℕ)) / (P.s * n) = 6 * P.φ * P.ω / P.s := by
    push_cast; rw [sub_zero]; field_simp
  have h2 : 6 * P.φ * P.ω / P.s ≤ 6 / P.s ^ 3 * P.ω := by
    have h3 : P.φ * P.s ^ 2 ≤ 1 := by
      have := hP.phi_le_s
      have h4 : P.s ^ 2 ≤ 1 := pow_le_one₀ hs.le (by linarith)
      have := hP.phi_pos
      nlinarith [sq_nonneg P.s]
    have h5 : 6 / P.s ^ 3 * P.ω - 6 * P.φ * P.ω / P.s = 6 * P.ω / P.s ^ 3 * (1 - P.φ * P.s ^ 2) := by field_simp
    have h6 : 0 ≤ 6 * P.ω / P.s ^ 3 * (1 - P.φ * P.s ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h7 : 10 / P.s ^ 3 * S ≤ 10 / P.s ^ 3 * P.ω := by gcongr
  rw [h1]
  calc P.L ^ 2 * (10 / P.s ^ 3 * S + 6 * P.φ * P.ω / P.s)
      ≤ P.L ^ 2 * (10 / P.s ^ 3 * P.ω + 6 / P.s ^ 3 * P.ω) := by gcongr
    _ = P.L * (32 * P.L * P.ω) / (2 * P.s ^ 3) := by field_simp; ring
    _ ≤ P.L * (P.θ * P.s ^ 3) / (2 * P.s ^ 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP.omega_le hL.le) (by positivity)
    _ = P.L * P.θ / 2 := by field_simp

theorem potentialStart : PotentialStart := by
  intro n P hP Y hY σ
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hL := hP.L_pos
  have henv : P.env n 0 = P.θ := by simp [Pars.env]
  set E := Real.exp (-(P.L * P.θ / 2)) with hE
  have hsq : ∀ (g : Fin n → ℝ), (∀ i, 0 ≤ g i) → (∀ i, g i ≤ P.ω) → ∑ i, g i = 1 → ∑ i, g i ^ 2 ≤ P.ω := by
    intro g h0 h1 h2
    calc ∑ i, g i ^ 2 ≤ ∑ i, P.ω * g i := sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (h1 i) (h0 i)
      _ = P.ω := by rw [← mul_sum, h2, mul_one]
  have hrow : ∀ e x, ∀ c ∈ range n, rowPot P Y e σ 0 x c ≤ E := by
    intro e x c hc
    have hc := mem_range.1 hc
    have h1 : rowSum Y σ 0 x c = 1 := by simp [rowSum, dens_zero hY, hY.row x c hc]
    have h2 := var_start hP (hsq (fun u => Y x u c) (fun u => (weight_pos hP hY hc x u).le)
      (fun u => hY.upper x u c hc) (hY.row x c hc))
    refine Real.exp_le_exp.2 ?_
    simp only [rowVar, tail_zero hY, one_mul, h1, henv]
    linarith
  have hcol : ∀ e u, ∀ c ∈ range n, colPot P Y e σ 0 u c ≤ E := by
    intro e u c hc
    have hc := mem_range.1 hc
    have h1 : colSum Y σ 0 u c = 1 := by simp [colSum, dens_zero hY, hY.col u c hc]
    have h2 := var_start hP (hsq (fun x => Y x u c) (fun x => (weight_pos hP hY hc x u).le)
      (fun x => hY.upper x u c hc) (hY.col u c hc))
    refine Real.exp_le_exp.2 ?_
    simp only [colVar, tail_zero hY, one_mul, h1, henv]
    linarith
  have hco : ∀ x x', (if x ≠ x' then coPot P Y σ 0 x x' else 0) ≤ E := by
    intro x x'
    split_ifs with hx
    · refine Real.exp_le_exp.2 ?_
      have h1 : coDeg Y σ 0 x x' = n := by simp [coDeg, dens_zero hY]
      have h2 : ((n : ℝ) - (0 : ℕ)) * coStep P n =
          P.L * (4 * P.ω / P.s ^ 4 + 8 * P.φ / P.s ^ 2 + 144 * P.L / (P.s ^ 4 * n)) := by
        have := hP.s_pos
        unfold coStep
        push_cast; rw [sub_zero]; field_simp
      have h3 := mul_le_mul_of_nonneg_left hP.codeg_le hL.le
      have h4 := mul_le_mul_of_nonneg_left hP.theta_le hL.le
      rw [h1, h2, div_self hn.ne']
      linarith
    · exact (Real.exp_pos _).le
  unfold pot
  calc _ ≤ (∑ x : Fin n, ∑ c ∈ range n, (E + E)) + (∑ u : Fin n, ∑ c ∈ range n, (E + E)) +
        ∑ x : Fin n, ∑ x' : Fin n, E := by
        gcongr with x _ c hc x _ c hc x _ x' _
        · exact hrow 1 x c hc
        · exact hrow (-1) x c hc
        · exact hcol 1 x c hc
        · exact hcol (-1) x c hc
        · exact hco x x'
    _ = 5 * n ^ 2 * E := by
        simp only [sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul]; ring

end Marginals.Full
