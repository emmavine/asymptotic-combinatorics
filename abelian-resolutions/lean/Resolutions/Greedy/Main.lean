module

public import Resolutions.Steps
public import Groups.Greedy.Main

/-!
# The greedy procedure with `4 M` resources and weights `1 / D` (`GreedyM`)

The processes `Par.many` and `Par.stay` of `Groups/` are used without change; only the numbers differ.
-/

@[expose] public section

namespace Resolutions.GreedyMProof

open Finset Filter Schedules
open Groups
open Groups.Grd

theorem err_leM {t R η ω : ℝ} (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) (hη : η ≤ 1 / t ^ 190) (hω : ω ≤ 12 / t ^ 100) :
    1 / t ^ 25 + η / (1 / R) + 3 * (ω / (1 / R) ^ 3) ≤ 3 * (1 / t ^ 20) := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have tp : 0 < t := by linarith
  have Rp : 0 < R := by linarith
  have a1 : 1 / t ^ 25 ≤ 1 / t ^ 20 := t_div t1 (by norm_num)
  have a2 : η / (1 / R) ≤ 1 / t ^ 20 := by
    rw [div_div_eq_mul_div, div_one]
    calc η * R ≤ 1 / t ^ 190 * t := mul_le_mul hη (by simpa using R_pow R10 hR (k := 1) (by norm_num)) Rp.le (by positivity)
      _ = 1 / t ^ 189 := by rw [pow_succ t 189]; field_simp
      _ ≤ _ := t_div t1 (by norm_num)
  have a3 : 3 * (ω / (1 / R) ^ 3) ≤ 1 / t ^ 20 := by
    have e : ω / (1 / R) ^ 3 = ω * R ^ 3 := by rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    rw [e]
    calc 3 * (ω * R ^ 3) ≤ 3 * (12 / t ^ 100 * t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hω (R_pow R10 hR (by norm_num)) (by positivity) (by positivity)
      _ = 36 * (1 / t ^ 99) := by rw [pow_succ t 99]; field_simp; norm_num
      _ ≤ t * (1 / t ^ 99) := mul_le_mul_of_nonneg_right (le_trans (by norm_num) t0) (by positivity)
      _ = 1 / t ^ 98 := by rw [pow_succ t 98]; field_simp
      _ ≤ _ := t_div t1 (by norm_num)
  linarith

theorem stay_numM {t R η ω : ℝ} (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) (hη : η ≤ 1 / t ^ 190) (hω : ω ≤ 12 / t ^ 100) :
    (1 / t ^ 20 + (1 / t ^ 25 + η / (1 / R) + 3 * (ω / (1 / R) ^ 3))) * ((1 / R)⁻¹) ^ 48 ≤ 1 / (2 * R) := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have tp : 0 < t := by linarith
  have Rp : 0 < R := by linarith
  have e := err_leM R10 hR hη hω
  rw [one_div R, inv_inv] at *
  calc _ ≤ 4 * (1 / t ^ 20) * R ^ 48 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * R ^ 48 * (2 * R) = 8 * R ^ 49 := by ring
        _ ≤ R * R ^ 49 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = R ^ 50 := by ring
        _ ≤ t := R_pow R10 hR (by norm_num)
        _ ≤ 1 * t ^ 20 := by rw [one_mul]; exact le_self_pow₀ t1 (by norm_num)

theorem small_numM {t R η ω : ℝ} (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) (hη0 : 0 ≤ η) (hη : η ≤ 1 / t ^ 190)
    (hω : ω ≤ 12 / t ^ 100) : 1 / (2 * R) + 1 / t ^ 25 + 3 * (ω / (1 / R) ^ 3) ≤ 1 := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have e := err_leM R10 hR hη hω
  have a1 : 0 ≤ η / (1 / R) := div_nonneg hη0 (by positivity)
  have a2 : 1 / (2 * R) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a3 : 1 / t ^ 20 ≤ 1 / 10 := by
    refine one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith) (le_self_pow₀ t1 (by norm_num)))
  linarith

/-- The logarithm of the bound of the probability of one result. -/
theorem log_boundM {M D ν Λ θ β η ω : ℝ} {N ℓ : ℕ} (M0 : 0 < M) (Mν : M ≤ ν) (lM : Real.log M ≤ 2 * Λ)
    (lD : Real.log D ≤ Λ) (lMD : 1 ≤ Real.log M + Real.log D) (Λ1 : 1 ≤ Λ) (β0 : 0 < β) (βθ : β ≤ θ) (θ1 : θ ≤ 1)
    (βM : 1 ≤ β * M) (hη : η = 1 / ((1 + β) * M)) (ω0 : 0 < ω) (hω : Real.log ω ≤ θ - Real.log D)
    (hN : (N : ℝ) * η ≤ 1) (hp : ∀ j ≤ N, 0 < pj η j) (hℓ : M * (1 - 3 * θ) ≤ ℓ) :
    Real.log ((η * ω) ^ ℓ * (N.factorial : ℝ) * ∏ j ∈ range N, ((pj η j)⁻¹) ^ 4) ≤
      -(M * (Real.log D - 3)) + 25 * θ * ν * Λ - Real.log 2 := by
  have θ0 : 0 < θ := β0.trans_le βθ
  have β1 : β ≤ 1 := βθ.trans θ1
  have η0 : 0 < η := by rw [hη]; positivity
  have fac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have pr0 : ∀ j ∈ range N, (0 : ℝ) < ((pj η j)⁻¹) ^ 4 := fun j hj => pow_pos (inv_pos.2 (hp j (mem_range.1 hj).le)) 4
  rw [Real.log_mul (by positivity) (prod_pos pr0).ne', Real.log_mul (by positivity) fac.ne', Real.log_pow,
    Real.log_mul η0.ne' ω0.ne', Real.log_prod fun j hj => (pr0 j hj).ne']
  have M1 : 1 ≤ M := by
    have := mul_le_mul_of_nonneg_right β1 M0.le
    linarith
  have lM0 : 0 ≤ Real.log M := Real.log_nonneg M1
  have lη : Real.log η ≤ -Real.log M := by
    rw [hη, one_div, Real.log_inv, Real.log_mul (by positivity) M0.ne']
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + β)]
  have t1 : (ℓ : ℝ) * (Real.log η + Real.log ω) ≤
      -(M * (Real.log M + Real.log D)) + M * θ + 9 * (M * θ * Λ) := by
    have a : (ℓ : ℝ) * (Real.log η + Real.log ω) ≤ ℓ * (θ - (Real.log M + Real.log D)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have b : (ℓ : ℝ) * (θ - (Real.log M + Real.log D)) ≤ M * (1 - 3 * θ) * (θ - (Real.log M + Real.log D)) :=
      mul_le_mul_of_nonpos_right hℓ (by linarith)
    have c : 0 ≤ M * θ * θ := by positivity
    have d : M * θ * (Real.log M + Real.log D) ≤ M * θ * (3 * Λ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have NM : (N : ℝ) ≤ (1 + β) * M := by
    rw [hη, mul_one_div, div_le_one (by positivity)] at hN; exact hN
  have t2 : Real.log (N.factorial : ℝ) ≤ (1 + β) * M * (Real.log M + 2 * β - 1) + Real.log M + 2 * β := by
    refine (log_fact N).trans ?_
    have l : Real.log ((N : ℝ) + 1) ≤ Real.log M + 2 * β := by
      have a : (N : ℝ) + 1 ≤ (1 + 2 * β) * M := by linarith
      refine (Real.log_le_log (by positivity) a).trans ?_
      rw [Real.log_mul (by positivity) M0.ne']
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * β)]
    have a : ((N : ℝ) + 1) * Real.log (N + 1) ≤ (N + 1) * (Real.log M + 2 * β) :=
      mul_le_mul_of_nonneg_left l (by positivity)
    have q : 0 ≤ Real.log M + 2 * β - 1 := by
      have : 1 ≤ Real.log M + 2 * β := by
        have e : Real.log ((N : ℝ) + 1) ≤ Real.log M + 2 * β := l
        rcases le_or_gt 1 (Real.log M) with h | h
        · linarith
        have m3 : M < 3 := by
          have := (Real.log_lt_iff_lt_exp M0).1 h
          linarith [Real.exp_one_lt_d9]
        have b3 : 1 / 3 < β := by
          have h' := mul_lt_mul_of_pos_left m3 β0
          linarith
        have lm : 0 ≤ Real.log M := lM0
        have m1 : Real.log M ≥ 1 - 1 / M := Real.one_sub_inv_le_log_of_pos M0 |>.trans_eq' (by rw [one_div])
        have inv : 1 / M ≤ β := by
          rw [div_le_iff₀ M0]; exact βM
        linarith
      linarith
    have b : (N : ℝ) * (Real.log M + 2 * β - 1) ≤ (1 + β) * M * (Real.log M + 2 * β - 1) :=
      mul_le_mul_of_nonneg_right NM q
    linarith
  have t3 : ∑ j ∈ range N, Real.log (((pj η j)⁻¹) ^ 4) ≤ 4 * ((1 + β) * M) := by
    have a := sum_log η0.le hp
    have b : ∑ j ∈ range N, Real.log (((pj η j)⁻¹) ^ 4) = 4 * ∑ j ∈ range N, Real.log (pj η j)⁻¹ := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [Real.log_pow]; norm_num
    rw [b]
    have c : ∑ j ∈ range N, Real.log (pj η j)⁻¹ ≤ (1 + β) * M := by
      have e : (1 + β) * M * η = 1 := by rw [hη]; field_simp
      have := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (1 + β) * M)
      rw [← mul_assoc, e, one_mul, mul_one] at this; exact this
    linarith
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have ν0 : 0 < ν := M0.trans_le Mν
  have θM : 1 ≤ θ * M := βM.trans (mul_le_mul_of_nonneg_right βθ M0.le)
  have θν : θ * M ≤ θ * ν := mul_le_mul_of_nonneg_left Mν θ0.le
  set X := θ * ν * Λ with hX
  have u0 : θ * ν ≤ X := le_mul_of_one_le_right (by positivity) Λ1
  have u1 : M * θ ≤ X := by linarith
  have u2 : M * θ * Λ ≤ X := by
    have := mul_le_mul_of_nonneg_right θν (show 0 ≤ Λ by linarith)
    linarith
  have bM : β * M ≤ θ * M := mul_le_mul_of_nonneg_right βθ M0.le
  have u3 : β * M * Real.log M ≤ 2 * X := by
    have a := mul_le_mul (bM.trans θν) lM lM0 (by positivity)
    linarith
  have u4 : β * M ≤ X := by linarith
  have u5 : β * M * β ≤ X := (mul_le_of_le_one_right (by positivity) β1).trans u4
  have u6 : Λ ≤ X := le_mul_of_one_le_left (by linarith) (θM.trans θν)
  have u7 : β ≤ 1 := β1
  have u8 : 1 ≤ X := (θM.trans θν).trans u0
  have expand : (1 + β) * M * (Real.log M + 2 * β - 1) + 4 * ((1 + β) * M) =
      M * Real.log M + 3 * M + β * M * Real.log M + 5 * (β * M) + 2 * (β * M * β) := by ring
  have e1 : -(M * (Real.log M + Real.log D)) = -(M * Real.log M) - M * Real.log D := by ring
  have e2 : -(M * (Real.log D - 3)) = -(M * Real.log D) + 3 * M := by ring
  have e3 : 25 * θ * ν * Λ = 25 * X := by rw [hX]; ring
  rw [e2, e3]
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem greedyM : GreedyM := by
  classical
  intro a ha
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev ha)
  refine ⟨25, n₀, ?_⟩
  intro n hn V F τ _ _ _ _ _ X w θ M D T m hθ hθ1 hM1 hM2 hD1 hD2 hV1 hV2 hw hd hτ hS
  obtain ⟨n0, l2, hR⟩ := hn₀ n hn
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have β0 : 0 < bb a n := bb_pos n0
  generalize hβ : bb a n = β at *
  -- the variables `t` and `R`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (n : ℝ) ^ (1 / 100 : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = 10 / β := ⟨_, rfl⟩
  rw [← ht, ← hRd] at hR
  have θ0 : 0 < θ := β0.trans_le hθ
  have θ2 : θ ≤ 1 / 2 := by nlinarith
  have βR : β = 10 / R := by rw [hRd]; field_simp
  have β1 : β ≤ 1 := by linarith
  have R10 : 10 ≤ R := by rw [hRd, le_div_iff₀ β0]; linarith
  have Rp : 0 < R := by linarith
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have tp : 0 < t := by linarith
  have Rt : R ≤ t := by simpa using R_pow R10 hR (k := 1) (by norm_num)
  have pw : ∀ (k : ℕ) (x : ℝ), x = k / 100 → (n : ℝ) ^ x = t ^ k := by
    intro k x hx
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul np.le, hx]; congr 1; ring
  have nt : (n : ℝ) = t ^ 100 := by rw [← pw 100 1 (by norm_num), Real.rpow_one]
  have nt2 : (n : ℝ) ^ 2 = t ^ 200 := by rw [nt, ← pow_mul]
  have nt3 : (n : ℝ) ^ 3 = t ^ 300 := by rw [nt, ← pow_mul]
  have n7 : (n : ℝ) ^ (7 / 10 : ℝ) = t ^ 70 := pw 70 _ (by norm_num)
  have n25 : (n : ℝ) ^ (-(1 / 4) : ℝ) = 1 / t ^ 25 := by
    rw [Real.rpow_neg np.le, pw 25 (1 / 4) (by norm_num), one_div]
  have M19 : t ^ 190 ≤ M := by
    have e : (n : ℝ) ^ (19 / 10 : ℝ) = t ^ 190 := pw 190 _ (by norm_num)
    rwa [e] at hM1
  have M2 : M ≤ t ^ 200 := nt2 ▸ hM2
  have ν0 : (0 : ℝ) < M := (pow_pos tp 190).trans_le M19
  have D0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD1
  -- the parameters
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((1 + β) * M) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = (1 + θ) / D := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ω0 : 0 < ω := by rw [hω]; positivity
  have η1 : η ≤ 1 / t ^ 190 := by
    rw [hη]
    exact one_div_le_one_div_of_le (by positivity) (M19.trans (le_mul_of_one_le_left ν0.le (by linarith)))
  have ω1 : ω ≤ 12 / t ^ 100 := by
    rw [hω, ← nt, div_le_div_iff₀ D0 np]
    have a := mul_le_mul_of_nonneg_right (show 1 + θ ≤ 3 / 2 by linarith) np.le
    linarith
  have ηR : η ≤ 1 / R / 2 := by
    refine η1.trans ?_
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc R * 2 ≤ t * t := mul_le_mul Rt (by linarith) (by norm_num) tp.le
      _ = t ^ 2 := by ring
      _ ≤ t ^ 190 := pow_le_pow_right₀ t1 (by norm_num)
  have R1 : 1 / R ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) R10
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊(1 - 1 / R) / η⌋₊ := ⟨_, rfl⟩
  have N1 : (N : ℝ) * η ≤ 1 - 1 / R := by
    rw [hN, ← le_div_iff₀ η0]; exact Nat.floor_le (div_nonneg (by linarith) η0.le)
  have N2 : pj η N ≤ 2 * (1 / R) := by
    have := Nat.lt_floor_add_one ((1 - 1 / R) / η)
    rw [← hN, div_lt_iff₀ η0] at this
    unfold pj
    linarith [show (0 : ℝ) < 1 / R by positivity]
  let S' : Option τ → Finset V := fun s => s.elim univ T
  let m' : Option τ → ℝ := fun s => s.elim (4 * M) m
  have vne : Nonempty V := by
    refine Fintype.card_pos_iff.1 ?_
    have : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by nlinarith) hV1
    exact_mod_cast this
  have m70 : ∀ s, t ^ 70 ≤ m' s := by
    intro s
    rcases s with _ | s
    · change t ^ 70 ≤ 4 * M
      linarith [pow_le_pow_right₀ t1 (show 70 ≤ 190 by norm_num), pow_pos tp 190]
    · rw [← n7]; exact (hS s).2.1
  have P : Par X w S' m' η ω (1 / t ^ 70) (1 / t ^ 25) (1 / (2 * R)) (1 / R) N :=
    { w0 := fun f => (hw f).1
      η0 := η0
      hw := fun f => by rw [hω]; exact (hw f).2
      hd := fun u => by
        rw [← n25]
        refine le_trans (le_of_eq ?_) (hd u)
        congr 2
        rw [sum_filter]
        refine sum_congr rfl fun f _ => ?_
        by_cases q : ∃ i, X.inc f i = u
        · rw [if_pos q, if_pos ((mem_vs X).2 q)]
        · rw [if_neg q, if_neg fun z => q ((mem_vs X).1 z)]
      ωκ := by
        refine ω1.trans ?_
        calc 12 / t ^ 100 ≤ t / t ^ 100 := div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / t ^ 99 := by rw [pow_succ t 99]; field_simp
          _ ≤ _ := t_div t1 (by norm_num)
      κ0 := by positivity
      m0 := fun s => (pow_pos tp 70).trans_le (m70 s)
      mκ := fun s => by rw [one_div]; exact inv_anti₀ (by positivity) (m70 s)
      mS := fun s => by
        rcases s with _ | s
        · change ((univ : Finset V).card : ℝ) ≤ 4 * M
          rw [card_univ]; exact hV2
        · exact (hS s).1
      ps0 := by positivity
      ps1 := by linarith
      hη := ηR
      hN := N1
      δ0 := by positivity
      small := small_numM R10 hR η0.le η1 ω1
      tot := ⟨none, rfl, by
        change η * (1 + 1 / t ^ 25 + 1 / (2 * R)) * ((1 + 1 / (2 * R)) * (4 * M)) ≤ 4
        have a1 := tot_num R10 hR
        rw [← βR] at a1
        have e : η * ((1 + β) * M) = 1 := by rw [hη]; field_simp
        calc _ = 4 * (η * M) * ((1 + 1 / t ^ 25 + 1 / (2 * R)) * (1 + 1 / (2 * R))) := by ring
          _ ≤ 4 * (η * M) * (1 + β) := mul_le_mul_of_nonneg_left a1 (by positivity)
          _ = 4 * (η * ((1 + β) * M)) := by ring
          _ = 4 := by rw [e, mul_one]⟩ }
  -- the procedure succeeds with probability at least one half
  have NN : (N : ℝ) ≤ 2 * t ^ 200 := by
    have a1 : (N : ℝ) * η ≤ 1 := by linarith [show (0 : ℝ) < 1 / R by positivity]
    rw [hη, mul_one_div, div_le_one (by positivity)] at a1
    refine a1.trans ?_
    exact mul_le_mul (by linarith) M2 ν0.le (by norm_num)
  have good := (P.stay ω0.le (by positivity : (0 : ℝ) ≤ 1 / t ^ 20) (stay_numM R10 hR η1 ω1)).trans
    (fail_small t0 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (by
      rw [Fintype.card_sum, Fintype.card_option]
      push_cast
      replace hV2 : (Fintype.card V : ℝ) ≤ 4 * t ^ 200 := hV2.trans (by linarith)
      rw [nt3] at hτ
      linarith [pow_le_pow_right₀ t1 (show 200 ≤ 300 by norm_num), one_le_pow₀ t1 (n := 300)])
      (by linarith [one_le_pow₀ t1 (n := 200)]) (expo R10 hR))
  -- the size of the matchings
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌊M * (1 - 2 * θ)⌋₊ := ⟨_, rfl⟩
  have ℓ1 : (ℓ : ℝ) ≤ M * (1 - 2 * θ) := by
    rw [hℓ]; exact Nat.floor_le (mul_nonneg ν0.le (by linarith))
  have βν : 1 ≤ β * M := by
    rw [βR, div_mul_eq_mul_div, le_div_iff₀ Rp, one_mul]
    calc R ≤ t := Rt
      _ ≤ t ^ 190 := le_self_pow₀ t1 (by norm_num)
      _ ≤ _ := by linarith [pow_pos tp 190]
  have ℓ2 : M * (1 - 3 * θ) ≤ ℓ := by
    have := Nat.lt_floor_add_one (M * (1 - 2 * θ))
    rw [← hℓ] at this
    nlinarith [mul_le_mul_of_nonneg_right hθ ν0.le]
  have small2 : (1 + 1 / (2 * R)) * pj η N ≤ β / 2 := by
    have r : 1 / (2 * R) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc _ ≤ 2 * (2 * (1 / R)) := mul_le_mul (by linarith) N2 (Par.ps0 P |>.le.trans (P.pj_ge le_rfl)) (by norm_num)
      _ ≤ _ := by rw [βR]; have : (0 : ℝ) < 1 / R := by positivity
                  have e : 10 / R / 2 = 5 * (1 / R) := by ring
                  rw [e]; linarith
  have hmany := P.many (s₀ := none) ω0.le (by
      calc η * ω ≤ 1 / t ^ 190 * (12 / t ^ 100) := mul_le_mul η1 ω1 ω0.le (by positivity)
        _ ≤ 1 * 1 := by
            refine mul_le_mul ?_ ?_ (by positivity) zero_le_one
            · rw [div_le_one (by positivity)]; exact one_le_pow₀ t1
            · rw [div_le_one (by positivity)]; exact le_trans (by linarith : (12 : ℝ) ≤ t) (le_self_pow₀ t1 (by norm_num))
        _ = 1 := one_mul 1) good rfl (ℓ := ℓ) (by
      change 4 * (ℓ : ℝ) + (1 + 1 / (2 * R)) * (4 * M) * pj η N ≤ _
      refine le_trans ?_ hV1
      have := mul_le_mul_of_nonneg_left small2 (by positivity : 0 ≤ 4 * M)
      nlinarith [mul_le_mul_of_nonneg_right hθ ν0.le])
  obtain ⟨𝓜, h1, h2⟩ := hmany
  refine ⟨𝓜, ?_, fun Q hQ => ?_⟩
  · have lM : Real.log M ≤ 2 * Real.log n := by
      have h := Real.log_le_log ν0 hM2
      rw [Real.log_pow] at h
      exact_mod_cast h
    have lD : Real.log D ≤ Real.log n := Real.log_le_log D0 hD2
    have lMD : 1 ≤ Real.log M + Real.log D := by
      rw [← Real.log_mul ν0.ne' D0.ne', Real.le_log_iff_exp_le (mul_pos ν0 D0)]
      have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have m3 : (3 : ℝ) ≤ M := by
        have : t ≤ t ^ 190 := le_self_pow₀ t1 (by norm_num)
        have : (3 : ℝ) ≤ t := le_trans (by norm_num) t0
        linarith
      have d1 : 1 ≤ D := by
        have n8 : (8 : ℝ) ≤ n := by
          rw [nt]
          exact le_trans (le_trans (by norm_num) t0) (le_self_pow₀ t1 (by norm_num))
        linarith
      have := mul_le_mul m3 d1 zero_le_one ν0.le
      linarith
    have lb := log_boundM (M := M) (D := D) (ν := (n : ℝ) ^ 2) (Λ := Real.log n) (θ := θ) (β := β) (η := η) (ω := ω)
      (N := N) (ℓ := ℓ) ν0 hM2 lM lD lMD (by linarith) β0 hθ (by linarith) βν hη ω0 (by
        rw [hω, Real.log_div (by positivity) D0.ne']
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ)])
      (by linarith [show (0 : ℝ) < 1 / R by positivity]) (fun j hj => P.ps0.trans_le (P.pj_ge hj)) ℓ2
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (η * ω) ^ ℓ * (N.factorial : ℝ) * ∏ j ∈ range N, ((pj η j)⁻¹) ^ 4 := ⟨_, rfl⟩
    rw [← hB] at h1 lb
    have B0 : 0 < B := by
      rw [hB]
      have : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
      have q : 0 < ∏ j ∈ range N, ((pj η j)⁻¹) ^ 4 :=
        prod_pos fun j hj => pow_pos (inv_pos.2 (P.ps0.trans_le (P.pj_ge (mem_range.1 hj).le))) 4
      positivity
    refine le_of_mul_le_mul_right (le_trans ?_ h1) B0
    rw [← Real.exp_log B0, ← Real.exp_add]
    calc _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · obtain ⟨g1, g2, g3, g4⟩ := h2 Q hQ
    refine ⟨g1, ?_, g3, fun s M hM hu => ?_⟩
    · have : (ℓ : ℝ) ≤ Q.card := by exact_mod_cast g2
      refine le_trans ?_ (ℓ2.trans this)
      exact mul_le_mul_of_nonneg_left (by linarith) ν0.le
    · have c1 : (M.card : ℝ) ≤ ((univ.filter fun u => u ∈ S' (some s) ∧ ¬X.Covers Q u).card : ℝ) :=
        Nat.cast_le.2 (card_le_card fun u hu' => mem_filter.2 ⟨mem_univ _, hM hu', hu u hu'⟩)
      refine c1.trans ((g4 (some s)).trans ?_)
      change (1 + 1 / (2 * R)) * m s * pj η N ≤ _
      have mp : 0 ≤ m s := (pow_pos tp 70).le.trans (m70 (some s))
      calc _ = m s * ((1 + 1 / (2 * R)) * pj η N) := by ring
        _ ≤ m s * (β / 2) := mul_le_mul_of_nonneg_left small2 mp
        _ = _ := by ring

end Resolutions.GreedyMProof

namespace Resolutions.GreedyMProof

theorem stepGreedy : Resolutions.StepGreedy := fun _ => greedyM

end Resolutions.GreedyMProof
