module

public import Groups.Greedy.Numbers

/-!
# The greedy matching

`Greedy` (statement in `Steps.lean`): the random greedy procedure with `p_* = β / 10`, `β = n ^ (-20 a)`, in the hypergraph of
the unused resources. All the powers of `n` are written with `t = n ^ (1 / 100)` and `R = 10 / β`, where `R ^ 60 ≤ t`.
-/

@[expose] public section

namespace Groups.Grd

open Finset Filter Schedules

/-! ## Elementary inequalities -/

section Num

variable {t R : ℝ}

theorem t_big (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) : (10 : ℝ) ^ 60 ≤ t :=
  (pow_le_pow_left₀ (by norm_num) R10 60).trans hR

theorem R_pow (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) {k : ℕ} (hk : k ≤ 60) : R ^ k ≤ t :=
  (pow_le_pow_right₀ (by linarith) hk).trans hR

theorem t_div (t1 : 1 ≤ t) {i j : ℕ} (h : i ≤ j) : 1 / t ^ j ≤ 1 / t ^ i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ t1 h)

/-- The probability that some coordinate leaves its interval. -/
theorem fail_small (t0 : (10 : ℝ) ^ 60 ≤ t) {c N y : ℝ} (N0 : 0 ≤ N) (hc : c ≤ 6 * t ^ 300)
    (hN : N ≤ 3 * t ^ 200) (hy : t ^ 20 ≤ y) : c * N * (2 * Real.exp (-y)) ≤ 1 / 2 := by
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have tp : 0 < t := by linarith
  have e1 : t ^ 519 ≤ Real.exp (t ^ 20) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (t ^ 20) (by positivity) 26)
    rw [le_div_iff₀ (by positivity), ← pow_mul]
    have f : ((Nat.factorial 26 : ℕ) : ℝ) ≤ t := by
      refine le_trans ?_ t0
      norm_num [Nat.factorial]
    calc t ^ 519 * (Nat.factorial 26 : ℝ) ≤ t ^ 519 * t := mul_le_mul_of_nonneg_left f (by positivity)
      _ = t ^ (20 * 26) := by rw [← pow_succ]
  have e2 : Real.exp (-y) ≤ (t ^ 519)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (e1.trans (Real.exp_le_exp.2 hy))
  calc c * N * (2 * Real.exp (-y)) ≤ (6 * t ^ 300) * (3 * t ^ 200) * (2 * (t ^ 519)⁻¹) := by
        refine mul_le_mul (mul_le_mul hc hN N0 (by positivity)) (by linarith) (by positivity) (by positivity)
    _ = 36 * (t ^ 19)⁻¹ := by
        have : t ^ 519 = t ^ 300 * t ^ 200 * t ^ 19 := by rw [← pow_add, ← pow_add]
        rw [this]; field_simp; norm_num
    _ ≤ 1 / 2 := by
        have : (72 : ℝ) ≤ t ^ 19 := (by linarith : (72 : ℝ) ≤ t).trans (le_self_pow₀ t1 (by norm_num))
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

theorem expo (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) :
    t ^ 20 ≤ min ((1 / t ^ 20) ^ 2 / (4 * (384 * (1 / t ^ 70) / (1 / R) ^ 4)))
      ((1 / t ^ 20) / (2 * (4 * (1 / t ^ 70) / (1 / R) ^ 3))) := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have tp : 0 < t := by linarith
  have Rp : 0 < R := by linarith
  refine le_min ?_ ?_
  · have e : (1 / t ^ 20) ^ 2 / (4 * (384 * (1 / t ^ 70) / (1 / R) ^ 4)) = t ^ 30 / (1536 * R ^ 4) := by
      have : t ^ 70 = t ^ 40 * t ^ 30 := by rw [← pow_add]
      have h2 : (t ^ 20) ^ 2 = t ^ 40 := by rw [← pow_mul]
      rw [this, div_pow, h2]; field_simp; norm_num
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : 1536 * R ^ 4 ≤ t ^ 10 := by
      calc 1536 * R ^ 4 ≤ R ^ 4 * R ^ 4 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := pow_le_pow_left₀ (by norm_num) R10 4
            linarith
        _ = R ^ 8 := by rw [← pow_add]
        _ ≤ t := R_pow R10 hR (by norm_num)
        _ ≤ t ^ 10 := le_self_pow₀ t1 (by norm_num)
    calc t ^ 20 * (1536 * R ^ 4) ≤ t ^ 20 * t ^ 10 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t ^ 30 := by rw [← pow_add]
  · have e : (1 / t ^ 20) / (2 * (4 * (1 / t ^ 70) / (1 / R) ^ 3)) = t ^ 50 / (8 * R ^ 3) := by
      have : t ^ 70 = t ^ 20 * t ^ 50 := by rw [← pow_add]
      rw [this]; field_simp; norm_num
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : 8 * R ^ 3 ≤ t ^ 30 := by
      calc 8 * R ^ 3 ≤ R * R ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = R ^ 4 := by ring
        _ ≤ t := R_pow R10 hR (by norm_num)
        _ ≤ t ^ 30 := le_self_pow₀ t1 (by norm_num)
    calc t ^ 20 * (8 * R ^ 3) ≤ t ^ 20 * t ^ 30 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t ^ 50 := by rw [← pow_add]

variable {η ω : ℝ}

/-- The errors of the drift. -/
theorem err_le (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) (hη : η ≤ 1 / t ^ 200) (hω : ω ≤ 2 / t ^ 100) :
    1 / t ^ 25 + η / (1 / R) + 3 * (ω / (1 / R) ^ 3) ≤ 3 * (1 / t ^ 20) := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have tp : 0 < t := by linarith
  have Rp : 0 < R := by linarith
  have a1 : 1 / t ^ 25 ≤ 1 / t ^ 20 := t_div t1 (by norm_num)
  have a2 : η / (1 / R) ≤ 1 / t ^ 20 := by
    rw [div_div_eq_mul_div, div_one]
    calc η * R ≤ 1 / t ^ 200 * t := mul_le_mul hη (by simpa using R_pow R10 hR (k := 1) (by norm_num)) Rp.le (by positivity)
      _ = 1 / t ^ 199 := by rw [pow_succ t 199]; field_simp
      _ ≤ _ := t_div t1 (by norm_num)
  have a3 : 3 * (ω / (1 / R) ^ 3) ≤ 1 / t ^ 20 := by
    have e : ω / (1 / R) ^ 3 = ω * R ^ 3 := by rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    rw [e]
    calc 3 * (ω * R ^ 3) ≤ 3 * (2 / t ^ 100 * t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hω (R_pow R10 hR (by norm_num)) (by positivity) (by positivity)
      _ = 6 * (1 / t ^ 99) := by rw [pow_succ t 99]; field_simp; norm_num
      _ ≤ t * (1 / t ^ 99) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / t ^ 98 := by rw [pow_succ t 98]; field_simp
      _ ≤ _ := t_div t1 (by norm_num)
  linarith

theorem stay_num (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) (hη : η ≤ 1 / t ^ 200) (hω : ω ≤ 2 / t ^ 100) :
    (1 / t ^ 20 + (1 / t ^ 25 + η / (1 / R) + 3 * (ω / (1 / R) ^ 3))) * ((1 / R)⁻¹) ^ 48 ≤ 1 / (2 * R) := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have tp : 0 < t := by linarith
  have Rp : 0 < R := by linarith
  have e := err_le R10 hR hη hω
  rw [one_div R, inv_inv] at *
  calc _ ≤ 4 * (1 / t ^ 20) * R ^ 48 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * R ^ 48 * (2 * R) = 8 * R ^ 49 := by ring
        _ ≤ R * R ^ 49 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = R ^ 50 := by ring
        _ ≤ t := R_pow R10 hR (by norm_num)
        _ ≤ 1 * t ^ 20 := by rw [one_mul]; exact le_self_pow₀ t1 (by norm_num)

theorem small_num (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) (hη0 : 0 ≤ η) (hη : η ≤ 1 / t ^ 200) (hω : ω ≤ 2 / t ^ 100) :
    1 / (2 * R) + 1 / t ^ 25 + 3 * (ω / (1 / R) ^ 3) ≤ 1 := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have e := err_le R10 hR hη hω
  have a1 : 0 ≤ η / (1 / R) := div_nonneg hη0 (by positivity)
  have a2 : 1 / (2 * R) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a3 : 1 / t ^ 20 ≤ 1 / 10 := by
    refine one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith) (le_self_pow₀ t1 (by norm_num)))
  linarith

theorem tot_num (R10 : 10 ≤ R) (hR : R ^ 60 ≤ t) :
    (1 + 1 / t ^ 25 + 1 / (2 * R)) * (1 + 1 / (2 * R)) ≤ 1 + 10 / R := by
  have t0 := t_big R10 hR
  have t1 : 1 ≤ t := le_trans (by norm_num) t0
  have Rp : 0 < R := by linarith
  have a : 1 / t ^ 25 ≤ 1 / R :=
    one_div_le_one_div_of_le Rp ((by simpa using R_pow R10 hR (k := 1) (by norm_num) : R ≤ t).trans (le_self_pow₀ t1 (by norm_num)))
  have b : 1 / (2 * R) = 1 / R / 2 := by field_simp
  have c : 10 / R = 10 * (1 / R) := by ring
  have d : 1 / R ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) R10
  have r0 : 0 < 1 / R := by positivity
  rw [b, c]
  generalize 1 / R = r at *
  calc _ ≤ (1 + r + r / 2) * (1 + r / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ _ := by nlinarith

end Num

theorem ev {a : ℝ} (ha : Small a) : ∀ᶠ n : ℕ in atTop,
    0 < n ∧ 2 ≤ Real.log n ∧ (10 / bb a n) ^ 60 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, Labels.log_ge 2, Labels.log_pow_mul_le ((10 : ℝ) ^ 60) 0 (x := 1200 * a) (y := 1 / 100)
    (by have := ha.2; norm_num at this ⊢; linarith)] with n n0 l h
  refine ⟨n0, l, le_trans (le_of_eq ?_) h⟩
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  unfold bb tt
  rw [pow_zero, mul_one, div_pow, ← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ (-a)), ← Real.rpow_mul np.le, div_eq_mul_inv,
    ← Real.rpow_neg np.le]
  congr 1
  push_cast; ring_nf

theorem bb_pos {a : ℝ} {n : ℕ} (n0 : 0 < n) : 0 < bb a n := by
  have : (0 : ℝ) < n := by exact_mod_cast n0
  unfold bb tt; positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem greedy : Greedy := by
  classical
  intro a ha
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev ha)
  refine ⟨25, n₀, ?_⟩
  intro n hn V F τ _ _ _ _ _ X w θ T m hθ hθ1 hV1 hV2 hw hd hτ hS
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
  have ν0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  -- the parameters
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((1 + β) * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = (1 + θ) / n := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ω0 : 0 < ω := by rw [hω]; positivity
  have η1 : η ≤ 1 / t ^ 200 := by
    rw [hη, ← nt2]
    exact one_div_le_one_div_of_le ν0 (le_mul_of_one_le_left ν0.le (by linarith))
  have ω1 : ω ≤ 2 / t ^ 100 := by
    rw [hω, ← nt]; exact div_le_div_of_nonneg_right (by linarith) np.le
  have ηR : η ≤ 1 / R / 2 := by
    refine η1.trans ?_
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc R * 2 ≤ t * t := mul_le_mul Rt (by linarith) (by norm_num) tp.le
      _ = t ^ 2 := by ring
      _ ≤ t ^ 200 := pow_le_pow_right₀ t1 (by norm_num)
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
  let m' : Option τ → ℝ := fun s => s.elim (4 * (n : ℝ) ^ 2) m
  have vne : Nonempty V := by
    refine Fintype.card_pos_iff.1 ?_
    have : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by nlinarith) hV1
    exact_mod_cast this
  have m70 : ∀ s, t ^ 70 ≤ m' s := by
    intro s
    rcases s with _ | s
    · change t ^ 70 ≤ 4 * (n : ℝ) ^ 2
      rw [nt2]; linarith [pow_le_pow_right₀ t1 (show 70 ≤ 200 by norm_num), pow_pos tp 200]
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
        calc 2 / t ^ 100 ≤ t / t ^ 100 := div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / t ^ 99 := by rw [pow_succ t 99]; field_simp
          _ ≤ _ := t_div t1 (by norm_num)
      κ0 := by positivity
      m0 := fun s => (pow_pos tp 70).trans_le (m70 s)
      mκ := fun s => by rw [one_div]; exact inv_anti₀ (by positivity) (m70 s)
      mS := fun s => by
        rcases s with _ | s
        · change ((univ : Finset V).card : ℝ) ≤ 4 * (n : ℝ) ^ 2
          rw [card_univ]; exact hV2
        · exact (hS s).1
      ps0 := by positivity
      ps1 := by linarith
      hη := ηR
      hN := N1
      δ0 := by positivity
      small := small_num R10 hR η0.le η1 ω1
      tot := ⟨none, rfl, by
        change η * (1 + 1 / t ^ 25 + 1 / (2 * R)) * ((1 + 1 / (2 * R)) * (4 * (n : ℝ) ^ 2)) ≤ 4
        have a1 := tot_num R10 hR
        rw [← βR] at a1
        have e : η * ((1 + β) * (n : ℝ) ^ 2) = 1 := by rw [hη]; field_simp
        calc _ = 4 * (η * (n : ℝ) ^ 2) * ((1 + 1 / t ^ 25 + 1 / (2 * R)) * (1 + 1 / (2 * R))) := by ring
          _ ≤ 4 * (η * (n : ℝ) ^ 2) * (1 + β) := mul_le_mul_of_nonneg_left a1 (by positivity)
          _ = 4 * (η * ((1 + β) * (n : ℝ) ^ 2)) := by ring
          _ = 4 := by rw [e, mul_one]⟩ }
  -- the procedure succeeds with probability at least one half
  have NN : (N : ℝ) ≤ 2 * t ^ 200 := by
    have a1 : (N : ℝ) * η ≤ 1 := by linarith [show (0 : ℝ) < 1 / R by positivity]
    rw [hη, mul_one_div, div_le_one (by positivity), nt2] at a1
    exact a1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have good := (P.stay ω0.le (by positivity : (0 : ℝ) ≤ 1 / t ^ 20) (stay_num R10 hR η1 ω1)).trans
    (fail_small t0 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (by
      rw [Fintype.card_sum, Fintype.card_option]
      push_cast
      rw [nt2] at hV2
      rw [nt3] at hτ
      linarith [pow_le_pow_right₀ t1 (show 200 ≤ 300 by norm_num), one_le_pow₀ t1 (n := 300)])
      (by linarith [one_le_pow₀ t1 (n := 200)]) (expo R10 hR))
  -- the size of the matchings
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌊(n : ℝ) ^ 2 * (1 - 2 * θ)⌋₊ := ⟨_, rfl⟩
  have ℓ1 : (ℓ : ℝ) ≤ (n : ℝ) ^ 2 * (1 - 2 * θ) := by
    rw [hℓ]; exact Nat.floor_le (mul_nonneg ν0.le (by linarith))
  have βν : 1 ≤ β * (n : ℝ) ^ 2 := by
    rw [βR, nt2, div_mul_eq_mul_div, le_div_iff₀ Rp, one_mul]
    calc R ≤ t := Rt
      _ ≤ t ^ 200 := le_self_pow₀ t1 (by norm_num)
      _ ≤ _ := by linarith [pow_pos tp 200]
  have ℓ2 : (n : ℝ) ^ 2 * (1 - 3 * θ) ≤ ℓ := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ 2 * (1 - 2 * θ))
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
      calc η * ω ≤ 1 / t ^ 200 * (2 / t ^ 100) := mul_le_mul η1 ω1 ω0.le (by positivity)
        _ ≤ 1 * 1 := by
            refine mul_le_mul ?_ ?_ (by positivity) zero_le_one
            · rw [div_le_one (by positivity)]; exact one_le_pow₀ t1
            · rw [div_le_one (by positivity)]; exact le_trans (by linarith : (2 : ℝ) ≤ t) (le_self_pow₀ t1 (by norm_num))
        _ = 1 := one_mul 1) good rfl (ℓ := ℓ) (by
      change 4 * (ℓ : ℝ) + (1 + 1 / (2 * R)) * (4 * (n : ℝ) ^ 2) * pj η N ≤ _
      refine le_trans ?_ hV1
      have := mul_le_mul_of_nonneg_left small2 (by positivity : 0 ≤ 4 * (n : ℝ) ^ 2)
      nlinarith [mul_le_mul_of_nonneg_right hθ ν0.le])
  obtain ⟨𝓜, h1, h2⟩ := hmany
  refine ⟨𝓜, ?_, fun Q hQ => ?_⟩
  · have lb := log_bound (ν := (n : ℝ) ^ 2) (Λ := Real.log n) (θ := θ) (β := β) (η := η) (ω := ω) (N := N) (ℓ := ℓ) ν0
      (by rw [Real.log_pow]; push_cast; ring) (by linarith) β0 hθ (by linarith) βν hη ω0 (by
        rw [hω, Real.log_div (by positivity) np.ne']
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

theorem stepGreedy : StepGreedy := fun _ => greedy

end Groups.Grd
