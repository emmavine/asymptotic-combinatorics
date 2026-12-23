module

public import Mathlib

/-! # The scales -/

@[expose] public section

namespace Jackson
open Real

/-- Degree of the leftover graph for blocks of half-size `t`. -/
noncomputable def Dd (t : ℕ) : ℕ := ⌈(t : ℝ) ^ (1 / 20 : ℝ)⌉₊
/-- Degree of all reserves for blocks of half-size `t`. -/
noncomputable def gg (t : ℕ) : ℕ := ⌊(t : ℝ) ^ (1 / 100 : ℝ)⌋₊
/-- Number of matchings in a repair bundle. -/
noncomputable def lam (t : ℕ) : ℕ := ⌊(t : ℝ) ^ (1 / 200 : ℝ)⌋₊
/-- The next scale is `t / 2 ^ hh t`. -/
def hh (t : ℕ) : ℕ := Nat.log 2 t / 2
def nxt (t : ℕ) : ℕ := t / 2 ^ hh t

structure Scale (t : ℕ) (x : ℝ) : Prop where
  tx : (t : ℝ) = x ^ 200
  n1 : x ^ 100 / 2 ≤ nxt t
  n2 : (nxt t : ℝ) ≤ 2 * x ^ 100
  D0 : x ^ 10 ≤ Dd t
  D1 : (Dd t : ℝ) ≤ x ^ 10 + 1
  D2 : x ^ 5 / 2 ≤ Dd (nxt t)
  D3 : (Dd (nxt t) : ℝ) ≤ 2 * x ^ 5 + 1
  g1 : x ^ 2 - 1 ≤ gg t
  g2 : (gg t : ℝ) ≤ x ^ 2
  g3 : (gg (nxt t) : ℝ) ≤ 2 * x
  l1 : x - 1 ≤ lam t
  l2 : (lam t : ℝ) ≤ x
  v1 : ∀ v : ℝ, 0 ≤ v → v ≤ 2 * t + 2 → v ^ (1 / 100 : ℝ) ≤ 2 * x ^ 2
  v2 : ∀ v : ℝ, 0 ≤ v → v ≤ 2 * t + 2 → v ^ (1 / 100 / 2 : ℝ) ≤ 2 * x
  v3 : ∀ v : ℝ, (2 : ℝ) * t ≤ v → x ^ 198 ≤ v ^ (1 - 1 / 100 : ℝ)

set_option maxRecDepth 20000 in
theorem scale_exists (X : ℝ) : ∃ S : ℕ, ∀ t : ℕ, S ≤ t → ∃ x : ℝ, X ≤ x ∧ 4 ≤ x ∧ Scale t x := by
  refine ⟨⌈(max X 4) ^ 200⌉₊ + 1, fun t ht => ?_⟩
  set Y := max X 4 with hY
  have Y4 : 4 ≤ Y := le_max_right _ _
  have t1 : Y ^ 200 ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ht)
  have t0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) t1
  obtain ⟨x, hx⟩ : ∃ x, x = (t:ℝ) ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have xp : ∀ k : ℕ, x ^ k = (t:ℝ) ^ ((k:ℝ) / 200) := fun k => by
    rw [hx, ← rpow_natCast, ← rpow_mul t0.le]; congr 1; ring
  have tx : (t:ℝ) = x ^ 200 := by rw [xp]; norm_num
  have Yx : Y ≤ x := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h x0.le (n := 200) (by norm_num)
    linarith
  have x4 : 4 ≤ x := Y4.trans Yx
  have pw : ∀ (a : ℝ) (k : ℕ) (r : ℝ), 0 ≤ a → r * k = 1 → (a ^ k) ^ r = a := fun a k r ha hr => by
    rw [← rpow_natCast, ← rpow_mul ha, mul_comm, hr, rpow_one]
  -- the next scale
  have tn0 : t ≠ 0 := by rintro rfl; simp at t0
  set L := Nat.log 2 t with hL
  have L1 : 2 ^ L ≤ t := Nat.pow_log_le_self 2 tn0
  have L2 : t < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  set P : ℝ := 2 ^ hh t with hP
  have P0 : 0 < P := by positivity
  have P1 : P ≤ x ^ 100 := by
    have h1 : (2:ℝ) ^ (2 * hh t) ≤ t := by
      refine le_trans (pow_le_pow_right₀ (by norm_num) ?_) (show (2:ℝ) ^ L ≤ t by exact_mod_cast L1)
      unfold hh; omega
    rw [mul_comm, pow_mul, tx, show x ^ 200 = (x ^ 100) ^ 2 from pow_mul x 100 2] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  have P2 : x ^ 100 ≤ 2 * P := by
    have h1 : (t:ℝ) ≤ 2 ^ (2 * (hh t + 1)) := by
      refine (show (t:ℝ) ≤ 2 ^ (L + 1) by exact_mod_cast L2.le).trans (pow_le_pow_right₀ (by norm_num) ?_)
      unfold hh; omega
    rw [mul_comm, pow_mul, tx, show x ^ 200 = (x ^ 100) ^ 2 from pow_mul x 100 2] at h1
    have h2 := le_of_sq_le_sq h1 (by positivity)
    have h3 : (2:ℝ) ^ (hh t + 1) = P * 2 := pow_succ 2 (hh t)
    rw [h3] at h2
    linarith
  have x100 : 4 ≤ x ^ 100 := x4.trans (le_self_pow₀ (by linarith) (by norm_num))
  have cp : ((2 ^ hh t : ℕ) : ℝ) = P := by push_cast; rfl
  have n2 : (nxt t : ℝ) ≤ 2 * x ^ 100 := by
    refine (Nat.cast_div_le).trans ?_
    rw [cp, div_le_iff₀ P0, tx]
    nlinarith [pow_pos x0 100, show x ^ 200 = x ^ 100 * x ^ 100 from pow_add x 100 100]
  have n1 : x ^ 100 / 2 ≤ nxt t := by
    have h1 : (t:ℝ) / P < nxt t + 1 := by
      rw [div_lt_iff₀ P0, ← cp]
      have := Nat.lt_div_mul_add (a := t) (b := 2 ^ hh t) (by positivity)
      have h2 : t < (nxt t + 1) * 2 ^ hh t := by unfold nxt; linarith
      exact_mod_cast h2
    have h2 : x ^ 100 ≤ t / P := by
      rw [le_div_iff₀ P0, tx, show x ^ 200 = x ^ 100 * x ^ 100 from pow_add x 100 100]
      exact mul_le_mul_of_nonneg_left P1 (by positivity)
    linarith
  have m0 : (0:ℝ) ≤ nxt t := Nat.cast_nonneg _
  have up : ∀ (r : ℝ) (k : ℕ), 0 ≤ r → r ≤ 1 → r * (100:ℕ) = k → (nxt t : ℝ) ^ r ≤ 2 * x ^ k := fun r k r0 r1 hk => by
    refine (rpow_le_rpow m0 n2 r0).trans ?_
    rw [mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by norm_num)
    · exact (rpow_le_rpow_of_exponent_le (by norm_num) r1).trans (le_of_eq (rpow_one 2))
    · rw [← rpow_natCast, ← rpow_mul x0.le, mul_comm, hk, rpow_natCast]
  have two : ∀ v : ℝ, 0 ≤ v → v ≤ 2 * t + 2 → ∀ (r : ℝ) (k : ℕ), 0 ≤ r → r ≤ 1 / 2 → r * (200:ℕ) = k → v ^ r ≤ 2 * x ^ k := fun v v0 hv r k r0 r1 hk => by
    have h1 : v ≤ 4 * x ^ 200 := by
      rw [← tx]
      have : (1:ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero tn0
      linarith
    refine (rpow_le_rpow v0 h1 r0).trans ?_
    rw [mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by norm_num)
    · refine (rpow_le_rpow_of_exponent_le (by norm_num) r1).trans (le_of_eq ?_)
      rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num]; exact pw 2 2 _ (by norm_num) (by norm_num)
    · rw [← rpow_natCast, ← rpow_mul x0.le, mul_comm, hk, rpow_natCast]
  refine ⟨x, (le_max_left _ _).trans Yx, x4, tx, n1, n2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v v0 hv => ?_, fun v v0 hv => ?_, fun v hv => ?_⟩
  · have e : (t:ℝ) ^ (1 / 20 : ℝ) = x ^ 10 := by rw [xp]; congr 1; norm_num
    rw [Dd, e]; exact Nat.le_ceil _
  · have e : (t:ℝ) ^ (1 / 20 : ℝ) = x ^ 10 := by rw [xp]; congr 1; norm_num
    rw [Dd, e]; exact (Nat.ceil_lt_add_one (by positivity)).le
  · refine le_trans ?_ (Nat.le_ceil _)
    have h1 := rpow_le_rpow (by positivity) n1 (show (0:ℝ) ≤ 1 / 20 by norm_num)
    refine le_trans ?_ h1
    rw [div_rpow (by positivity) (by norm_num)]
    have e : (x ^ 100) ^ (1 / 20 : ℝ) = x ^ 5 := by
      rw [show x ^ 100 = (x ^ 5) ^ 20 from pow_mul x 5 20]; exact pw _ 20 _ (by positivity) (by norm_num)
    rw [e]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1/20:ℝ) ≤ 1)).trans (le_of_eq (rpow_one 2))
  · have := up (1 / 20) 5 (by norm_num) (by norm_num) (by norm_num)
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  · have e : (t:ℝ) ^ (1 / 100 : ℝ) = x ^ 2 := by rw [xp]; congr 1; norm_num
    have := Nat.lt_floor_add_one ((t:ℝ) ^ (1 / 100 : ℝ))
    rw [gg, ← e]; linarith
  · have e : (t:ℝ) ^ (1 / 100 : ℝ) = x ^ 2 := by rw [xp]; congr 1; norm_num
    rw [← e]; exact Nat.floor_le (by positivity)
  · have := up (1 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
    rw [pow_one] at this
    exact (Nat.floor_le (by positivity)).trans this
  · have := Nat.lt_floor_add_one x
    rw [lam, ← hx]; linarith
  · rw [lam, ← hx]; exact Nat.floor_le x0.le
  · exact two v v0 hv _ 2 (by norm_num) (by norm_num) (by norm_num)
  · have := two v v0 hv (1 / 100 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    rwa [pow_one] at this
  · have h1 : (t:ℝ) ≤ v := by linarith
    refine le_trans (le_of_eq ?_) (rpow_le_rpow t0.le h1 (by norm_num))
    rw [xp]; congr 1; norm_num

end Jackson
