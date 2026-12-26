module

public import Schedules.Unions
public import Schedules.Statement2
public import Schedules.LotD4
public import Schedules.LotFTransfer

/-!
# Unions of rounds: the limit and the three theorems
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Sequential
open scoped Topology

/-! ## The sum of the terms -/

theorem eventually_log : ∀ᶠ n : ℕ in atTop, 100 * Real.log n ≤ 49 / 100 * Real.sqrt n * Real.log 2 ∧
    1000000 ≤ n := by
  have l := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have l2 := l.def (show (0 : ℝ) < 1 / 1000 by norm_num)
  filter_upwards [l2, eventually_ge_atTop 1000000] with n h hn
  refine ⟨?_, hn⟩
  simp only [Function.comp_apply] at h
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_natCast_nonneg n),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have s0 := Real.sqrt_nonneg (n : ℝ)
  have l20 : (693 : ℝ) / 1000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have := mul_le_mul_of_nonneg_left l20 s0
  linarith

theorem log_choose_low {n h0 : ℕ} (hn : 1000000 ≤ n) (lg : 100 * Real.log n ≤ 49 / 100 * Real.sqrt n * Real.log 2)
    {s : ℕ} (s1 : 1000 ≤ s) (lo : (499 : ℝ) / 1000 * s ≤ h0) (hh : 2 * h0 ≤ n) (hs : h0 ≤ s) :
    100 * Real.log n ≤ Real.log (n.choose h0) := by
  have nR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have sR : (1000 : ℝ) ≤ s := by exact_mod_cast s1
  have h0R : (499 : ℝ) ≤ h0 := by linarith
  have h00 : (0 : ℝ) < h0 := by linarith
  have h0n : h0 ≤ n := by omega
  have cp : (0 : ℝ) < n.choose h0 := by exact_mod_cast Nat.choose_pos h0n
  have ln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have sq := Real.mul_self_sqrt n0.le
  have s0 := Real.sqrt_nonneg (n : ℝ)
  rcases le_or_gt (s : ℝ) (Real.sqrt n) with c | c
  · have a : (n : ℝ) ^ h0 ≤ n.choose h0 * (h0 : ℝ) ^ h0 := by exact_mod_cast pow_le_choose_mul h0 n h0n
    have b := Real.log_le_log (pow_pos n0 _) a
    rw [Real.log_mul cp.ne' (pow_pos h00 _).ne', Real.log_pow, Real.log_pow] at b
    have d : Real.log h0 ≤ Real.log n / 2 := by
      have : (h0 : ℝ) ≤ Real.sqrt n := le_trans (by exact_mod_cast hs) c
      refine (Real.log_le_log h00 this).trans (le_of_eq ?_)
      rw [Real.log_sqrt n0.le]
    have e := mul_le_mul_of_nonneg_left d h00.le
    have f := mul_le_mul_of_nonneg_right h0R ln0
    linarith
  · have a : (2 : ℝ) ^ h0 ≤ n.choose h0 := by exact_mod_cast two_pow_le_choose h0 n hh
    have b := Real.log_le_log (by positivity) a
    rw [Real.log_pow] at b
    refine lg.trans (le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))) b)
    linarith

/-- The large sets. -/
theorem term_large {r n s : ℕ} (hr : 4 ≤ r) (hn : 1000000 ≤ n)
    (lg : 100 * Real.log n ≤ 49 / 100 * Real.sqrt n * Real.log 2) (s1 : 1000 ≤ s) (sn : s ≤ n) :
    term r n s ≤ 1 / (n : ℝ) ^ 2 := by
  have nR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have sR : (1000 : ℝ) ≤ s := by exact_mod_cast s1
  have rR : (4 : ℝ) ≤ r := by exact_mod_cast hr
  set b := s / 1000 with hb
  set h0 := (s - b + 1) / 2 with hh0
  have b1 : 1 ≤ b := by omega
  have h0j : h0 ≤ s / 2 := by omega
  have h0n : 2 * h0 ≤ n := by omega
  have h0p : 0 < h0 := by omega
  have bR : (b : ℝ) ≤ s / 1000 := by
    have : 1000 * b ≤ s := by omega
    have : (1000 : ℝ) * b ≤ s := by exact_mod_cast this
    linarith
  have lo : (499 : ℝ) / 1000 * s ≤ h0 := by
    have : s ≤ 2 * h0 + b := by omega
    have : (s : ℝ) ≤ 2 * h0 + b := by exact_mod_cast this
    linarith
  set C : ℝ := (n.choose h0 : ℝ) with hC
  have C0 : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos (by omega)
  set L := Real.log C with hL
  have L1 : 100 * Real.log n ≤ L := log_choose_low hn lg s1 lo h0n (by omega)
  have l2 : (693 : ℝ) / 1000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have L2 : (h0 : ℝ) * Real.log 2 ≤ L := by
    have a : (2 : ℝ) ^ h0 ≤ C := by rw [hC]; exact_mod_cast two_pow_le_choose h0 n h0n
    have := Real.log_le_log (by positivity) a
    rwa [Real.log_pow] at this
  have L3 : (34 : ℝ) / 100 * s ≤ L := by
    have := mul_le_mul lo l2 (by norm_num) (by positivity : (0 : ℝ) ≤ h0)
    linarith
  have L0 : 0 ≤ L := le_trans (by positivity) L3
  -- one round
  have one : qb n s ≤ (s + 1) * Real.exp (25 / 1000 * s) / C := by
    have each : ∀ k ∈ range (b + 1), (if Even (s - k) then
        (s.choose k : ℝ) * ((101 / 100) ^ ((s - k) / 2) / n.choose ((s - k) / 2)) else 0) ≤
        Real.exp (25 / 1000 * s) / C := by
      intro k hk
      have kb : k ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hk)
      split_ifs with e
      swap
      · positivity
      obtain ⟨j, hj⟩ := e
      have jj : (s - k) / 2 = j := by omega
      rw [jj]
      have h0j' : h0 ≤ j := by omega
      have jn : 2 * j ≤ n := by omega
      have mono : C ≤ n.choose j := by rw [hC]; exact_mod_cast choose_mono_half n h0 j h0j' jn
      have c1 : (s.choose k : ℝ) ≤ (101 / 100) ^ s * 100 ^ k := by
        have t : (1 / 100 : ℝ) ^ k * 1 ^ (s - k) * s.choose k ≤ (1 / 100 + 1) ^ s := by
          rw [add_pow]
          exact single_le_sum (f := fun m => (1 / 100 : ℝ) ^ m * 1 ^ (s - m) * s.choose m)
            (fun m _ => by positivity) (mem_range.2 (by omega))
        rw [one_pow, mul_one, show (1 / 100 + 1 : ℝ) = 101 / 100 by norm_num] at t
        have e1 : (1 / 100 : ℝ) ^ k * 100 ^ k = 1 := by rw [← mul_pow]; norm_num
        have := mul_le_mul_of_nonneg_right t (show (0 : ℝ) ≤ 100 ^ k by positivity)
        rwa [mul_right_comm, e1, one_mul] at this
      have c2 : (101 / 100 : ℝ) ^ j ≤ (101 / 100) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
      have e101 : (101 / 100 : ℝ) ≤ Real.exp (1 / 100) := by
        have := Real.add_one_le_exp (1 / 100 : ℝ); linarith
      have e100 : (100 : ℝ) ≤ Real.exp 5 := by
        have a : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [a]
        have b' : (27 / 10 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) b' 5)
      have tot : (s.choose k : ℝ) * (101 / 100) ^ j ≤ Real.exp (25 / 1000 * s) := by
        refine (mul_le_mul c1 c2 (by positivity) (by positivity)).trans ?_
        have p1 := pow_le_pow_left₀ (by norm_num) e101 s
        have p2 := pow_le_pow_left₀ (by norm_num) e100 k
        rw [← Real.exp_nat_mul] at p1 p2
        refine (mul_le_mul (mul_le_mul p1 p2 (by positivity) (Real.exp_pos _).le) p1 (by positivity)
          (by positivity)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : (k : ℝ) ≤ s / 1000 := le_trans (by exact_mod_cast kb) bR
        linarith
      rw [← mul_div_assoc]
      exact div_le_div₀ (Real.exp_pos _).le tot C0 mono
    unfold qb
    refine (sum_le_sum each).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (show b + 1 ≤ s + 1 by omega)
  -- the number of sets
  set d := s - s / 2 - h0 with hd
  have mid : ((2 * n).choose s : ℝ) ≤ (s + 1) * (C ^ 2 * (((n : ℝ) / h0) ^ d) ^ 2) := by
    have a : ((2 * n).choose s : ℝ) ≤ (s + 1) * ((n.choose (s / 2) : ℝ) * n.choose (s - s / 2)) := by
      exact_mod_cast choose_two_mul_le n s
    have r1 : (1 : ℝ) ≤ n / h0 := by
      rw [le_div_iff₀ (by exact_mod_cast h0p), one_mul]
      exact_mod_cast (show h0 ≤ n by omega)
    have c1 := choose_le_mul_pow n h0 h0p (s / 2) h0j
    have c2 := choose_le_mul_pow n h0 h0p (s - s / 2) (by omega)
    have c1' : (n.choose (s / 2) : ℝ) ≤ C * (n / h0) ^ d :=
      c1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (by omega)) C0.le)
    refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (mul_le_mul c1' c2 (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [← hC, ← hd]; ring
  have dlog : (d : ℝ) * Real.log ((n : ℝ) / h0) ≤ L / 100 := by
    have h00 : (0 : ℝ) < h0 := by exact_mod_cast h0p
    have a : ((n : ℝ) / h0) ^ h0 ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos h00 _), hC]
      exact_mod_cast pow_le_choose_mul h0 n (by omega)
    have b' := Real.log_le_log (pow_pos (div_pos n0 h00) _) a
    rw [Real.log_pow] at b'
    have dh : (d : ℝ) ≤ h0 / 100 := by
      have : d ≤ b / 2 + 1 := by omega
      have : 100 * d ≤ h0 := by omega
      have : (100 : ℝ) * d ≤ h0 := by exact_mod_cast this
      linarith
    have lr : 0 ≤ Real.log ((n : ℝ) / h0) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ h00, one_mul]
      exact_mod_cast (show h0 ≤ n by omega)
    have := mul_le_mul_of_nonneg_right dh lr
    linarith
  set X : ℝ := (s + 1) * (C ^ 2 * (((n : ℝ) / h0) ^ d) ^ 2) * (2 * n : ℕ) ^ r *
    ((s + 1) * Real.exp (25 / 1000 * s) / C) ^ r with hX
  have le : term r n s ≤ X := by
    unfold term
    refine mul_le_mul (mul_le_mul_of_nonneg_right mid (by positivity))
      (pow_le_pow_left₀ (qb_nonneg _ _) one r) (pow_nonneg (qb_nonneg _ _) _) (by positivity)
  refine le.trans ?_
  have r0 : (0 : ℝ) < n / h0 := div_pos n0 (by exact_mod_cast h0p)
  have s10 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have n20 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have X0 : 0 < X := by rw [hX]; positivity
  have logX : Real.log X = Real.log (s + 1) + (2 * L + 2 * (d * Real.log ((n : ℝ) / h0)))
      + r * Real.log ((2 * n : ℕ) : ℝ) + r * (Real.log (s + 1) + 25 / 1000 * s - L) := by
    rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul s10.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) C0.ne', Real.log_mul s10.ne' (Real.exp_pos _).ne', Real.log_exp, ← hL]
    push_cast; ring
  have ls : Real.log (s + 1) ≤ s / 100 := by
    have e8 : (s : ℝ) + 1 ≤ Real.exp (s / 100) := by
      have a := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ s / 100 by positivity)
      have c := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ s / 100 by positivity) 7
      simp [sum_range_succ, Nat.factorial] at c
      refine le_trans ?_ c
      have x : (10 : ℝ) ≤ s / 100 := by linarith
      have y0 : (0 : ℝ) ≤ s / 100 := by positivity
      have x5 := pow_le_pow_left₀ (by norm_num) x 5
      have m : (s : ℝ) / 100 * 10 ^ 5 ≤ (s / 100) ^ 6 := by
        rw [pow_succ' ((s : ℝ) / 100) 5]
        exact mul_le_mul_of_nonneg_left x5 y0
      have z2 := pow_nonneg y0 2
      have z3 := pow_nonneg y0 3
      have z4 := pow_nonneg y0 4
      have z5 := pow_nonneg y0 5
      linarith
    have := Real.log_le_log s10 e8
    rwa [Real.log_exp] at this
  have l2n : Real.log ((2 * n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have a : ((2 * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      push_cast; rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) n0.le
    have := Real.log_le_log n20 a
    rwa [Real.log_pow, Nat.cast_two] at this
  have ln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have fin : Real.log X ≤ -(2 * Real.log n) := by
    rw [logX]
    have r0' : (0 : ℝ) ≤ r := by positivity
    have s0' : (0 : ℝ) ≤ s := by positivity
    have a1 := mul_le_mul_of_nonneg_left l2n r0'
    have a2 := mul_le_mul_of_nonneg_left ls r0'
    have a3 := mul_le_mul_of_nonneg_left L1 r0'
    have a4 := mul_le_mul_of_nonneg_left L3 r0'
    have a5 := mul_le_mul_of_nonneg_right rR L0
    have a6 := mul_le_mul_of_nonneg_right rR s0'
    have a7 := mul_le_mul_of_nonneg_right rR ln0
    nlinarith
  have e : (1 : ℝ) / (n : ℝ) ^ 2 = Real.exp (-(2 * Real.log n)) := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log n0, one_div, sq]
  rw [e, ← Real.exp_log X0]
  exact Real.exp_le_exp.2 fin

/-- The small sets. -/
theorem term_small {r n s : ℕ} (hr : 4 ≤ r) (hn : 1000000 ≤ n) (rs : r + 1 ≤ s) (s1 : s < 1000) (sn : s ≤ n) :
    term r n s ≤ (2 ^ (1000 + r) * 1000 ^ (500 * r)) / (n : ℝ) ^ 2 := by
  have nR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have b0 : s / 1000 = 0 := Nat.div_eq_of_lt s1
  have q : qb n s = if Even s then (101 / 100 : ℝ) ^ (s / 2) / n.choose (s / 2) else 0 := by
    unfold qb
    rw [b0, zero_add, sum_range_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  unfold term
  rw [q]
  split_ifs with e
  swap
  · rw [zero_pow (by omega), mul_zero]; positivity
  obtain ⟨h, hh⟩ := e
  have s2 : s = 2 * h := by omega
  have h3 : 3 ≤ h := by omega
  have h5 : h ≤ 500 := by omega
  have jj : s / 2 = h := by omega
  rw [jj]
  have hn' : h ≤ n := by omega
  set C : ℝ := (n.choose h : ℝ) with hC
  have C0 : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos hn'
  have low : ((n : ℝ) / 500) ^ h ≤ C := by
    have h0R : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have a : ((n : ℝ) / h) ^ h ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos h0R _), hC]
      exact_mod_cast pow_le_choose_mul h n hn'
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) a
    exact div_le_div_of_nonneg_left n0.le h0R (by exact_mod_cast h5)
  have up : ((2 * n).choose s : ℝ) ≤ (2 * n) ^ s := by exact_mod_cast Nat.choose_le_pow (2 * n) s
  have q1 : (101 / 100 : ℝ) ^ h / C ≤ 1000 ^ h / (n : ℝ) ^ h := by
    have a : (101 / 100 : ℝ) ^ h / C ≤ (101 / 100) ^ h / ((n : ℝ) / 500) ^ h :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) _) low
    refine a.trans ?_
    rw [← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) n0.le
  have q2 := pow_le_pow_left₀ (by positivity) q1 r
  have c2 : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  rw [c2]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right up (by positivity)) q2 (by positivity) (by positivity)).trans ?_
  have e1 : (2 * (n : ℝ)) ^ s * (2 * n) ^ r * (1000 ^ h / (n : ℝ) ^ h) ^ r =
      (2 ^ (s + r) * 1000 ^ (h * r)) * ((n : ℝ) ^ (s + r) / (n : ℝ) ^ (h * r)) := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_pow, mul_pow, pow_add, pow_add]; ring
  rw [e1, div_eq_mul_one_div ((2 : ℝ) ^ (1000 + r) * 1000 ^ (500 * r))]
  have expo : s + r + 2 ≤ h * r := by
    have a : 3 * r ≤ h * r := Nat.mul_le_mul_right r h3
    have b' : h * 4 ≤ h * r := Nat.mul_le_mul_left h hr
    omega
  refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right r h5)) (by positivity) (by positivity)) ?_
    (by positivity) (by positivity)
  rw [div_le_div_iff₀ (pow_pos n0 _) (pow_pos n0 _), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) expo

theorem sum_term_tendsto {r : ℕ} (hr : 4 ≤ r) :
    Tendsto (fun n => ∑ s ∈ Icc (r + 1) n, term r n s) atTop (𝓝 0) := by
  set K : ℝ := 2 ^ (1000 + r) * 1000 ^ (500 * r) with hK
  have K0 : 0 ≤ K := by positivity
  have lim : Tendsto (fun n : ℕ => (1000 * K + 1) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun s _ => ?_) ?_ lim
  · unfold term
    have := qb_nonneg n s
    positivity
  filter_upwards [eventually_log] with n ⟨lg, hn⟩
  have nR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have each : ∀ s ∈ Icc (r + 1) n, term r n s ≤ (if s < 1000 then K / (n : ℝ) ^ 2 else 0) + 1 / (n : ℝ) ^ 2 := by
    intro s hs
    obtain ⟨s1, sn⟩ := mem_Icc.1 hs
    split_ifs with c
    · have := term_small hr hn s1 c sn
      have z : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
      linarith
    · rw [zero_add]
      exact term_large hr hn lg (by omega) sn
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c1 : (((Icc (r + 1) n).filter fun s => s < 1000).card : ℝ) ≤ 1000 := by
    have : ((Icc (r + 1) n).filter fun s => s < 1000) ⊆ range 1000 := fun s hs =>
      mem_range.2 (mem_filter.1 hs).2
    exact_mod_cast (card_le_card this).trans (card_range _).le
  have c2 : ((Icc (r + 1) n).card : ℝ) ≤ n := by
    exact_mod_cast (show (Icc (r + 1) n).card ≤ n by rw [Nat.card_Icc]; omega)
  refine (add_le_add (mul_le_mul_of_nonneg_right c1 (by positivity))
    (mul_le_mul_of_nonneg_right c2 (by positivity))).trans ?_
  have e : 1000 * (K / (n : ℝ) ^ 2) + n * (1 / (n : ℝ) ^ 2) = (1000 * K / n + 1) / n := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) n0.le
  exact div_le_self (by positivity) (by linarith)

end Schedules
