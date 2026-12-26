module

public import Spectre.Heavy.Union

/-!
# The heavy triples of a Latin rectangle outside the bad events: deterministic part
-/

@[expose] public section


namespace Spectre.Heavy

open Finset
open scoped Classical

variable {n : ℕ}

/-! ## Levels -/

/-- The least `k` with `|v| √n ≤ 2 ^ k`. -/
noncomputable def lev (n : ℕ) (v : ℝ) : ℕ := Nat.clog 2 ⌈|v| * Real.sqrt n⌉₊

theorem le_lev (v : ℝ) : |v| * Real.sqrt n ≤ 2 ^ lev n v := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_pow_clog one_lt_two _

theorem lev_lt {v : ℝ} (h : lev n v ≠ 0) : (2 : ℝ) ^ lev n v < 2 * (|v| * Real.sqrt n) := by
  have one : 1 < ⌈|v| * Real.sqrt n⌉₊ := by
    by_contra q
    exact h (Nat.clog_of_right_le_one (not_lt.1 q) _)
  have p := Nat.lt_ceil.1 (Nat.pow_pred_clog_lt_self 2 one)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  unfold lev at hk ⊢
  rw [hk] at p ⊢
  rw [Nat.pred_succ] at p
  push_cast at p
  rw [pow_succ]
  linarith

theorem sz_lev_le (v : ℝ) : sz (lev n v) ≤ 4 * n * v ^ 2 := by
  unfold sz
  split_ifs with h
  · positivity
  have l := lev_lt h
  have e : (4 : ℝ) ^ lev n v = (2 ^ lev n v) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have p := pow_le_pow_left₀ (by positivity) l.le 2
  rw [e]
  refine p.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem adm_lev {x : Fin n → ℝ} (hx : ∑ i, x i ^ 2 ≤ 1) : Adm fun r => lev n (x r) := by
  unfold Adm
  refine (sum_le_sum fun r _ => sz_lev_le (x r)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) hx

/-- The largest level. -/
def top (n : ℕ) : ℕ := Nat.log 4 (4 * n)

theorem lev_le_top {a : Fin n → ℕ} (ha : Adm a) (r : Fin n) : a r ≤ top n := by
  rcases Nat.eq_zero_or_pos (a r) with h | h
  · rw [h]; exact Nat.zero_le _
  have s : sz (a r) ≤ 4 * n := (single_le_sum (f := fun r => sz (a r)) (fun r _ => sz_nonneg _) (mem_univ r)).trans ha
  unfold sz at s
  rw [if_neg h.ne'] at s
  exact Nat.le_log_of_pow_le (by norm_num) (by exact_mod_cast s)

/-- Forget the levels below `i`. -/
def tr (i : ℕ) (a : Fin n → ℕ) (r : Fin n) : ℕ := if i ≤ a r then a r else 0

theorem tr_mem {a : Fin n → ℕ} (ha : Adm a) (i : ℕ) : tr i a ∈ Fam n i (top n) := by
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun r => ?_, ?_⟩
  · unfold tr
    split_ifs with h
    · exact mem_insert_of_mem (mem_Icc.2 ⟨h, lev_le_top ha r⟩)
    · exact mem_insert_self _ _
  · refine le_trans (sum_le_sum fun r _ => ?_) ha
    unfold tr
    split_ifs
    · exact le_rfl
    · exact (le_of_eq (if_pos rfl)).trans (sz_nonneg _)

/-! ## One triple -/

/-- The factor between the weight and the size. -/
noncomputable def kap (n i : ℕ) : ℝ := 2 * 4 ^ i / ((1 + i) * n)

theorem kap_nonneg (n i : ℕ) : 0 ≤ kap n i := by unfold kap; positivity

theorem top_small {s X Y Z : ℝ} (s0 : 0 < s) (Y0 : 0 ≤ Y) {a b c : ℕ} (h : 4 * (Y * Z) < X)
    (ha : X * s ≤ 2 ^ a) (hb : (2 : ℝ) ^ b < 2 * (Y * s)) (hc : (2 : ℝ) ^ c < 2 * (Z * s)) :
    (2 : ℝ) ^ (a + (b + c)) ≤ 4 ^ a * s := by
  have m : (2 : ℝ) ^ b * 2 ^ c ≤ 2 * (Y * s) * (2 * (Z * s)) :=
    mul_le_mul hb.le hc.le (by positivity) (by positivity)
  have m2 : 2 * (Y * s) * (2 * (Z * s)) ≤ 2 ^ a * s := by
    have := mul_le_mul_of_nonneg_right h.le (show 0 ≤ s * s by positivity)
    have := mul_le_mul_of_nonneg_right ha s0.le
    linarith
  have e : (4 : ℝ) ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  rw [pow_add, pow_add, e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (m.trans m2) (by positivity)

theorem four_le {n : ℕ} (hn : 0 < n) {v W : ℝ} (h : 4 * W < |v|) (big : 16 / (n : ℝ) < |v| * W) : 4 ≤ lev n v := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have v0 := abs_nonneg v
  have s2 := Real.sq_sqrt n0.le
  have s0 := Real.sqrt_nonneg (n : ℝ)
  by_contra q
  have l := le_lev (n := n) v
  have l3 : (2 : ℝ) ^ lev n v ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
  have l8 : |v| * Real.sqrt n ≤ 8 := by linarith
  have sq8 := pow_le_pow_left₀ (by positivity) l8 2
  rw [mul_pow, s2] at sq8
  rw [div_lt_iff₀ n0] at big
  have p : 0 < |v| := by
    rcases v0.eq_or_lt with z | z
    · rw [← z] at big; linarith
    · exact z
  have m := mul_lt_mul_of_pos_left h (mul_pos p n0)
  nlinarith

/-- A heavy triple is small compared with two of its coordinates, or it is counted at its level. -/
theorem triple_le (hn : 0 < n) {a b c : Fin n → ℕ} {x y z : Fin n → ℝ} (ea : a = fun r => lev n (x r))
    (eb : b = fun r => lev n (y r)) (ec : c = fun r => lev n (z r)) (ha : Adm a) (r j s : Fin n) :
    (if 16 / (n : ℝ) < |x r * y j * z s| then |x r * y j * z s| else 0) ≤
      4 * (y j ^ 2 * z s ^ 2 + x r ^ 2 * z s ^ 2 + x r ^ 2 * y j ^ 2) +
        ∑ i ∈ Icc 4 (top n), kap n i * wt i (tr i a) (tr i b) (tr i c) r j s := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have ss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
  have nn : ∀ i ∈ Icc 4 (top n), 0 ≤ kap n i * wt i (tr i a) (tr i b) (tr i c) r j s :=
    fun i _ => mul_nonneg (kap_nonneg _ _) (wt_nonneg _ _ _ _ _ _ _)
  have S0 := sum_nonneg nn
  split_ifs with hv
  swap
  · positivity
  rw [abs_mul, abs_mul] at hv ⊢
  have X0 := abs_nonneg (x r)
  have Y0 := abs_nonneg (y j)
  have Z0 := abs_nonneg (z s)
  rw [← sq_abs (x r), ← sq_abs (y j), ← sq_abs (z s)]
  set X := |x r| with hX
  set Y := |y j| with hY
  set Z := |z s| with hZ
  rcases le_or_gt X (4 * (Y * Z)) with h1 | h1
  · have := mul_le_mul_of_nonneg_right h1 (mul_nonneg Y0 Z0)
    have p1 : 0 ≤ X ^ 2 * Z ^ 2 := by positivity
    have p2 : 0 ≤ X ^ 2 * Y ^ 2 := by positivity
    nlinarith
  rcases le_or_gt Y (4 * (X * Z)) with h2 | h2
  · have := mul_le_mul_of_nonneg_right h2 (mul_nonneg X0 Z0)
    have p1 : 0 ≤ Y ^ 2 * Z ^ 2 := by positivity
    have p2 : 0 ≤ X ^ 2 * Y ^ 2 := by positivity
    nlinarith
  rcases le_or_gt Z (4 * (X * Y)) with h3 | h3
  · have := mul_le_mul_of_nonneg_right h3 (mul_nonneg X0 Y0)
    have p1 : 0 ≤ Y ^ 2 * Z ^ 2 := by positivity
    have p2 : 0 ≤ X ^ 2 * Z ^ 2 := by positivity
    nlinarith
  have a4 : 4 ≤ a r := by rw [ea]; exact four_le hn h1 (by rw [← hX]; linarith [mul_assoc X Y Z])
  have b4 : 4 ≤ b j := by
    rw [eb]; exact four_le hn h2 (by rw [← hY]; linarith [show Y * (X * Z) = X * Y * Z by ring])
  have c4 : 4 ≤ c s := by
    rw [ec]; exact four_le hn h3 (by rw [← hZ]; linarith [show Z * (X * Y) = X * Y * Z by ring])
  have ua : X * Real.sqrt n ≤ 2 ^ a r := by rw [ea]; exact le_lev (x r)
  have ub : Y * Real.sqrt n ≤ 2 ^ b j := by rw [eb]; exact le_lev (y j)
  have uc : Z * Real.sqrt n ≤ 2 ^ c s := by rw [ec]; exact le_lev (z s)
  have la : (2 : ℝ) ^ a r < 2 * (X * Real.sqrt n) := by
    have : a r ≠ 0 := by omega
    rw [ea] at this ⊢; exact lev_lt this
  have lb : (2 : ℝ) ^ b j < 2 * (Y * Real.sqrt n) := by
    have : b j ≠ 0 := by omega
    rw [eb] at this ⊢; exact lev_lt this
  have lc : (2 : ℝ) ^ c s < 2 * (Z * Real.sqrt n) := by
    have : c s ≠ 0 := by omega
    rw [ec] at this ⊢; exact lev_lt this
  have prod : X * Y * Z * (n * Real.sqrt n) ≤ 2 ^ (a r + b j + c s) := by
    rw [pow_add, pow_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul ua ub (by positivity) (by positivity)) uc (by positivity)
      (by positivity))
    calc X * Y * Z * (n * Real.sqrt n) = X * Y * Z * (Real.sqrt n * Real.sqrt n * Real.sqrt n) := by rw [ss]
      _ = _ := by ring
  have low : 16 * Real.sqrt n ≤ 2 ^ (a r + b j + c s) := by
    refine le_trans ?_ prod
    rw [div_lt_iff₀ n0] at hv
    have := mul_le_mul_of_nonneg_right hv.le s0.le
    linarith [mul_assoc (X * Y * Z) (n : ℝ) (Real.sqrt n)]
  -- the level
  obtain ⟨i, i4, ia, ib, ic, eq, hi⟩ : ∃ i, 4 ≤ i ∧ i ≤ a r ∧ i ≤ b j ∧ i ≤ c s ∧ (a r = i ∨ b j = i ∨ c s = i) ∧
      (2 : ℝ) ^ (a r + b j + c s) ≤ 4 ^ i * Real.sqrt n := by
    by_cases q1 : a r ≤ b j ∧ a r ≤ c s
    · refine ⟨a r, a4, le_rfl, q1.1, q1.2, Or.inl rfl, ?_⟩
      rw [add_assoc]; exact top_small s0 Y0 h1 ua lb lc
    by_cases q2 : b j ≤ a r ∧ b j ≤ c s
    · refine ⟨b j, b4, q2.1, le_rfl, q2.2, Or.inr (Or.inl rfl), ?_⟩
      rw [show a r + b j + c s = b j + (a r + c s) by omega]; exact top_small s0 X0 h2 ub la lc
    · refine ⟨c s, c4, by omega, by omega, le_rfl, Or.inr (Or.inr rfl), ?_⟩
      rw [show a r + b j + c s = c s + (a r + b j) by omega]; exact top_small s0 X0 h3 uc la lb
  have mem : i ∈ Icc 4 (top n) := mem_Icc.2 ⟨i4, ia.trans (lev_le_top ha r)⟩
  have t1 : tr i a r = a r := if_pos ia
  have t2 : tr i b j = b j := if_pos ib
  have t3 : tr i c s = c s := if_pos ic
  have act : Act i (tr i a) (tr i b) (tr i c) r j s := by
    unfold Act; rw [t1, t2, t3]; exact ⟨ia, ib, ic, eq, low, hi⟩
  have val : kap n i * wt i (tr i a) (tr i b) (tr i c) r j s = 2 ^ (a r + b j + c s) / (n * Real.sqrt n) := by
    unfold wt kap
    rw [if_pos act, t1, t2, t3]
    have : (0 : ℝ) < 1 + i := by positivity
    field_simp
  have := single_le_sum nn mem
  rw [val] at this
  have v : X * Y * Z ≤ 2 ^ (a r + b j + c s) / (n * Real.sqrt n) := by
    rw [le_div_iff₀ (by positivity)]; exact prod
  have p : 0 ≤ 4 * (Y ^ 2 * Z ^ 2 + X ^ 2 * Z ^ 2 + X ^ 2 * Y ^ 2) := by positivity
  linarith

/-! ## The sum over the levels -/

theorem geo (k : ℕ) : ∑ i ∈ range (k + 1), (4 : ℝ) ^ i / (1 + i) ≤ 2 * 4 ^ k / (1 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have p : (0 : ℝ) < 4 ^ k := by positivity
    have h : 2 * (4 : ℝ) ^ k / (1 + k) ≤ 4 ^ (k + 1) / (1 + ((k + 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      push_cast
      nlinarith [mul_nonneg p.le k0]
    calc _ ≤ 4 ^ (k + 1) / (1 + ((k + 1 : ℕ) : ℝ)) + 4 ^ (k + 1) / (1 + ((k + 1 : ℕ) : ℝ)) := by linarith
      _ = _ := by ring

theorem sum_num (hn : 0 < n) {a : Fin n → ℕ} (ha : Adm a) :
    ∑ i ∈ Icc 4 (top n), kap n i * (64 * (1 + i) * num i (tr i a)) ≤ 512 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ i ∈ Icc 4 (top n), kap n i * (64 * (1 + i) * num i (tr i a)) =
      128 / n * ∑ r, if a r = i then (4 : ℝ) ^ i else 0 := by
    intro i hi
    have i4 := (mem_Icc.1 hi).1
    have q : num i (tr i a) = ∑ r, if a r = i then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun r _ => if_congr ?_ rfl rfl
      unfold tr
      split_ifs <;> omega
    have q' : ∑ r, (if a r = i then (4 : ℝ) ^ i else 0) = 4 ^ i * num i (tr i a) := by
      rw [q, mul_sum]
      exact sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [q']
    unfold kap
    have : (0 : ℝ) < 1 + i := by positivity
    field_simp
    ring
  rw [sum_congr rfl e, ← mul_sum, sum_comm]
  have le : ∑ r, ∑ i ∈ Icc 4 (top n), (if a r = i then (4 : ℝ) ^ i else 0) ≤ 4 * n := by
    refine le_trans (sum_le_sum fun r _ => ?_) ha
    rw [sum_ite_eq]
    split_ifs with h
    · unfold sz; rw [if_neg (by have := (mem_Icc.1 h).1; omega)]
    · exact sz_nonneg _
  refine (mul_le_mul_of_nonneg_left le (by positivity)).trans (le_of_eq ?_)
  field_simp
  norm_num

theorem sum_costs (hn : 0 < n) {a : Fin n → ℕ} (ha : Adm a) :
    ∑ i ∈ Icc 4 (top n), kap n i * cost (tr i a) ≤ 48 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ i ∈ Icc 4 (top n), kap n i * cost (tr i a) =
      ∑ r, if i ≤ a r then 6 * (1 + (a r : ℝ)) / n * (4 ^ i / (1 + i)) else 0 := by
    intro i hi
    have i4 := (mem_Icc.1 hi).1
    unfold cost
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold tr
    by_cases h : i ≤ a r
    · rw [if_pos h, if_pos h, if_neg (by omega)]
      unfold kap
      have : (0 : ℝ) < 1 + i := by positivity
      field_simp
      ring
    · rw [if_neg h, if_neg h, if_pos rfl, mul_zero]
  rw [sum_congr rfl e, sum_comm]
  have each : ∀ r : Fin n, ∑ i ∈ Icc 4 (top n), (if i ≤ a r then 6 * (1 + (a r : ℝ)) / n * ((4 : ℝ) ^ i / (1 + i))
      else 0) ≤ 12 / n * sz (a r) := by
    intro r
    rw [← sum_filter, ← mul_sum]
    by_cases h : 4 ≤ a r
    · have sub : (Icc 4 (top n)).filter (fun i => i ≤ a r) ⊆ range (a r + 1) := fun i hi =>
        mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hi).2)
      have g := (sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (4 : ℝ) ^ i / (1 + i)) sub
        fun i _ _ => by positivity).trans (geo (a r))
      refine (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_of_eq ?_)
      unfold sz
      rw [if_neg (by omega)]
      have : (0 : ℝ) < 1 + (a r : ℝ) := by positivity
      field_simp
      norm_num
    · have : (Icc 4 (top n)).filter (fun i => i ≤ a r) = ∅ :=
        filter_eq_empty_iff.2 fun i hi q => h ((mem_Icc.1 hi).1.trans q)
      rw [this, sum_empty, mul_zero]
      exact mul_nonneg (by positivity) (sz_nonneg _)
  refine (sum_le_sum fun r _ => each r).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans (le_of_eq ?_)
  field_simp
  norm_num

theorem sum_geom (hn : 0 < n) : ∑ i ∈ Icc 4 (top n), kap n i * (3 * (n * (1 / 8 : ℝ) ^ i)) ≤ 12 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have each : ∀ i ∈ Icc 4 (top n), kap n i * (3 * (n * (1 / 8 : ℝ) ^ i)) ≤ 6 * (1 / 2 : ℝ) ^ i := by
    intro i _
    have e : (1 / 2 : ℝ) ^ i = 4 ^ i * (1 / 8) ^ i := by rw [← mul_pow]; norm_num
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have e2 : kap n i * (3 * (n * (1 / 8 : ℝ) ^ i)) = 6 * (1 / 2 : ℝ) ^ i / (1 + i) := by
      rw [e]; unfold kap
      have : (0 : ℝ) < 1 + i := by positivity
      field_simp
      norm_num
    rw [e2]
    exact div_le_self (by positivity) (by linarith)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  have sub : Icc 4 (top n) ⊆ range (top n + 1) := fun i hi => mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hi).2)
  have := (sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (1 / 2 : ℝ) ^ i) sub fun i _ _ => by positivity).trans
    (sum_geometric_two_le _)
  linarith

theorem sum_log (hn : 0 < n) : ∑ i ∈ Icc 4 (top n), kap n i * (2 * Real.log n) ≤ 64 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have L0 : 0 ≤ Real.log n := Real.log_nonneg n1
  have e : ∀ i ∈ Icc 4 (top n), kap n i * (2 * Real.log n) = 4 * Real.log n / n * ((4 : ℝ) ^ i / (1 + i)) := by
    intro i _
    unfold kap
    have : (0 : ℝ) < 1 + i := by positivity
    field_simp
    ring
  rw [sum_congr rfl e, ← mul_sum]
  have sub : Icc 4 (top n) ⊆ range (top n + 1) := fun i hi => mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hi).2)
  have g := (sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (4 : ℝ) ^ i / (1 + i)) sub
    fun i _ _ => by positivity).trans (geo (top n))
  have t0 : (0 : ℝ) < 1 + top n := by positivity
  have up : (4 : ℝ) ^ top n ≤ 4 * n := by
    have := Nat.pow_log_le_self 4 (show 4 * n ≠ 0 by omega)
    exact_mod_cast this
  have lo : Real.log n ≤ 2 * (1 + top n) := by
    have h : n ≤ 4 ^ (top n + 1) := by
      have := Nat.lt_pow_succ_log_self (show 1 < 4 by norm_num) (4 * n)
      unfold top; omega
    have h' : (n : ℝ) ≤ 4 ^ (top n + 1) := by exact_mod_cast h
    have l := Real.log_le_log n0 h'
    rw [Real.log_pow] at l
    have l4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e2]
      calc (4 : ℝ) ≤ 2.7 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
    push_cast at l
    have := mul_le_mul_of_nonneg_left l4 (show (0 : ℝ) ≤ top n + 1 by positivity)
    linarith
  refine (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_
  calc 4 * Real.log n / n * (2 * 4 ^ top n / (1 + top n)) ≤ 4 * Real.log n / n * (2 * (4 * n) / (1 + top n)) := by
        gcongr
    _ = 32 * (Real.log n / (1 + top n)) := by field_simp; ring
    _ ≤ 32 * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [div_le_iff₀ t0]; exact lo
    _ = 64 := by norm_num

/-- The allowed totals sum to a constant. -/
theorem sum_lim (hn : 0 < n) {a b c : Fin n → ℕ} (ha : Adm a) (hb : Adm b) (hc : Adm c) :
    ∑ i ∈ Icc 4 (top n), kap n i * lim i (tr i a) (tr i b) (tr i c) ≤ 1756 := by
  have e : ∀ i ∈ Icc 4 (top n), kap n i * lim i (tr i a) (tr i b) (tr i c) =
      kap n i * (64 * (1 + i) * num i (tr i a)) + kap n i * (64 * (1 + i) * num i (tr i b)) +
      kap n i * (64 * (1 + i) * num i (tr i c)) + (kap n i * cost (tr i a) + kap n i * cost (tr i b) +
      kap n i * cost (tr i c)) + kap n i * (3 * (n * (1 / 8 : ℝ) ^ i)) + kap n i * (2 * Real.log n) := by
    intro i _; unfold lim; ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib]
  have := sum_num hn ha
  have := sum_num hn hb
  have := sum_num hn hc
  have := sum_costs hn ha
  have := sum_costs hn hb
  have := sum_costs hn hc
  have := sum_geom hn
  have := sum_log hn
  linarith

end Spectre.Heavy
