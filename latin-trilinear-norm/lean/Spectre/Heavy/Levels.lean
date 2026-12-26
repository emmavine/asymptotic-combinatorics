module

public import Spectre.Heavy.Moment

/-!
# Level functions, the weight of a level, and its exponential moment

The rows, columns and symbols have levels `a r`, `b j`, `c s` (natural numbers; `0` means small). A triple is counted at
the level `i` when `i` is the smallest of its three levels.
-/

@[expose] public section


namespace Spectre.Heavy

open Finset
open scoped Classical

variable {n : ℕ}

theorem sum_rows' (f : ℕ → ℝ) : ∑ r ∈ range (n / 1000), f r = ∑ r : Fin n, if r.val < n / 1000 then f r.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < n / 1000 then f r else 0) n, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_range, mem_filter]
  have := Nat.div_le_self n 1000
  omega

/-- The square of a coordinate of level `k`, up to the factor `n`. -/
def sz (k : ℕ) : ℝ := if k = 0 then 0 else 4 ^ k

theorem sz_nonneg (k : ℕ) : 0 ≤ sz k := by unfold sz; split_ifs <;> positivity

/-- Level functions of vectors of the unit ball. -/
def Adm (a : Fin n → ℕ) : Prop := ∑ r, sz (a r) ≤ 4 * n

/-- The number of coordinates of level `i`. -/
def num (i : ℕ) (a : Fin n → ℕ) : ℝ := ∑ r, if a r = i then (1 : ℝ) else 0

theorem num_nonneg (i : ℕ) (a : Fin n → ℕ) : 0 ≤ num i a := sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The price of a level function in the union bound. -/
def cost (a : Fin n → ℕ) : ℝ := ∑ r, if a r = 0 then (0 : ℝ) else 3 * (1 + a r)

/-- The triples counted at the level `i`. -/
def Act (i : ℕ) (a b c : Fin n → ℕ) (r j s : Fin n) : Prop :=
  i ≤ a r ∧ i ≤ b j ∧ i ≤ c s ∧ (a r = i ∨ b j = i ∨ c s = i) ∧
    16 * Real.sqrt n ≤ 2 ^ (a r + b j + c s) ∧ (2 : ℝ) ^ (a r + b j + c s) ≤ 4 ^ i * Real.sqrt n

/-- The weight. -/
noncomputable def wt (i : ℕ) (a b c : Fin n → ℕ) (r j s : Fin n) : ℝ :=
  if Act i a b c r j s then (1 + i) / 2 * (2 ^ (a r + b j + c s) / (4 ^ i * Real.sqrt n)) else 0

theorem wt_nonneg (i : ℕ) (a b c : Fin n → ℕ) (r j s : Fin n) : 0 ≤ wt i a b c r j s := by
  unfold wt; split_ifs <;> positivity

/-- The pointwise inequality. -/
theorem exp_le (i : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (q16 : 16 ≤ 4 ^ i * q) :
    Real.exp ((1 + i) / 2 * q) - 1 ≤ (1 + i) * 4 ^ i * q ^ 2 := by
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  set w : ℝ := (1 + i) / 2 * q with hw
  have w0 : 0 ≤ w := by positivity
  rcases le_or_gt w 1 with h | h
  · have a := Real.abs_exp_sub_one_le (x := w) (by rwa [abs_of_nonneg w0])
    rw [abs_of_nonneg w0] at a
    refine (le_abs_self _).trans (a.trans ?_)
    have b : (1 + (i : ℝ)) * q * 1 ≤ (1 + i) * q * (4 ^ i * q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hw]
    calc 2 * ((1 + (i : ℝ)) / 2 * q) = (1 + i) * q * 1 := by ring
      _ ≤ _ := b
      _ = _ := by ring
  · have e2 : Real.exp w ≤ 2 ^ (1 + i) := by
      have h1 : w ≤ ((1 + i : ℕ) : ℝ) * (1 / 2) := by
        rw [hw]; push_cast
        have := mul_le_mul_of_nonneg_left q1 (show 0 ≤ (1 + (i : ℝ)) / 2 by positivity)
        linarith
      refine (Real.exp_le_exp.2 h1).trans ?_
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 := Real.exp_one_lt_d9
      have h4 := Real.exp_pos (1 / 2)
      nlinarith
    have sq1 : 1 ≤ w ^ 2 := one_le_pow₀ h.le
    have ii : (1 + (i : ℝ)) ≤ 2 ^ i := by
      have : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
      have h' : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ i := by exact_mod_cast this
      push_cast at h'; linarith
    have f4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
    have p2 : (0 : ℝ) < 2 ^ i := by positivity
    calc Real.exp w - 1 ≤ 2 ^ (1 + i) * w ^ 2 := by
          have := mul_le_mul_of_nonneg_left sq1 (show (0 : ℝ) ≤ 2 ^ (1 + i) by positivity)
          linarith
      _ = (1 + i) * (2 ^ i * (1 + i) / 2) * q ^ 2 := by rw [hw, pow_add]; ring
      _ ≤ (1 + i) * 4 ^ i * q ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
          rw [f4]
          have := mul_le_mul_of_nonneg_left ii p2.le
          have p3 : (0 : ℝ) ≤ 2 ^ i * (1 + i) := by positivity
          linarith

theorem exp_wt_le (hn : 0 < n) {i : ℕ} (hi : 1 ≤ i) (a b c : Fin n → ℕ) (r j s : Fin n) :
    Real.exp (wt i a b c r j s) - 1 ≤ (1 + i) / (4 ^ i * n) *
      (((if a r = i then (1 : ℝ) else 0) + (if b j = i then 1 else 0) + if c s = i then 1 else 0) *
        (sz (a r) * sz (b j) * sz (c s))) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have za := sz_nonneg (a r)
  have zb := sz_nonneg (b j)
  have zc := sz_nonneg (c s)
  have d0 : (0 : ℝ) ≤ (if a r = i then (1 : ℝ) else 0) + (if b j = i then 1 else 0) + if c s = i then 1 else 0 := by
    split_ifs <;> norm_num
  unfold wt
  by_cases h : Act i a b c r j s
  swap
  · rw [if_neg h, Real.exp_zero, sub_self]; positivity
  rw [if_pos h]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have q1 : (2 : ℝ) ^ (a r + b j + c s) / (4 ^ i * Real.sqrt n) ≤ 1 := div_le_one_of_le₀ h6 (by positivity)
  have q16 : 16 ≤ 4 ^ i * ((2 : ℝ) ^ (a r + b j + c s) / (4 ^ i * Real.sqrt n)) := by
    have : (4 : ℝ) ^ i * ((2 : ℝ) ^ (a r + b j + c s) / (4 ^ i * Real.sqrt n)) = 2 ^ (a r + b j + c s) / Real.sqrt n := by
      field_simp
    rw [this, le_div_iff₀ s0]; exact h5
  refine (exp_le i (by positivity) q1 q16).trans ?_
  have e : (1 + (i : ℝ)) * 4 ^ i * ((2 : ℝ) ^ (a r + b j + c s) / (4 ^ i * Real.sqrt n)) ^ 2 =
      (1 + i) / (4 ^ i * n) * (1 * (4 ^ a r * 4 ^ b j * 4 ^ c s)) := by
    have t : ((2 : ℝ) ^ (a r + b j + c s)) ^ 2 = 4 ^ a r * 4 ^ b j * 4 ^ c s := by
      rw [← pow_mul, mul_comm, pow_mul, pow_add, pow_add]; norm_num
    rw [div_pow, mul_pow, Real.sq_sqrt n0.le, t]
    field_simp
  rw [e]
  have nz : ∀ k, i ≤ k → sz k = 4 ^ k := fun k hk => if_neg (by omega)
  rw [nz _ h1, nz _ h2, nz _ h3]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  rcases h4 with h | h | h <;> rw [if_pos h] <;> split_ifs <;> norm_num

theorem sum_ind_sz {i : ℕ} (hi : 1 ≤ i) (a : Fin n → ℕ) :
    ∑ r, (if a r = i then (1 : ℝ) else 0) * sz (a r) = 4 ^ i * num i a := by
  unfold num
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rw [h, one_mul, mul_one]; exact if_neg (by omega)
  · ring

/-- The exponent of the moment. -/
theorem sum_exp_wt_le (hn : 0 < n) {i : ℕ} (hi : 1 ≤ i) {a b c : Fin n → ℕ} (ha : Adm a) (hb : Adm b) (hc : Adm c) :
    ∑ r, ∑ j, ∑ s, (Real.exp (wt i a b c r j s) - 1) ≤ 16 * n * (1 + i) * (num i a + num i b + num i c) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (sum_le_sum fun r _ => sum_le_sum fun j _ => sum_le_sum fun s _ => exp_wt_le hn hi a b c r j s).trans ?_
  have three : ∀ f g k : Fin n → ℝ, ∑ r, ∑ j, ∑ s, f r * g j * k s = (∑ r, f r) * (∑ j, g j) * ∑ s, k s := by
    intro f g k
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have e : ∑ r, ∑ j, ∑ s, (1 + (i : ℝ)) / (4 ^ i * n) *
      (((if a r = i then (1 : ℝ) else 0) + (if b j = i then 1 else 0) + if c s = i then 1 else 0) *
        (sz (a r) * sz (b j) * sz (c s))) = (1 + i) / (4 ^ i * n) *
      ((4 ^ i * num i a) * (∑ j, sz (b j)) * (∑ s, sz (c s)) + (∑ r, sz (a r)) * (4 ^ i * num i b) * (∑ s, sz (c s)) +
        (∑ r, sz (a r)) * (∑ j, sz (b j)) * (4 ^ i * num i c)) := by
    rw [← sum_ind_sz hi a, ← sum_ind_sz hi b, ← sum_ind_sz hi c, ← three, ← three, ← three]
    simp only [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring
  rw [e]
  have A0 : 0 ≤ ∑ r, sz (a r) := sum_nonneg fun _ _ => sz_nonneg _
  have B0 : 0 ≤ ∑ r, sz (b r) := sum_nonneg fun _ _ => sz_nonneg _
  have C0 : 0 ≤ ∑ r, sz (c r) := sum_nonneg fun _ _ => sz_nonneg _
  have na := num_nonneg i a
  have nb := num_nonneg i b
  have nc := num_nonneg i c
  unfold Adm at ha hb hc
  have p4 : (0 : ℝ) < 4 ^ i := by positivity
  have t1 : (4 ^ i * num i a) * (∑ j, sz (b j)) * (∑ s, sz (c s)) ≤ (4 ^ i * num i a) * (4 * n) * (4 * n) := by
    gcongr
  have t2 : (∑ r, sz (a r)) * (4 ^ i * num i b) * (∑ s, sz (c s)) ≤ (4 * n) * (4 ^ i * num i b) * (4 * n) := by
    gcongr
  have t3 : (∑ r, sz (a r)) * (∑ j, sz (b j)) * (4 ^ i * num i c) ≤ (4 * n) * (4 * n) * (4 ^ i * num i c) := by
    gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- The columns which are used at the level `i`. -/
theorem card_high {i : ℕ} (hi : 2 ≤ i) {b : Fin n → ℕ} (hb : Adm b) :
    2 * (univ.filter fun j => i ≤ b j).card ≤ n := by
  have h : ((univ.filter fun j => i ≤ b j).card : ℝ) * 16 ≤ 4 * n := by
    refine le_trans ?_ hb
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun j _ _ => sz_nonneg _)
    have hj := (mem_filter.1 hj).2
    unfold sz
    rw [if_neg (by omega)]
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hi.trans hj)
  have h' : (univ.filter fun j => i ≤ b j).card * 16 ≤ 4 * n := by exact_mod_cast h
  omega

/-- The sum of the weights over the triples of the first rows. -/
noncomputable def tot (i : ℕ) (a b c : Fin n → ℕ) (h : List (Equiv.Perm (Fin n))) : ℝ :=
  ∑ r : Fin n, if r.val < n / 1000 then ∑ j, wt i a b c r j (Intercalates.row h r j) else 0

theorem E_exp_tot_le (hn : 1000 ≤ n) {i : ℕ} (hi : 2 ≤ i) {a b c : Fin n → ℕ} (ha : Adm a) (hb : Adm b) (hc : Adm c) :
    (Intercalates.qKern n).E (n / 1000) (fun h => Real.exp (tot i a b c h)) [] ≤
      Real.exp (64 * (1 + i) * (num i a + num i b + num i c)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set W : ℕ → Fin n → Fin n → ℝ := fun r j s => if hr : r < n then wt i a b c ⟨r, hr⟩ j s else 0 with hW
  have W0 : ∀ r j s, 0 ≤ W r j s := fun r j s => by
    simp only [hW]; split_ifs
    · exact wt_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  have Wr : ∀ (r : Fin n) j s, W r.val j s = wt i a b c r j s := fun r j s => by
    simp only [hW]; rw [dif_pos r.isLt]
  have supp : ∀ r, ∀ j ∉ univ.filter (fun j => i ≤ b j), ∀ s, W r j s = 0 := by
    intro r j hj s
    simp only [hW]
    split_ifs with hr
    · exact if_neg fun h => hj (mem_filter.2 ⟨mem_univ _, h.2.1⟩)
    · rfl
  have m := moment hn W0 (card_high hi hb) supp (n / 1000) (Nat.mul_div_le _ _)
  have e : ∀ h : List (Equiv.Perm (Fin n)), ∑ r ∈ range (n / 1000), along (W r) (Intercalates.row h r) = tot i a b c h := by
    intro h
    rw [sum_rows' fun r => along (W r) (Intercalates.row h r)]
    unfold tot along
    refine sum_congr rfl fun r _ => ?_
    simp only [Wr]
  simp only [e] at m
  refine m.trans (Real.exp_le_exp.2 ?_)
  have nn : ∀ r j s, 0 ≤ Real.exp (wt i a b c r j s) - 1 := fun r j s => by
    linarith [Real.add_one_le_exp (wt i a b c r j s), wt_nonneg i a b c r j s]
  have le : ∑ r ∈ range (n / 1000), ∑ j, ∑ s, (Real.exp (W r j s) - 1) ≤
      ∑ r, ∑ j, ∑ s, (Real.exp (wt i a b c r j s) - 1) := by
    rw [sum_rows' fun r => ∑ j, ∑ s, (Real.exp (W r j s) - 1)]
    refine sum_le_sum fun r _ => ?_
    simp only [Wr]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun j _ => sum_nonneg fun s _ => nn r j s
  refine (mul_le_mul_of_nonneg_left (le.trans (sum_exp_wt_le (by omega) (by omega) ha hb hc)) (by positivity)).trans
    (le_of_eq ?_)
  field_simp
  ring

end Spectre.Heavy
