module

public import IndepGray.Counterexample.Signed

/-!
# Counting configurations of a given type

`card_FA_le`, `card_FB_le` : entropy bounds for the numbers of choices in the A groups (with no
left group followed by a right group) and in the B groups.  `rate_identity` : the sum of all
exponents is `m F + 6 m log 4`.
-/

@[expose] public section

namespace IndepGray

open Finset Real

theorem L_mul {m : ℝ} (hm : 0 < m) (x : ℝ) : L (m * x) = m * L x + m * x * log m := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · unfold L; rw [log_mul hm.ne' hx]; ring

/-- `k log (k / d) = L k - k log d`, also for `k = 0`. -/
theorem mul_log_div (k : ℕ) {d : ℝ} (hd : 0 < d) : (k : ℝ) * log (k / d) = L k - k * log d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (0 : ℝ) < k := by exact_mod_cast hk
    rw [log_div this.ne' hd.ne']; unfold L; ring

theorem pow_div_pos (k : ℕ) {d : ℝ} (hd : 0 < d) : (0 : ℝ) < ((k : ℝ) / d) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity

theorem sum_optVA (α β γ : ℝ) :
    ∑ o : Option VA, (if lA o = true then α else if rA o = true then β else γ) =
      4 * α + 4 * β + 2 * γ := by
  have h1 : (univ.filter fun o => lA o = true).card = 4 := by decide
  have h2 : ((univ.filter fun o => ¬ lA o = true).filter fun o => rA o = true).card = 4 := by decide
  have h3 : ((univ.filter fun o => ¬ lA o = true).filter fun o => ¬ rA o = true).card = 2 := by
    decide
  rw [sum_ite, sum_ite, sum_const, sum_const, sum_const, h1, h2, h3]
  simp only [nsmul_eq_mul]; push_cast; ring

theorem sum_optVB (α β γ : ℝ) :
    ∑ o : Option VB, (if lB o = true then α else if rB o = true then β else γ) =
      5 * α + 5 * β + γ := by
  have h1 : (univ.filter fun o => lB o = true).card = 5 := by decide
  have h2 : ((univ.filter fun o => ¬ lB o = true).filter fun o => rB o = true).card = 5 := by decide
  have h3 : ((univ.filter fun o => ¬ lB o = true).filter fun o => ¬ rB o = true).card = 1 := by
    decide
  rw [sum_ite, sum_ite, sum_const, sum_const, sum_const, h1, h2, h3]
  simp only [nsmul_eq_mul]; push_cast; ring

theorem lA_rA (o : Option VA) : lA o = true → ¬ rA o = true := by revert o; decide
theorem lB_rB (o : Option VB) : lB o = true → ¬ rB o = true := by revert o; decide

/-- Choices in the B groups with `p` left groups and `q` right groups. -/
def FB (n p q : ℕ) : Finset (B n → Option VB) := univ.filter fun g =>
  (univ.filter fun j => lB (g j) = true).card = p ∧ (univ.filter fun j => rB (g j) = true).card = q

/-- Choices in the A groups with `a` left groups and `b` right groups, with no left group followed
by a right group. -/
noncomputable def FA (n a b : ℕ) : Finset (A n → Option VA) := open Classical in
  univ.filter fun f =>
  (univ.filter fun i => lA (f i) = true).card = a ∧ (univ.filter fun i => rA (f i) = true).card = b ∧
    Chain (fun o => lA o = true) (fun o => rA o = true) f

theorem card_FB_le (n p q : ℕ) (h : p + q ≤ 5 * (n + 1)) :
    ((FB n p q).card : ℝ) ≤ exp (L (5 * (n + 1)) - L p - L q - L (5 * (n + 1) - p - q)
      + (p + q) * log 5) := by
  set e := 5 * (n + 1) - p - q with he
  have hN : (0 : ℝ) < 5 * (n + 1) := by positivity
  have hsum : (p : ℝ) + q + e = 5 * (n + 1) := by
    have : p + q + e = 5 * (n + 1) := by omega
    exact_mod_cast this
  have hN5 : (0 : ℝ) < 5 * (n + 1) * 5 := by positivity
  set w : Option VB → ℝ := fun o => if lB o = true then (p : ℝ) / (5 * (n + 1) * 5) else
    if rB o = true then (q : ℝ) / (5 * (n + 1) * 5) else (e : ℝ) / (5 * (n + 1)) with hw
  have hw0 : ∀ o, 0 ≤ w o := by intro o; simp only [hw]; split_ifs <;> positivity
  have hw1 : ∑ o, w o ≤ 1 := by
    simp only [hw]; rw [sum_optVB]
    apply le_of_eq
    rw [show (5 : ℝ) * (p / (5 * (n + 1) * 5)) + 5 * (q / (5 * (n + 1) * 5)) + e / (5 * (n + 1)) =
      (p + q + e) / (5 * (n + 1)) by field_simp, hsum, div_self hN.ne']
  have c1 := pow_div_pos p hN5
  have c2 := pow_div_pos q hN5
  have c3 := pow_div_pos e hN
  have h1 := card_type_le w hw0 hw1 (FB n p q) (mul_pos (mul_pos c1 c2) c3) (by
    intro g hg
    simp only [FB, mem_filter, mem_univ, true_and] at hg
    simp only [hw]
    rw [prod_type (fun o => lB o = true) (fun o => rB o = true) lB_rB, hg.1, hg.2]
    congr 2
    simp [he, mul_comm])
  refine h1.trans (le_of_eq ?_)
  rw [← exp_log (div_pos one_pos (mul_pos (mul_pos c1 c2) c3)), log_div one_ne_zero
    (mul_pos (mul_pos c1 c2) c3).ne', log_one, log_mul (mul_pos c1 c2).ne' c3.ne',
    log_mul c1.ne' c2.ne', log_pow, log_pow, log_pow, mul_log_div p hN5, mul_log_div q hN5,
    mul_log_div e hN, log_mul hN.ne' (by norm_num)]
  have e1 : (5 * ((n : ℝ) + 1) - p - q) = e := by linarith
  rw [e1]
  congr 1
  have : L (5 * ((n : ℝ) + 1)) = (p + q + e) * log (5 * (n + 1)) := by rw [hsum]; rfl
  rw [this]; ring

theorem alg1 {a b e s t : ℝ} (hs : s = a + e) (ht : t = b + e) (hs0 : 0 < s) (ht0 : 0 < t) :
    4 * (a / (s * 4) * (e / t)) + 4 * (b / (t * 4)) + 2 * (e / s * (e / t) / 2) = 1 := by
  have h1 : 4 * (a / (s * 4) * (e / t)) + 4 * (b / (t * 4)) + 2 * (e / s * (e / t) / 2) =
      ((a + e) / s) * (e / t) + b / t := by field_simp; ring
  rw [h1, ← hs, div_self hs0.ne', one_mul, ← add_div, add_comm, ← ht, div_self ht0.ne']

theorem alg2 {a e s t : ℝ} (hs : s = a + e) (hs0 : 0 < s) (ht0 : 0 < t) :
    4 * (a / (s * 4) * (e / t)) + 4 * 0 + 2 * (e / s * (e / t) / 2) = e / t := by
  have h1 : 4 * (a / (s * 4) * (e / t)) + 4 * 0 + 2 * (e / s * (e / t) / 2) =
      ((a + e) / s) * (e / t) := by field_simp; ring
  rw [h1, ← hs, div_self hs0.ne', one_mul]

theorem alg3 (a b e : ℕ) {s t M : ℝ} (hs : s = a + e) (ht : t = b + e) (hs0 : 0 < s)
    (ht0 : 0 < t) (he1 : (1 : ℝ) ≤ e) (htM : t ≤ M) :
    log (1 / ((e : ℝ) / t) / (((a : ℝ) / (s * 4)) ^ a * ((b : ℝ) / (t * 4)) ^ b *
      ((e : ℝ) / s * (e / t) / 2) ^ e)) ≤
    L s + L t - L a - L b - 2 * L e + (a + b) * log 4 + e * log 2 + log M := by
  have he0 : (0 : ℝ) < e := by linarith
  have hs4 : 0 < s * 4 := by positivity
  have ht4 : 0 < t * 4 := by positivity
  have hu0 : 0 < (e : ℝ) / t := by positivity
  have hs1 : 0 < (e : ℝ) / s := by positivity
  have hγ0 : 0 < (e : ℝ) / s * (e / t) / 2 := by positivity
  have c1 := pow_div_pos a hs4
  have c2 := pow_div_pos b ht4
  have c3 : 0 < ((e : ℝ) / s * (e / t) / 2) ^ e := pow_pos hγ0 e
  have c0 : 0 < 1 / ((e : ℝ) / t) := div_pos one_pos hu0
  have r1 : log (1 / ((e : ℝ) / t)) = log t - log e := by
    rw [log_div one_ne_zero hu0.ne', log_one, log_div he0.ne' ht0.ne']; ring
  have r2 : log (((e : ℝ) / s * (e / t) / 2) ^ e) =
      e * (log e - log s + (log e - log t) - log 2) := by
    rw [log_pow, log_div (mul_pos hs1 hu0).ne' two_ne_zero, log_mul hs1.ne' hu0.ne',
      log_div he0.ne' hs0.ne', log_div he0.ne' ht0.ne']
  have r3 : log (((a : ℝ) / (s * 4)) ^ a) = L a - a * (log s + log 4) := by
    rw [log_pow, mul_log_div a hs4, log_mul hs0.ne' four_ne_zero]
  have r4 : log (((b : ℝ) / (t * 4)) ^ b) = L b - b * (log t + log 4) := by
    rw [log_pow, mul_log_div b ht4, log_mul ht0.ne' four_ne_zero]
  rw [log_div c0.ne' (mul_pos (mul_pos c1 c2) c3).ne', log_mul (mul_pos c1 c2).ne' c3.ne',
    log_mul c1.ne' c2.ne', r1, r2, r3, r4]
  have l1 : log t ≤ log M := log_le_log ht0 htM
  have l2 : 0 ≤ log (e : ℝ) := log_nonneg he1
  have l3 : L s = (a + e) * log s := by rw [← hs]; rfl
  have l4 : L t = (b + e) * log t := by rw [← ht]; rfl
  have l5 : L (e : ℝ) = e * log e := rfl
  rw [l3, l4, l5]
  linarith

theorem card_FA_le (n a b : ℕ) (h : a + b < n + 1) :
    ((FA n a b).card : ℝ) ≤ exp (L ((n + 1) - b) + L ((n + 1) - a) - L a - L b
      - 2 * L ((n + 1) - a - b) + (a + b) * log 4 + ((n + 1) - a - b) * log 2
      + log (n + 1)) := by
  classical
  obtain ⟨e, he⟩ : ∃ e, e = n + 1 - a - b := ⟨_, rfl⟩
  have hsum : (a : ℝ) + b + e = n + 1 := by
    have : a + b + e = n + 1 := by omega
    exact_mod_cast this
  have he1 : (1 : ℝ) ≤ e := by
    have : 1 ≤ e := by omega
    exact_mod_cast this
  have ha0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (n + 1) - b := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (n + 1) - a := ⟨_, rfl⟩
  have hs' : s = a + e := by rw [hs]; linarith
  have ht' : t = b + e := by rw [ht]; linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have he0 : (0 : ℝ) < e := by linarith
  have hs4 : 0 < s * 4 := by positivity
  have ht4 : 0 < t * 4 := by positivity
  have hu0 : 0 < (e : ℝ) / t := by positivity
  have hu1 : (e : ℝ) / t ≤ 1 := by rw [div_le_one ht0]; linarith
  have hγ0 : 0 < (e : ℝ) / s * (e / t) / 2 := by positivity
  obtain ⟨w, hw⟩ : ∃ w : Option VA → ℝ, w = fun o => if lA o = true then (a : ℝ) / (s * 4) else
    if rA o = true then (b : ℝ) / (t * 4) else (e : ℝ) / s * (e / t) / 2 := ⟨_, rfl⟩
  have hw0 : ∀ o, 0 ≤ w o := by intro o; rw [hw]; dsimp only; split_ifs <;> positivity
  have h1 : ∑ o, w o * (if lA o = true then (e : ℝ) / t else 1) ≤ 1 := by
    have : ∀ o, w o * (if lA o = true then (e : ℝ) / t else 1) =
        if lA o = true then (a : ℝ) / (s * 4) * (e / t) else
        if rA o = true then (b : ℝ) / (t * 4) else (e : ℝ) / s * (e / t) / 2 := by
      intro o; rw [hw]; dsimp only
      by_cases h1 : lA o = true
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, mul_one]
    rw [sum_congr rfl fun o _ => this o, sum_optVA, alg1 hs' ht' hs0 ht0]
  have h2 : ∑ o, (if rA o = true then 0 else w o * (if lA o = true then (e : ℝ) / t else 1)) ≤
      (e : ℝ) / t := by
    have : ∀ o, (if rA o = true then 0 else w o * (if lA o = true then (e : ℝ) / t else 1)) =
        if lA o = true then (a : ℝ) / (s * 4) * (e / t) else if rA o = true then 0 else
          (e : ℝ) / s * (e / t) / 2 := by
      intro o
      have h := lA_rA o
      rw [hw]; dsimp only
      by_cases h1 : lA o = true
      · rw [ite_eq_right (h h1), ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
      · by_cases h2 : rA o = true
        · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2,
            ite_eq_right h2, mul_one]
    rw [sum_congr rfl fun o _ => this o, sum_optVA, alg2 hs' hs0 ht0]
  have c1 := pow_div_pos a hs4
  have c2 := pow_div_pos b ht4
  have c3 : 0 < ((e : ℝ) / s * (e / t) / 2) ^ e := pow_pos hγ0 e
  have h3 := card_chain_le w hw0 (fun o => lA o = true) (fun o => rA o = true) hu0 hu1 h1 h2
    (FA n a b) (mul_pos (mul_pos c1 c2) c3) (by
      intro f hf
      simp only [FA, mem_filter, mem_univ, true_and] at hf
      rw [hw, prod_type (fun o => lA o = true) (fun o => rA o = true) lA_rA, hf.1, hf.2.1,
        Fintype.card_fin, ← he])
    (by
      intro f hf
      simp only [FA, mem_filter, mem_univ, true_and] at hf
      exact hf.2.2)
  refine h3.trans ?_
  rw [← exp_log (div_pos (div_pos one_pos hu0) (mul_pos (mul_pos c1 c2) c3))]
  apply exp_le_exp.2
  have e1 : ((n : ℝ) + 1 - a - b) = e := by linarith
  rw [e1, ← hs, ← ht]
  exact alg3 a b e hs' ht' hs0 ht0 he1 (by linarith)

/-- The rate of the event `σ S ∩ T = ∅`. -/
noncomputable def rho (N s t : ℝ) : ℝ := L (N - s) + L (N - t) - L N - L (N - s - t)

theorem rho_mul {N : ℝ} (hN : 0 < N) (s t : ℝ) :
    rho N (N * s) (N * t) = N * (L (1 - s) + L (1 - t) - L (1 - s - t)) := by
  unfold rho
  rw [show N - N * s = N * (1 - s) by ring, show N - N * t = N * (1 - t) by ring,
    show N * (1 - s) - N * t = N * (1 - s - t) by ring, L_mul hN, L_mul hN, L_mul hN]
  unfold L; ring

/-- The sum of all exponents. -/
theorem rate_identity {m : ℝ} (hm : 0 < m) (x y p q : ℝ) :
    (L (m - m * y) + L (m - m * x) - L (m * x) - L (m * y) - 2 * L (m - m * x - m * y)
        + (m * x + m * y) * log 4 + (m - m * x - m * y) * log 2)
      + (L (5 * m) - L (5 * m * p) - L (5 * m * q) - L (5 * m - 5 * m * p - 5 * m * q)
        + (5 * m * p + 5 * m * q) * log 5)
      + (5 * rho (5 * m) (5 * m * p) (5 * m * q) + rho (5 * m) (5 * (m * x)) (5 * m * q)
        + rho (5 * m) (5 * (m * y)) (5 * m * p) + rho (4 * m) (m * x) (m * y))
      = m * F x y p q + 6 * m * log 4 := by
  have h5 : 0 < 5 * m := by positivity
  have h4 : 0 < 4 * m := by positivity
  rw [rho_mul h5, show 5 * (m * x) = 5 * m * x by ring, rho_mul h5,
    show 5 * (m * y) = 5 * m * y by ring, rho_mul h5,
    show m * x = 4 * m * (x / 4) by ring, show m * y = 4 * m * (y / 4) by ring, rho_mul h4,
    show 4 * m * (x / 4) = m * x by ring, show 4 * m * (y / 4) = m * y by ring,
    show m - m * y = m * (1 - y) by ring, show m - m * x = m * (1 - x) by ring,
    show m * (1 - x) - m * y = m * (1 - x - y) by ring,
    show 5 * m - 5 * m * p = 5 * m * (1 - p) by ring,
    show 5 * m * (1 - p) - 5 * m * q = 5 * m * (1 - p - q) by ring,
    L_mul hm, L_mul hm, L_mul hm, L_mul hm, L_mul hm, L_mul h5, L_mul h5, L_mul h5]
  unfold F
  rw [show 1 - x / 4 - y / 4 = 1 - (x + y) / 4 by ring, show 1 - y - p = 1 - p - y by ring,
    show L (5 * m) = 5 * m * log (5 * m) from rfl]
  ring

end IndepGray
