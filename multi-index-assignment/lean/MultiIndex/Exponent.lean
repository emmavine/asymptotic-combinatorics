module

public import MultiIndex.Series
public import MultiIndex.Skeleton

/-!
# The exponent of the terms of the second-moment sum
-/

@[expose] public section

open Filter Topology Finset

namespace MultiIndex

/-- The main part of `log m!`. -/
noncomputable def Lg (m : ℝ) : ℝ := m * Real.log m - m

lemma mul_gg {x y : ℝ} (h0 : 0 < x) (h1 : x ≤ y) :
    x * gg (x / y) = x + (y - x) * (Real.log (y - x) - Real.log y) := by
  have hy : 0 < y := h0.trans_le h1
  unfold gg
  rcases h1.lt_or_eq with h1 | rfl
  · rw [show 1 - x / y = (y - x) / y by field_simp,
      Real.log_div (by linarith) hy.ne']
    field_simp
  · rw [div_self h0.ne']; simp

/-- The exact exponent. -/
lemma exponent_eq {k n r j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) (hrn : r ≤ n) (lc : ℝ) :
    3 * Lg r + Lg (2 * r - 2 * j) + (k - 1) * Lg (n - j) - Lg j - 3 * Lg (r - j) - (k - 1) * Lg n
      - Lg (2 * r - j) - j * (lc - (k - 2) * Real.log n)
      = j * (Lam k ((r:ℝ) / n) ((j:ℝ) / n) - lc) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hjr' : (j:ℝ) ≤ r := by exact_mod_cast hjr
  have hrn' : (r:ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0:ℝ) < r := hj0.trans_le hjr'
  have hn0 : (0:ℝ) < n := hr0.trans_le hrn'
  have g1 := mul_gg hj0 hjr'
  have g2 := mul_gg (y := 2 * (r:ℝ)) hj0 (by linarith)
  have g3 := mul_gg hj0 (hjr'.trans hrn')
  have e1 : (j:ℝ) / n / (r / n) = j / r := by field_simp
  have e2 : (j:ℝ) / n / (2 * (r / n)) = j / (2 * r) := by field_simp
  have e3 : (2 * (r:ℝ) - 2 * j) * Real.log (2 * r - 2 * j)
      = (2 * (r:ℝ) - 2 * j) * (Real.log 2 + Real.log (r - j)) := by
    rcases hjr'.lt_or_eq with h | h
    · rw [show 2 * (r:ℝ) - 2 * j = 2 * (r - j) by ring,
        Real.log_mul two_ne_zero (by linarith)]
    · rw [h]; simp
  have e4 : Real.log (2 * (r:ℝ)) = Real.log 2 + Real.log r := Real.log_mul two_ne_zero hr0.ne'
  rw [e4] at g2
  unfold Lam Lg
  rw [e1, e2, e3, Real.log_div hr0.ne' hn0.ne', Real.log_div hj0.ne' hn0.ne']
  have : (j:ℝ) * (1 - Real.log 2 + 2 * (Real.log r - Real.log n) - (Real.log j - Real.log n)
      - gg (j / r) - gg (j / (2 * r)) + (k - 1) * gg (j / n) - lc)
      = j * (1 - Real.log 2 + 2 * (Real.log r - Real.log n) - (Real.log j - Real.log n))
        - j * gg (j / r) - j * gg (j / (2 * r)) + (k - 1) * (j * gg (j / n)) - j * lc := by ring
  rw [this, g1, g2, g3]
  ring

lemma Lg_le (m : ℕ) : Lg m ≤ Real.log m.factorial := le_log_factorial m

lemma le_Lg {m n : ℕ} (h : m ≤ 2 * n) :
    Real.log m.factorial ≤ Lg m + (1 + Real.log (2 * n + 1)) := by
  have h1 := log_factorial_le m
  have h2 : Real.log ((m:ℝ) + 1) ≤ Real.log (2 * n + 1) :=
    Real.log_le_log (by positivity) (by
      have : (m:ℝ) ≤ 2 * n := by exact_mod_cast h
      linarith)
  unfold Lg; linarith

/-- The logarithm of a term. -/
lemma log_term {k n r j : ℕ} {b : ℝ} (hb : 0 < b) (hjr : j ≤ r) :
    Real.log (term k n r b j) = Real.log r.factorial - Real.log j.factorial
      - Real.log (r - j).factorial
      + (k - 1 : ℕ) * (Real.log (n - j).factorial - Real.log n.factorial) - j * Real.log b
      + 2 * Real.log r.factorial + Real.log (2 * r - 2 * j).factorial
      - 2 * Real.log (r - j).factorial - Real.log (2 * r - j).factorial := by
  have p : ∀ m : ℕ, (0:ℝ) < m.factorial := fun m => by positivity
  unfold term
  rw [Nat.cast_choose ℝ hjr]
  have q1 := p r; have q2 := p j; have q3 := p (r - j); have q4 := p (n - j); have q5 := p n
  have q6 := p (2 * r - 2 * j); have q7 := p (2 * r - j)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_div (by positivity)
    (by positivity), Real.log_inv, Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Upper bound of a term by its exponent. -/
lemma term_le {k n r j : ℕ} {c : ℝ} (hk : 3 ≤ k) (hc : 0 < c) (hj : 1 ≤ j) (hjr : j ≤ r)
    (hrn : r ≤ n) :
    term k n r (c / (n:ℝ) ^ (k - 2)) j ≤ Real.exp ((k + 3) * (1 + Real.log (2 * n + 1))
      + j * (Lam k ((r:ℝ) / n) ((j:ℝ) / n) - Real.log c)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (hj.trans (hjr.trans hrn))
  have hb : 0 < c / (n:ℝ) ^ (k - 2) := by positivity
  have ht : 0 < term k n r (c / (n:ℝ) ^ (k - 2)) j := by
    have : 0 < (r.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjr
    unfold term; positivity
  rw [← Real.log_le_iff_le_exp ht, log_term hb hjr, ← exponent_eq hj hjr hrn,
    Real.log_div hc.ne' (by positivity), Real.log_pow]
  have k1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have k2 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have c1 : ((r - j : ℕ) : ℝ) = r - j := Nat.cast_sub hjr
  have c2 : ((n - j : ℕ) : ℝ) = n - j := Nat.cast_sub (hjr.trans hrn)
  have c3 : ((2 * r - 2 * j : ℕ) : ℝ) = 2 * r - 2 * j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c4 : ((2 * r - j : ℕ) : ℝ) = 2 * r - j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [k1, k2]
  have u1 := le_Lg (m := r) (n := n) (by omega)
  have u2 := le_Lg (m := 2 * r - 2 * j) (n := n) (by omega)
  have u3 := le_Lg (m := n - j) (n := n) (by omega)
  have l1 := Lg_le j
  have l2 := Lg_le (r - j)
  have l3 := Lg_le n
  have l4 := Lg_le (2 * r - j)
  rw [c1] at l2; rw [c2] at u3; rw [c3] at u2; rw [c4] at l4
  have hk0 : (0:ℝ) ≤ k - 1 := by
    have : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have m1 := mul_le_mul_of_nonneg_left u3 hk0
  have m2 := mul_le_mul_of_nonneg_left l3 hk0
  linarith

theorem exponentStep : ExponentStep := by
  intro k ρ ρ' c c' hk h0 h1 h2 hc hcc hL
  have hc' : 0 < c' := hc.trans hcc
  set a : ℝ := Real.log c' - Real.log c with ha
  have ha0 : 0 < a := by have := Real.log_lt_log hc hcc; rw [ha]; linarith
  have hlim := tendsto_poly_exp (k + 4) ((k + 3) * (1 + Real.log 2)) (a := ρ' * a) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun n => Sfrag_nonneg (by positivity)) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hrn : ⌊ρ * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hb : ∀ j ∈ Ioc ⌊ρ' * n⌋₊ ⌊ρ * n⌋₊, term k n ⌊ρ * n⌋₊ (c' / (n:ℝ) ^ (k - 2)) j
      ≤ Real.exp ((k + 3) * (1 + Real.log (2 * n + 1)) - ρ' * a * n) := by
    intro j hj
    rw [mem_Ioc] at hj
    have hj1 : ρ' * n < j := (Nat.floor_lt (by positivity)).1 hj.1
    have hr : ((⌊ρ * n⌋₊ : ℕ) : ℝ) ≤ ρ * n :=
      Nat.floor_le (mul_nonneg (h0.trans h1).le hn0.le)
    have hjr : (j:ℝ) ≤ (⌊ρ * n⌋₊ : ℕ) := by exact_mod_cast hj.2
    have hj0 : (0:ℝ) < j := lt_of_le_of_lt (by positivity) hj1
    refine (term_le hk hc' (by exact_mod_cast hj0) hj.2 hrn).trans (Real.exp_le_exp.2 ?_)
    have b1 : Lam k (((⌊ρ * n⌋₊ : ℕ) : ℝ) / n) ((j:ℝ) / n) ≤ Lam k ρ ((j:ℝ) / n) :=
      Lam_mono k (by positivity) (div_le_div_of_nonneg_right hjr hn0.le) ((div_le_iff₀ hn0).2 hr)
    have b2 := hL ((j:ℝ) / n) ⟨(le_div_iff₀ hn0).2 hj1.le,
      (div_le_iff₀ hn0).2 (hjr.trans hr)⟩
    have b3 : (j:ℝ) * (Lam k (((⌊ρ * n⌋₊ : ℕ) : ℝ) / n) ((j:ℝ) / n) - Real.log c') ≤ j * (-a) :=
      mul_le_mul_of_nonneg_left (by rw [ha]; linarith) hj0.le
    have b4 := mul_le_mul_of_nonneg_right hj1.le ha0.le
    linarith
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [Nat.card_Ioc, nsmul_eq_mul]
  have hcard : ((⌊ρ * n⌋₊ - ⌊ρ' * n⌋₊ : ℕ) : ℝ) ≤ Real.exp (Real.log (n + 1)) := by
    rw [Real.exp_log (by positivity)]
    have : ⌊ρ * n⌋₊ - ⌊ρ' * n⌋₊ ≤ n + 1 := by omega
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : Real.log (2 * n + 1) ≤ Real.log 2 + Real.log (n + 1) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ k + 3)
  push_cast
  linarith

end MultiIndex
