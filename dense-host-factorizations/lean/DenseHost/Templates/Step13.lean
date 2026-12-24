module

public import DenseHost.Steps
public import DenseHost.Encoding
public import DenseHost.OpNorm
public import OneFactorizations.Cumulants.Taylor

@[expose] public section

/-!
# Part (iii) from parts (i), (ii), the expansion of `z_j` and the product of the complete graph
-/

namespace DenseHost.Templates

open Finset Filter Equiv Matrix OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

/-! ## Limits -/

lemma ttN : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)

lemma ev_div (B : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, B / ((2 * n : ℕ) : ℝ) ≤ η :=
  (ttN.const_div_atTop B).eventually_le_const hη

/-! ## Stirling for `(2n-1)!!` -/

def lpm (n : ℕ) : ℝ := Real.log ((2 * n - 1).doubleFactorial : ℝ)

def lpmA (n : ℕ) : ℝ :=
  lpm n - ((n : ℝ) * Real.log (2 * n) - n + Real.log 2 / 2)

lemma pm_fact {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n - 1).doubleFactorial : ℝ) * (2 ^ n * n.factorial) = (2 * n).factorial := by
  have h := Nat.factorial_eq_mul_doubleFactorial (2 * n - 1)
  rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.doubleFactorial_two_mul] at h
  have : (2 * n - 1).doubleFactorial * (2 ^ n * n.factorial) = (2 * n).factorial := by
    rw [h]; ring
  exact_mod_cast this

lemma log_fact {m : ℕ} (hm : 1 ≤ m) : Real.log (m.factorial : ℝ) =
    Real.log (Stirling.stirlingSeq m) + Real.log (2 * m) / 2 + m * (Real.log m - 1) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := pow_ne_zero _ (div_ne_zero m0.ne' (Real.exp_pos 1).ne')
  have h3 : Stirling.stirlingSeq m ≠ 0 := by
    unfold Stirling.stirlingSeq
    exact div_ne_zero (by exact_mod_cast m.factorial_pos.ne') (mul_ne_zero h1 h2)
  have e : (m.factorial : ℝ) = Stirling.stirlingSeq m * (Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m) := by
    unfold Stirling.stirlingSeq; field_simp
  rw [e, Real.log_mul h3 (mul_ne_zero h1 h2), Real.log_mul h1 h2, Real.log_sqrt (by positivity),
    Real.log_pow, Real.log_div m0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma lpmA_eq {n : ℕ} (hn : 1 ≤ n) :
    lpmA n = Real.log (Stirling.stirlingSeq (2 * n)) - Real.log (Stirling.stirlingSeq n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := congrArg Real.log (pm_fact hn)
  have d0 : ((2 * n - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have f0 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_pos.ne'
  rw [Real.log_mul d0 (mul_ne_zero (by positivity) f0), Real.log_mul (by positivity) f0, Real.log_pow,
    log_fact hn, log_fact (show 1 ≤ 2 * n by omega)] at h
  have e1 : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  rw [e1] at h
  have e2 : Real.log (2 * (2 * (n : ℝ))) = Real.log 2 + Real.log (2 * n) :=
    Real.log_mul two_ne_zero (by positivity)
  have e3 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n := Real.log_mul two_ne_zero n0.ne'
  rw [e2] at h
  unfold lpmA lpm
  rw [e3] at h ⊢
  linear_combination h

lemma lpmA_tendsto : Tendsto lpmA atTop (𝓝 0) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h1 : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    h.log hp
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  have h3 := (h1.comp h2).sub h1
  rw [sub_self] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (lpmA_eq hn).symm

/-- `log (1 - x)` to the third order. -/
lemma log_three {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |x + x ^ 2 / 2 + x ^ 3 / 3 + Real.log (1 - x)| ≤ 2 * x ^ 4 := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 3
  simp only [sum_range_succ, sum_range_zero, abs_of_nonneg h0] at h
  norm_num at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg h0 4]

/-- The increments of the corrected remainder are summable. -/
lemma lpmA_step {n : ℕ} (hn : 1 ≤ n) :
    |lpmA (n + 1) - lpmA n - 1 / (24 * (n : ℝ) ^ 2)| ≤ 20 / (n : ℝ) ^ 3 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : lpm (n + 1) = lpm n + Real.log (2 * n + 1) := by
    unfold lpm
    have : (2 * (n + 1) - 1).doubleFactorial = (2 * n + 1) * (2 * n - 1).doubleFactorial := by
      rw [show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * n - 1 + 2 = 2 * n + 1 by omega]
    rw [this, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : 2 * n + 1 ≠ 0))
      (by exact_mod_cast (Nat.doubleFactorial_pos _).ne')]
    push_cast; ring
  set x : ℝ := 1 / (n + 1) with hx
  set z : ℝ := 1 / (2 * n + 2) with hz
  have x0 : 0 ≤ x := by positivity
  have z0 : 0 ≤ z := by positivity
  have x2 : x ≤ 1 / 2 := by rw [hx]; exact one_div_le_one_div_of_le two_pos (by linarith)
  have z2 : z ≤ 1 / 2 := by rw [hz]; exact one_div_le_one_div_of_le two_pos (by linarith)
  have lx : Real.log (2 * (n : ℝ)) = Real.log (2 * n + 2) + Real.log (1 - x) := by
    have e : 1 - x = n / (n + 1) := by rw [hx]; field_simp; ring
    rw [e, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have lz : Real.log (2 * (n : ℝ) + 1) = Real.log (2 * n + 2) + Real.log (1 - z) := by
    have e : 1 - z = (2 * n + 1) / (2 * n + 2) := by rw [hz]; field_simp; ring
    rw [e, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have key : lpmA (n + 1) - lpmA n = 1 + (n : ℝ) * Real.log (1 - x) + Real.log (1 - z) := by
    unfold lpmA
    rw [hd]
    have e : 2 * ((n + 1 : ℕ) : ℝ) = 2 * n + 2 := by push_cast; ring
    rw [e, lz, lx]
    push_cast; ring
  have hX := log_three x0 x2
  have hZ := log_three z0 z2
  set ex := x + x ^ 2 / 2 + x ^ 3 / 3 + Real.log (1 - x) with hex
  set ez := z + z ^ 2 / 2 + z ^ 3 / 3 + Real.log (1 - z) with hez
  have e1 : Real.log (1 - x) = ex - (x + x ^ 2 / 2 + x ^ 3 / 3) := by rw [hex]; ring
  have e2 : Real.log (1 - z) = ez - (z + z ^ 2 / 2 + z ^ 3 / 3) := by rw [hez]; ring
  have alg : 1 - (n : ℝ) * (x + x ^ 2 / 2 + x ^ 3 / 3) - (z + z ^ 2 / 2 + z ^ 3 / 3) - 1 / (24 * (n : ℝ) ^ 2) =
      (5 * (n : ℝ) ^ 2 - 3 * n - 1) / (24 * (n : ℝ) ^ 2 * (n + 1) ^ 3) := by
    rw [hx, hz]; field_simp; ring
  have hA : |(5 * (n : ℝ) ^ 2 - 3 * n - 1) / (24 * (n : ℝ) ^ 2 * (n + 1) ^ 3)| ≤ 1 / (n : ℝ) ^ 3 := by
    have h0 : 0 ≤ 5 * (n : ℝ) ^ 2 - 3 * n - 1 := by nlinarith
    rw [abs_of_nonneg (div_nonneg h0 (by positivity)), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : (5 * (n : ℝ) ^ 2 - 3 * n - 1) * n ≤ 24 * (n + 1) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))
    nlinarith
  have hxn : x ≤ 1 / n := by rw [hx]; exact one_div_le_one_div_of_le n0 (by linarith)
  have hzn : z ≤ 1 / n := by rw [hz]; exact one_div_le_one_div_of_le n0 (by linarith)
  have hB : |(n : ℝ) * ex| ≤ 2 / (n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_pos n0]
    refine (mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 hxn 4) two_pos.le))
      n0.le).trans_eq ?_
    field_simp
  have hC : |ez| ≤ 2 / (n : ℝ) ^ 3 := by
    refine hZ.trans ?_
    have h1 : z ^ 4 ≤ (1 / (n : ℝ)) ^ 3 := (pow_le_pow_left₀ z0 hzn 4).trans
      (pow_le_pow_of_le_one (by positivity) ((div_le_one n0).2 n1) (by omega))
    refine (mul_le_mul_of_nonneg_left h1 two_pos.le).trans_eq ?_
    field_simp
  have e3 : lpmA (n + 1) - lpmA n - 1 / (24 * (n : ℝ) ^ 2) =
      (5 * (n : ℝ) ^ 2 - 3 * n - 1) / (24 * (n : ℝ) ^ 2 * (n + 1) ^ 3) + (n * ex + ez) := by
    rw [key, e1, e2, ← alg]; ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add hA ((abs_add_le _ _).trans (add_le_add hB hC))).trans ?_
  have : 0 ≤ 1 / (n : ℝ) ^ 3 := by positivity
  have e4 : 1 / (n : ℝ) ^ 3 + (2 / (n : ℝ) ^ 3 + 2 / (n : ℝ) ^ 3) = 5 * (1 / (n : ℝ) ^ 3) := by ring
  have e5 : 20 / (n : ℝ) ^ 3 = 20 * (1 / (n : ℝ) ^ 3) := by ring
  rw [e4, e5]; linarith

/-- `log (2n-1)!! = n log (2n) - n + log 2 / 2 - 1/(24 n) + o(1/n)`. -/
lemma stirling_pm {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, |lpmA n + 1 / (24 * (n : ℝ))| ≤ η / (n : ℝ) := by
  set h : ℕ → ℝ := fun n => lpmA n + 1 / (24 * (n : ℝ)) with hh
  have hlim : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (24 * (n : ℝ))) atTop (𝓝 0) := by
      have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 24 : ℝ)
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [one_div_mul_one_div]
    have := lpmA_tendsto.add h1
    rwa [add_zero] at this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 100 / η ≤ M := exists_nat_ge _
  filter_upwards [eventually_ge_atTop (max M 1)] with n hn
  have hstep : ∀ m, n ≤ m → |h (m + 1) - h m| ≤ η * (1 / (m : ℝ) - 1 / (m + 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := (le_max_right _ _).trans (hn.trans hm)
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmM : 100 / η ≤ m := hM.trans (by exact_mod_cast (le_max_left _ _).trans (hn.trans hm))
    have h100 : 100 ≤ η * m := by
      rw [div_le_iff₀ hη] at hmM; linarith
    have e : h (m + 1) - h m =
        (lpmA (m + 1) - lpmA m - 1 / (24 * (m : ℝ) ^ 2)) + 1 / (24 * (m : ℝ) ^ 2 * (m + 1)) := by
      simp only [hh]; push_cast; field_simp; ring
    have b1 : |1 / (24 * (m : ℝ) ^ 2 * (m + 1))| ≤ 1 / (m : ℝ) ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (m : ℝ) ^ 3 = (m : ℝ) ^ 2 * m := by ring
      rw [this]
      nlinarith [sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) m0.le]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (lpmA_step hm1) b1).trans ?_)
    have e2 : η * (1 / (m : ℝ) - 1 / (m + 1)) = η / (m * (m + 1)) := by field_simp; ring
    have e3 : 20 / (m : ℝ) ^ 3 + 1 / (m : ℝ) ^ 3 = 21 / (m : ℝ) ^ 3 := by ring
    rw [e2, e3, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 21 * ((m : ℝ) * (m + 1)) ≤ (η * m) * m ^ 2 := by
      have : 21 * ((m : ℝ) * (m + 1)) ≤ 100 * m ^ 2 := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right h100 (sq_nonneg _))
    nlinarith
  have htel : ∀ k, |h (n + k) - h n| ≤ η * (1 / (n : ℝ) - 1 / ((n + k : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (n + k) (by omega)
      have e : ((n + (k + 1) : ℕ) : ℝ) = ((n + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e, show n + (k + 1) = n + k + 1 by omega]
      have h2 := abs_sub_le (h (n + k + 1)) (h (n + k)) (h n)
      linarith
  have hb : ∀ k, |h (n + k) - h n| ≤ η / n := by
    intro k
    refine (htel k).trans ?_
    have : 0 ≤ η * (1 / ((n + k : ℕ) : ℝ)) := by positivity
    rw [mul_sub, mul_one_div η (n : ℝ)]; linarith
  have hlim2 : Tendsto (fun k => |h (n + k) - h n|) atTop (𝓝 |0 - h n|) := by
    refine (Tendsto.sub ?_ tendsto_const_nhds).abs
    exact hlim.comp (tendsto_atTop_mono (fun k => by simp) tendsto_id)
  have := le_of_tendsto' hlim2 hb
  rwa [zero_sub, abs_neg] at this

/-! ## The comparison function `B(j)` -/

/-- `log W(j)`, `W(j) = (j!^2/j^j)^n`. -/
def lW (n j : ℕ) : ℝ := n * (2 * Real.log (j.factorial : ℝ) - j * Real.log j)

def lc : ℝ := Real.log 2 / 2 + 1 / 4

def lB (n j : ℕ) : ℝ := lc + lW n j - lW n (j - 1)

lemma lB_approx {n j : ℕ} (hj : 2 ≤ j) :
    |lB n j - (lc + n * Real.log j - n + n / (2 * j) + n / (6 * (j : ℝ) ^ 2))| ≤ 3 * n / (j : ℝ) ^ 3 := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have j2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have jm : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  set x : ℝ := 1 / j with hx
  have x0 : 0 ≤ x := by positivity
  have x2 : x ≤ 1 / 2 := by rw [hx]; exact one_div_le_one_div_of_le two_pos j2
  have lfac : Real.log (j.factorial : ℝ) = Real.log j + Real.log ((j - 1).factorial : ℝ) := by
    have : j.factorial = j * (j - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    rw [this, Nat.cast_mul, Real.log_mul j0.ne' (by exact_mod_cast (j - 1).factorial_pos.ne')]
  have lx : Real.log ((j : ℝ) - 1) = Real.log j + Real.log (1 - x) := by
    have e : 1 - x = ((j : ℝ) - 1) / j := by rw [hx]; field_simp
    rw [e, ← Real.log_mul j0.ne' (div_ne_zero jm.ne' j0.ne')]
    congr 1; field_simp
  have hX := log_three x0 x2
  set ex := x + x ^ 2 / 2 + x ^ 3 / 3 + Real.log (1 - x) with hex
  have e1 : Real.log (1 - x) = ex - (x + x ^ 2 / 2 + x ^ 3 / 3) := by rw [hex]; ring
  have key : lB n j - (lc + n * Real.log j - n + n / (2 * j) + n / (6 * (j : ℝ) ^ 2)) =
      n * (x ^ 3 / 3 + ((j : ℝ) - 1) * ex) := by
    unfold lB lW
    rw [lfac, hj1, lx, e1, hx]
    field_simp
    ring
  rw [key, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : |x ^ 3 / 3 + ((j : ℝ) - 1) * ex| ≤ 3 * x ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos jm]
    have h2 : ((j : ℝ) - 1) * |ex| ≤ j * (2 * x ^ 4) :=
      mul_le_mul (by linarith) hX (abs_nonneg _) j0.le
    have e : (j : ℝ) * (2 * x ^ 4) = 2 * x ^ 3 := by rw [hx]; field_simp
    have : 0 ≤ x ^ 3 := pow_nonneg x0 3
    linarith
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_
  rw [hx]; field_simp

set_option maxHeartbeats 2000000 in
/-- The main term of Lemma 13.2 is `B(j) e^(-1/(6N))`. -/
lemma main13 {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, c * ((2 * n : ℕ) : ℝ) ≤ j → j ≤ dg n →
      |Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) + ((1 - pdens n j) / pdens n j) / 4 +
          (5 * ((1 - pdens n j) / pdens n j) + ((1 - pdens n j) / pdens n j) ^ 2) / (12 * ((2 * n : ℕ) : ℝ)) -
          (lB n j - 1 / (6 * ((2 * n : ℕ) : ℝ)))| ≤ η / ((2 * n : ℕ) : ℝ) := by
  have h1 : ∀ᶠ n : ℕ in atTop, (10 : ℝ) / c ^ 3 / ((2 * n : ℕ) : ℝ) ≤ η / 4 := ev_div _ (by positivity)
  have h2 : ∀ᶠ n : ℕ in atTop, (3 + c⁻¹) ^ 2 / c / ((2 * n : ℕ) : ℝ) ≤ η / 4 := ev_div _ (by positivity)
  have h3 : ∀ᶠ n : ℕ in atTop, (10 : ℝ) / ((2 * n : ℕ) : ℝ) ≤ η / 4 := ev_div _ (by positivity)
  have h4 : ∀ᶠ n : ℕ in atTop, max (20 : ℝ) (2 / c) ≤ ((2 * n : ℕ) : ℝ) := ttN.eventually_ge_atTop _
  filter_upwards [stirling_pm (show 0 < η / 8 by positivity), h1, h2, h3, h4] with n hs h1n h2n h3n h4n
  intro j hj hjd
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N20 : (20 : ℝ) ≤ N := (le_max_left _ _).trans h4n
  have N0 : (0 : ℝ) < N := by linarith
  have hNn : N = 2 * (n : ℝ) := by rw [hN]; push_cast; ring
  have n10 : (10 : ℝ) ≤ n := by linarith
  have n1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hcN : 2 ≤ c * N := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h4n) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have j2R : (2 : ℝ) ≤ j := hcN.trans hj
  have j2 : 2 ≤ j := by exact_mod_cast j2R
  have j0 : (0 : ℝ) < j := by linarith
  have hdg : (dg n : ℝ) = N - 1 := by
    rw [hN]; unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have d0 : (0 : ℝ) < N - 1 := by linarith
  have hM : ((matchings (2 * n)).card : ℝ) = ((2 * n - 1).doubleFactorial : ℝ) := by
    rw [matchings_eq_mOn, Common.card_mOn, card_univ, Fintype.card_fin, if_pos (even_two_mul n)]
  have M0 : ((2 * n - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hp : pdens n j = j / (N - 1) := by rw [pdens, hdg]
  have p0 : 0 < pdens n j := by rw [hp]; exact div_pos j0 d0
  set a := (1 - pdens n j) / pdens n j with ha
  have ea : a = N / j - 1 - 1 / j := by rw [ha, hp]; field_simp; ring
  have elog : Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) =
      lpm n + n * (Real.log j - Real.log (N - 1)) := by
    rw [hM, Real.log_mul M0 (pow_ne_zero _ p0.ne'), Real.log_pow, hp, Real.log_div j0.ne' d0.ne']
    rfl
  set y : ℝ := 1 / N with hy
  have y0 : 0 ≤ y := by positivity
  have y2 : y ≤ 1 / 2 := by rw [hy]; exact one_div_le_one_div_of_le two_pos (by linarith)
  have lN : Real.log (N - 1) = Real.log N + Real.log (1 - y) := by
    have e : 1 - y = (N - 1) / N := by rw [hy]; field_simp
    rw [e, ← Real.log_mul N0.ne' (div_ne_zero d0.ne' N0.ne')]
    congr 1; field_simp
  have hY := log_three y0 y2
  set ey := y + y ^ 2 / 2 + y ^ 3 / 3 + Real.log (1 - y) with hey
  have e1 : Real.log (1 - y) = ey - (y + y ^ 2 / 2 + y ^ 3 / 3) := by rw [hey]; ring
  set r1 := -(n : ℝ) * (ey - y ^ 3 / 3) with hr1
  set r2 := lpmA n + 1 / (24 * (n : ℝ)) with hr2
  set r3 := lB n j - (lc + n * Real.log j - n + n / (2 * j) + n / (6 * (j : ℝ) ^ 2)) with hr3
  set r4 := -(1 / (j : ℝ)) * (5 + a + (N / j - 1)) / (12 * N) with hr4
  have key : Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) + a / 4 +
      (5 * a + a ^ 2) / (12 * N) - (lB n j - 1 / (6 * N)) = r1 + r2 - r3 + r4 := by
    have elp : lpm n = lpmA n + ((n : ℝ) * Real.log N - n + Real.log 2 / 2) := by
      unfold lpmA; rw [hNn]; ring
    have eB : lB n j = r3 + (lc + n * Real.log j - n + n / (2 * j) + n / (6 * (j : ℝ) ^ 2)) := by
      rw [hr3]; ring
    have alg : (5 * a + a ^ 2) / (12 * N) = (5 * (N / j - 1) + (N / j - 1) ^ 2) / (12 * N) + r4 := by
      rw [hr4, ea]; field_simp; ring
    rw [elog, lN, e1, elp, eB, alg, hr1, hr2]
    unfold lc
    rw [ea, hy, hNn]
    field_simp
    ring
  have b1 : |r1| ≤ 10 / N / N := by
    rw [hr1, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have h5 : |ey - y ^ 3 / 3| ≤ 3 * y ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 3 / 3)]
      have h6 : y ^ 4 ≤ y ^ 3 := pow_le_pow_of_le_one y0 (by linarith) (by omega)
      have : 0 ≤ y ^ 3 := pow_nonneg y0 3
      linarith
    refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans ?_
    have e : (n : ℝ) * (3 * y ^ 3) = (3 / 2) / N / N := by
      rw [hy, hNn]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) N0.le) N0.le
  have b2 : |r2| ≤ (η / 4) / N := by
    have e : η / 8 / (n : ℝ) = (η / 4) / N := by rw [hNn]; field_simp; ring
    exact hs.trans e.le
  have hji : 1 / (j : ℝ) ≤ c⁻¹ / N := by
    have := one_div_le_one_div_of_le (mul_pos hc N0) hj
    refine this.trans_eq ?_
    rw [one_div, mul_inv, div_eq_mul_inv]
  have b3 : |r3| ≤ (10 / c ^ 3) / N / N := by
    refine (lB_approx (n := n) j2).trans ?_
    have e : 3 * (n : ℝ) / (j : ℝ) ^ 3 = 3 * n * (1 / j) ^ 3 := by rw [one_div, inv_pow, ← div_eq_mul_inv]
    rw [e]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hji 3) (by positivity)).trans ?_
    have e2 : 3 * (n : ℝ) * (c⁻¹ / N) ^ 3 = ((3 / 2) / c ^ 3) / N / N := by
      rw [hNn]; field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) N0.le) N0.le
  have b4 : |r4| ≤ ((3 + c⁻¹) ^ 2 / c) / N / N := by
    have hNj : N / j ≤ c⁻¹ := by
      rw [div_le_iff₀ j0]
      have h5 := mul_le_mul_of_nonneg_left hj (inv_nonneg.2 hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h5
    have hNj0 : 0 ≤ N / j := by positivity
    have hj1 : 1 / (j : ℝ) ≤ 1 := (div_le_one j0).2 (by linarith)
    have a1 : |a| ≤ c⁻¹ + 2 := by
      have : 0 ≤ 1 / (j : ℝ) := by positivity
      rw [ea, abs_le]; constructor <;> linarith [inv_nonneg.2 hc.le]
    have h6 : |5 + a + (N / j - 1)| ≤ 12 * (3 + c⁻¹) := by
      have ci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
      have h7 := abs_le.1 a1
      rw [abs_le]; constructor <;> linarith
    rw [hr4, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / j),
      abs_of_pos (by positivity : (0 : ℝ) < 12 * N)]
    have h8 := mul_le_mul hji h6 (abs_nonneg _) (div_nonneg (inv_nonneg.2 hc.le) N0.le)
    refine (div_le_div_of_nonneg_right h8 (by positivity)).trans ?_
    have e : c⁻¹ / N * (12 * (3 + c⁻¹)) / (12 * N) = ((3 + c⁻¹) / c) / N / N := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hc.le) N0.le) N0.le
    have ci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    nlinarith
  rw [key]
  have t : |r1 + r2 - r3 + r4| ≤ |r1| + |r2| + |r3| + |r4| := by
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
  refine t.trans ?_
  have c1 : 10 / N / N ≤ (η / 4) / N := div_le_div_of_nonneg_right h3n N0.le
  have c3 : (10 / c ^ 3) / N / N ≤ (η / 4) / N := div_le_div_of_nonneg_right h1n N0.le
  have c4 : ((3 + c⁻¹) ^ 2 / c) / N / N ≤ (η / 4) / N := div_le_div_of_nonneg_right h2n N0.le
  have e : η / N = (η / 4) / N + (η / 4) / N + (η / 4) / N + (η / 4) / N := by ring
  rw [e]
  exact add_le_add (add_le_add (add_le_add (b1.trans c1) b2) (b3.trans c3)) (b4.trans c4)

end

end DenseHost.Templates
