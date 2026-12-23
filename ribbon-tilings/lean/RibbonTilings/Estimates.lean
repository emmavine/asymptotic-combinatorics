module

public import RibbonTilings.Average
public import RibbonTilings.ClosingProof

/-!
# The estimates, and the theorems without hypotheses

`log (e n / π) - 7 / √n ≤ μ_n log 2`, hence the limits of `τ_n - log₂ n` and `μ_n - log₂ n`.
Here `m = ⌈2 √n⌉` letters of each colour. The article takes `⌈√n⌉` and obtains a better constant than 7;
that constant is not proved here.
-/

@[expose] public section

open scoped Real Topology
open Finset Filter

namespace RibbonTilings

/-! ## Numerical facts -/

lemma log_le_quarter {s : ℝ} (hs : 12 ≤ s) : Real.log s ≤ s / 4 := by
  have h12 : Real.log 12 ≤ 5 / 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e : Real.exp (5 / 2) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h3 : (2.718 : ℝ) * 2.718 ≤ Real.exp 1 * Real.exp 1 :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
    have h4 : (2.718 : ℝ) * 2.718 * (13 / 8) ≤ Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) :=
      mul_le_mul h3 (by linarith) (by norm_num) (by positivity)
    rw [e]; norm_num at h4 ⊢; linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / 12 by positivity)
  rw [Real.log_div (by linarith) (by norm_num)] at h
  linarith

lemma log_three_le : Real.log 3 ≤ 11 / 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have e : Real.exp (11 / 10) = Real.exp 1 * Real.exp (1 / 10) := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  have h3 : (2.718 : ℝ) * (1105 / 1000) ≤ Real.exp 1 * Real.exp (1 / 10) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  rw [e]; norm_num at h3 ⊢; linarith

/-- The finite range, where the bound with one letter of each colour is enough. -/
lemma small_range {n : ℕ} (hn : 0 < n) (h : n ≤ 150) :
    Real.log n + 1 - Real.log π - 7 / Real.sqrt n ≤ Real.log (((n : ℝ) + 1) / 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : Real.log 2 + 1 - Real.log π ≤ 56 / 100 := by
    have h1 : 2 * Real.exp 1 / π ≤ Real.exp (56 / 100) := by
      have e1 := Real.exp_one_lt_d9
      have p := Real.pi_gt_d2
      have s := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 56 / 100 by norm_num) 4
      norm_num [sum_range_succ, Nat.factorial] at s
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.exp_pos (56 / 100 : ℝ)]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp, Real.log_div (by positivity) Real.pi_ne_zero,
      Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp] at h2
    exact h2
  have s7 : 56 / 100 ≤ 7 / Real.sqrt n := by
    have sq : Real.sqrt n ≤ 25 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) ≤ 150 := by exact_mod_cast h
      linarith [show (150 : ℝ) ≤ (25 / 2) ^ 2 by norm_num]
    rw [le_div_iff₀ (Real.sqrt_pos.2 n0)]
    linarith
  have h3 : Real.log n - Real.log 2 ≤ Real.log (((n : ℝ) + 1) / 2) := by
    rw [← Real.log_div n0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  linarith

/-- `(2 m)! / (2 ^ m m!) ≤ √2 (2 m / e) ^ m`, in logarithmic form. -/
lemma sum_log_odd_le (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range m, Real.log (2 * j + 1) ≤ Real.log 2 / 2 + m * Real.log (2 * m / Real.exp 1) := by
  have prod : ∀ k : ℕ, (∏ j ∈ range k, (2 * (j : ℝ) + 1)) * (2 ^ k * k.factorial)
      = (2 * k).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [← ih, pow_succ]; ring
  have e : ∑ j ∈ range m, Real.log (2 * j + 1) = Real.log ((2 * m).factorial)
      - (m * Real.log 2 + Real.log (m.factorial)) := by
    rw [← Real.log_prod fun j _ => by positivity, ← prod m,
      Real.log_mul (prod_pos fun j _ => by positivity).ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have stir : ∀ k : ℕ, 0 < k → Real.log (k.factorial) = Real.log (Stirling.stirlingSeq k)
      + Real.log (2 * k) / 2 + k * (Real.log k - 1) := by
    intro k hk
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have sp : 0 < Stirling.stirlingSeq k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact Stirling.stirlingSeq'_pos j
    have : (k.factorial : ℝ)
        = Stirling.stirlingSeq k * (Real.sqrt (2 * k) * (k / Real.exp 1) ^ k) := by
      unfold Stirling.stirlingSeq
      have : Real.sqrt (2 * k) * (k / Real.exp 1) ^ k ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' (pow_ne_zero _ (by positivity))
      field_simp
    rw [this, Real.log_mul sp.ne'
        (mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' (pow_ne_zero _ (by positivity))),
      Real.log_mul (Real.sqrt_pos.2 (by positivity)).ne' (pow_ne_zero _ (by positivity)),
      Real.log_sqrt (by positivity), Real.log_pow, Real.log_div k0.ne' (Real.exp_pos 1).ne',
      Real.log_exp]
    ring
  have mono : Real.log (Stirling.stirlingSeq (2 * m)) ≤ Real.log (Stirling.stirlingSeq m) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h := Stirling.stirlingSeq'_antitone (show j ≤ 2 * j + 1 by omega)
    simp only [Function.comp, Nat.succ_eq_add_one] at h
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    exact Real.log_le_log (Stirling.stirlingSeq'_pos _) h
  have l2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log m :=
    Real.log_mul two_ne_zero m0.ne'
  have l4m : Real.log (2 * ((2 * m : ℕ) : ℝ)) = Real.log 2 + Real.log 2 + Real.log m := by
    push_cast
    rw [Real.log_mul two_ne_zero (mul_ne_zero two_ne_zero m0.ne'), l2m]; ring
  rw [e, stir (2 * m) (by omega), stir m hm, l4m,
    Real.log_div (mul_ne_zero two_ne_zero m0.ne') (Real.exp_pos 1).ne', Real.log_exp, l2m]
  push_cast
  rw [l2m]
  linarith

lemma log_sig_ge (N m : ℕ) (hm : 0 < m) (h : m ≤ N) :
    m * Real.log ((2 * N + 1) / π) - (Real.log 2 / 2 + m * Real.log (2 * m / Real.exp 1))
      ≤ Real.log (sig N m) := by
  have pos : ∀ j : Fin m, 0 < 2 * Real.sin (th N j / 2) := fun j =>
    mul_pos two_pos (sin_half_pos j h)
  have e : Real.log (sig N m) = -∑ j ∈ range m, Real.log (2 * Real.sin (th N j / 2)) := by
    unfold sig
    rw [Real.log_prod fun j _ => (inv_pos.2 (pos j)).ne',
      ← Fin.sum_univ_eq_sum_range (fun j => Real.log (2 * Real.sin (th N j / 2))),
      ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => Real.log_inv _
  have le : ∑ j ∈ range m, Real.log (2 * Real.sin (th N j / 2))
      ≤ ∑ j ∈ range m, (Real.log (2 * j + 1) - Real.log ((2 * N + 1) / π)) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.1 hj
    have p := pos ⟨j, hj'⟩
    simp only at p
    rw [← Real.log_div (by positivity) (div_ne_zero (by positivity) Real.pi_ne_zero)]
    refine Real.log_le_log p ?_
    have h1 := Real.sin_le (show 0 ≤ th N j / 2 by unfold th; positivity)
    have e : (2 * (j : ℝ) + 1) / ((2 * N + 1) / π) = th N j := by
      unfold th; rw [div_div_eq_mul_div]
    rw [e]; linarith
  have := sum_log_odd_le m hm
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at le
  rw [e]
  linarith

/-! ## The value of one cycle -/

/-- The contribution of one bin: unequal bins compensate the empty ones. -/
lemma bin_bound {ρ r K l : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) (hK : 0 < K) (hl : 0 ≤ l)
    (small : l / (Real.exp 1 * K) ≤ (1 - Real.log 2) / 2 * r) :
    ρ * Real.log (K * r) + ρ - r - ρ * (l * Real.exp (-(K * r / 2)))
      ≤ ρ * Real.log (K * ρ) - l * (ρ * Real.exp (-(K * ρ))) := by
  rcases hρ.lt_or_eq with h | h
  swap
  · rw [← h]; simp; exact hr.le
  set x := ρ / r with hx
  have xpos : 0 < x := div_pos h hr
  have ρx : ρ = x * r := by rw [hx]; field_simp
  have split : Real.log (K * ρ) = Real.log (K * r) + Real.log x := by
    rw [← Real.log_mul (mul_pos hK hr).ne' xpos.ne']
    congr 1; rw [ρx]; ring
  have Φ : 0 ≤ ρ * Real.log x - ρ + r := by
    have h1 := Real.one_sub_inv_le_log_of_pos xpos
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have e : ρ * (1 - x⁻¹) = ρ - r := by
      rw [ρx]; field_simp
    rw [e] at h2
    linarith
  have expo : 0 ≤ ρ * (l * Real.exp (-(K * r / 2))) := by positivity
  rcases le_or_gt ρ (r / 2) with hc | hc
  · have x2 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ hr]; linarith
    -- tangent of `x log x` at `1 / 2`
    have tangent : 1 / 2 - Real.log 2 / 2 ≤ x * Real.log x - x + 1 := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 2 * x by positivity)
      rw [Real.log_mul two_ne_zero xpos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 xpos.le
      have e : x * (1 - (2 * x)⁻¹) = x - 1 / 2 := by field_simp
      rw [e] at h2
      have l2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      nlinarith
    have Φ2 : (1 - Real.log 2) / 2 * r ≤ ρ * Real.log x - ρ + r := by
      have := mul_le_mul_of_nonneg_right tangent hr.le
      have e : (x * Real.log x - x + 1) * r = ρ * Real.log x - ρ + r := by rw [ρx]; ring
      rw [e] at this
      linarith
    have cost : l * (ρ * Real.exp (-(K * ρ))) ≤ l / (Real.exp 1 * K) := by
      have h1 : ρ * Real.exp (-(K * ρ)) ≤ 1 / (Real.exp 1 * K) := by
        have h2 := Real.add_one_le_exp (K * ρ - 1)
        have e : Real.exp (K * ρ - 1) = Real.exp (K * ρ) / Real.exp 1 := Real.exp_sub _ _
        rw [e, sub_add_cancel, le_div_iff₀ (Real.exp_pos 1)] at h2
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_left h1 hl
      rwa [mul_one_div] at this
    rw [split]
    linarith
  · have e1 : Real.exp (-(K * ρ)) ≤ Real.exp (-(K * r / 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := mul_le_mul_of_nonneg_left hc.le hK.le
      linarith
    have cost : l * (ρ * Real.exp (-(K * ρ))) ≤ ρ * (l * Real.exp (-(K * r / 2))) := by
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hl h.le)
      linarith
    rw [split]
    linarith

set_option maxHeartbeats 1000000 in
/-- **The entropy of one cycle is at least `m (log (e n / π) - 7 / √n)`.** -/
lemma value_ge {n m N : ℕ} (hn : 150 ≤ n) (hm1 : 2 * Real.sqrt n ≤ m)
    (hm2 : (m : ℝ) ≤ 2 * Real.sqrt n + 1) (hN : N + m = n) (hmN : m ≤ N)
    (O : OneColour (Cf N m) m (N + m)) (hσ : O.σ = sig N m) :
    (m : ℝ) * (Real.log n + 1 - Real.log π - 7 / Real.sqrt n) ≤ value O n := by
  set s := Real.sqrt n with hs
  have n150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
  have s2 : s ^ 2 = n := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have s12 : 12.2 ≤ s := by
    rw [hs]
    refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) n150)
  have s0 : (0 : ℝ) < s := by linarith
  have m0 : (0 : ℝ) < m := by linarith
  have mpos : 0 < m := by exact_mod_cast m0
  have n0 : (0 : ℝ) < n := by linarith
  have K0 : (0 : ℝ) < n - 2 := by linarith
  have Bn : ((N + m : ℕ) : ℝ) = n := by exact_mod_cast hN
  have Nm : (N : ℝ) = n - m := by
    have : (N : ℝ) + m = n := by exact_mod_cast hN
    linarith
  have ls : Real.log s ≤ s / 4 := log_le_quarter (by linarith)
  have ln : Real.log n = 2 * Real.log s := by rw [← s2, Real.log_pow]; norm_num
  have ln0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have l2 := Real.log_two_lt_d9
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  set r : ℝ := m / n with hr
  have rpos : 0 < r := div_pos m0 n0
  have small : Real.log n / (Real.exp 1 * (n - 2)) ≤ (1 - Real.log 2) / 2 * r := by
    have r2 : 2 / s ≤ r := by
      rw [hr, div_le_div_iff₀ s0 n0, ← s2]
      have := mul_le_mul_of_nonneg_right hm1 s0.le
      nlinarith
    have h1 : (1 - Real.log 2) / s ≤ (1 - Real.log 2) / 2 * r := by
      have := mul_le_mul_of_nonneg_left r2 (show 0 ≤ (1 - Real.log 2) / 2 by linarith)
      have e : (1 - Real.log 2) / 2 * (2 / s) = (1 - Real.log 2) / s := by field_simp
      rwa [e] at this
    refine le_trans ?_ h1
    have e1 := Real.exp_one_gt_d9
    rw [div_le_div_iff₀ (mul_pos (Real.exp_pos 1) K0) s0]
    have h2 : Real.log n * s ≤ s ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right ls s0.le
      rw [ln]; nlinarith
    have h3 : (0.8 : ℝ) ≤ (1 - Real.log 2) * Real.exp 1 := by
      have := mul_le_mul (show (0.306 : ℝ) ≤ 1 - Real.log 2 by linarith)
        (show (2.718 : ℝ) ≤ Real.exp 1 by linarith) (by norm_num) (by linarith)
      norm_num at this ⊢; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 K0.le
    have h5 : s ^ 2 / 2 ≤ 0.8 * ((n : ℝ) - 2) := by rw [s2]; linarith
    linarith
  -- sum over the bins
  have sumρ : ∑ b ∈ Icc (1 : ℤ) (N + m : ℕ), rho O b = m := by
    unfold rho
    rw [← sum_div, sum_add_distrib, sum_occp, sum_occp]
    ring
  have card : (Icc (1 : ℤ) (N + m : ℕ)).card = n := by
    rw [Int.card_Icc]; omega
  set e := Real.exp (-(((n : ℝ) - 2) * r / 2)) with he
  have bins : (m : ℝ) * Real.log (((n : ℝ) - 2) * r) - m * (Real.log n * e)
      ≤ ∑ b ∈ Icc (1 : ℤ) (N + m : ℕ), (rho O b * Real.log (((n : ℝ) - 2) * rho O b)
        - Real.log (N + m : ℕ) * (rho O b * Real.exp (-(((n : ℝ) - 2) * rho O b)))) := by
    have each : ∀ b ∈ Icc (1 : ℤ) (N + m : ℕ),
        rho O b * Real.log (((n : ℝ) - 2) * r) + rho O b - r - rho O b * (Real.log n * e)
          ≤ rho O b * Real.log (((n : ℝ) - 2) * rho O b)
            - Real.log (N + m : ℕ) * (rho O b * Real.exp (-(((n : ℝ) - 2) * rho O b))) := by
      intro b _
      have r0 : 0 ≤ rho O b := by
        unfold rho
        linarith [occp_nonneg (O := O) true b, occp_nonneg (O := O) false b]
      rw [Bn]
      exact bin_bound r0 rpos K0 ln0 small
    refine le_trans (le_of_eq ?_) (sum_le_sum each)
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sumρ, sum_const,
      card, nsmul_eq_mul]
    have : (n : ℝ) * r = m := by rw [hr]; field_simp
    rw [this]; ring
  have norm := log_sig_ge N m mpos hmN
  rw [← hσ] at norm
  -- the five error terms
  have e1 : -Real.log (((N : ℝ) + 1 / 2) / n) ≤ 3 / s := by
    have pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos pos n0)
    rw [inv_div] at h1
    have h2 : (n : ℝ) / (N + 1 / 2) - 1 ≤ 3 / s := by
      rw [div_sub_one pos.ne', div_le_div_iff₀ pos s0, Nm, ← s2]
      have h3 : ((m : ℝ)) * s ≤ (2 * s + 1) * s := mul_le_mul_of_nonneg_right hm2 s0.le
      have h4 : 12.2 * s ≤ s * s := mul_le_mul_of_nonneg_right s12 s0.le
      nlinarith
    linarith
  have e2 : -Real.log (((n : ℝ) - 2) / n) ≤ 1 / 2 / s := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos K0 n0)
    rw [inv_div] at h1
    have h2 : (n : ℝ) / (n - 2) - 1 ≤ 1 / 2 / s := by
      rw [div_sub_one K0.ne', div_le_div_iff₀ K0 s0, ← s2]
      have h4 : 12.2 * s ≤ s * s := mul_le_mul_of_nonneg_right s12 s0.le
      nlinarith
    linarith
  have e3 : Real.log 2 / 2 / m ≤ 1 / 4 / s := by
    rw [div_le_div_iff₀ m0 s0]
    have := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 7 / 10 by linarith) s0.le
    nlinarith
  have e4 : Real.log n * e ≤ 1 / s := by
    have h1 : e ≤ Real.exp (-(s - 1)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h2 : (s - 1) * (2 * n) ≤ ((n : ℝ) - 2) * m := by
        have h3 := mul_le_mul_of_nonneg_left hm1 K0.le
        have h4 : ((n : ℝ) - 2) * (2 * s) = 2 * n * s - 4 * s := by ring
        have h5 : 4 * s ≤ 2 * n := by
          rw [← s2]
          have : 12.2 * s ≤ s * s := mul_le_mul_of_nonneg_right s12 s0.le
          nlinarith
        nlinarith
      have e5 : ((n : ℝ) - 2) * r / 2 = ((n : ℝ) - 2) * m / (2 * n) := by
        rw [hr]; field_simp
      rw [e5, le_div_iff₀ (by positivity)]
      exact h2
    have h6 : (s - 1) ^ 3 / 6 ≤ Real.exp (s - 1) := by
      have := Real.pow_div_factorial_le_exp (s - 1) (by linarith) 3
      simpa [Nat.factorial] using this
    have h7 : s ^ 2 / 2 ≤ Real.exp (s - 1) := by
      refine le_trans ?_ h6
      have a : 11.2 ≤ s - 1 := by linarith
      have b : 11.2 * (s - 1) ^ 2 ≤ (s - 1) ^ 3 := by
        have := mul_le_mul_of_nonneg_right a (sq_nonneg (s - 1))
        nlinarith
      nlinarith
    have h8 : Real.log n ≤ s / 2 := by rw [ln]; linarith
    have h9 : e ≤ 2 / s ^ 2 := by
      refine h1.trans ?_
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have h10 := mul_le_mul h8 h9 (Real.exp_pos _).le (by positivity)
    have e11 : s / 2 * (2 / s ^ 2) = 1 / s := by field_simp
    rwa [e11] at h10
  have e5 : 2 * n * Real.log 3 / ((n : ℝ) - 2) / m ≤ 12 / 10 / s := by
    rw [div_div, div_le_div_iff₀ (mul_pos K0 m0) s0]
    have h1 := log_three_le
    have h2 : 2 * (n : ℝ) * Real.log 3 * s ≤ 2 * n * (11 / 10) * s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) s0.le
    have h3 : ((n : ℝ) - 2) * (2 * s) ≤ ((n : ℝ) - 2) * m := mul_le_mul_of_nonneg_left hm1 K0.le
    have h4 : (0 : ℝ) ≤ (2 / 10 * n - 48 / 10) * s := mul_nonneg (by linarith) s0.le
    nlinarith
  -- assembly
  have lrK : Real.log (((n : ℝ) - 2) * r) = Real.log (((n : ℝ) - 2) / n) + Real.log m := by
    rw [← Real.log_mul (div_pos K0 n0).ne' m0.ne']
    congr 1; rw [hr]; ring
  have lN : Real.log ((2 * (N : ℝ) + 1) / π)
      = Real.log 2 + Real.log (((N : ℝ) + 1 / 2) / n) + Real.log n - Real.log π := by
    have pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    rw [← Real.log_mul two_ne_zero (div_pos pos n0).ne',
      ← Real.log_mul (mul_pos two_pos (div_pos pos n0)).ne' n0.ne',
      ← Real.log_div (mul_pos (mul_pos two_pos (div_pos pos n0)) n0).ne' Real.pi_ne_zero]
    congr 1; field_simp
  have l2m : Real.log (2 * (m : ℝ) / Real.exp 1) = Real.log 2 + Real.log m - 1 := by
    rw [Real.log_div (mul_ne_zero two_ne_zero m0.ne') (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul two_ne_zero m0.ne']
  have total : -Real.log (((N : ℝ) + 1 / 2) / n) + -Real.log (((n : ℝ) - 2) / n)
      + Real.log 2 / 2 / m + Real.log n * e + 2 * n * Real.log 3 / ((n : ℝ) - 2) / m ≤ 7 / s := by
    have : 3 / s + 1 / 2 / s + 1 / 4 / s + 1 / s + 12 / 10 / s ≤ 7 / s := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) s0.le
    linarith
  have scaled := mul_le_mul_of_nonneg_left total m0.le
  have d1 : (m : ℝ) * (Real.log 2 / 2 / m) = Real.log 2 / 2 := by field_simp
  have d2 : (m : ℝ) * (2 * n * Real.log 3 / ((n : ℝ) - 2) / m)
      = 2 * n * Real.log 3 / ((n : ℝ) - 2) := by field_simp
  simp only [mul_add, d1, d2] at scaled
  unfold value
  rw [Bn] at bins ⊢
  rw [lrK] at bins
  rw [lN, l2m] at norm
  linarith

/-! ## The theorems -/

/-- Enough legal histories, for `n ≥ 150`. -/
theorem many_histories (n : ℕ) (hn : 150 ≤ n) : ∃ m : ℕ, 0 < m ∧ ∀ r : ℕ,
    Real.exp ((Real.log n + 1 - Real.log π - 7 / Real.sqrt n) * m * ((2 * n * r : ℕ) : ℝ))
      ≤ L n m (sched' n) (2 * n * r) := by
  set s := Real.sqrt n with hs
  set m := ⌈2 * s⌉₊ with hm
  have n150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
  have s2 : s ^ 2 = n := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have s12 : 12.2 ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) n150)
  have hm1 : 2 * s ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 2 * s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have mpos : 0 < m := Nat.ceil_pos.2 (by linarith)
  have mn : 2 * m ≤ n := by
    have : 2 * (m : ℝ) ≤ n := by
      have : 12.2 * s ≤ s * s := mul_le_mul_of_nonneg_right s12 (by linarith)
      nlinarith
    exact_mod_cast this
  have hN : (n - m) + m = n := by omega
  have hmN : m ≤ n - m := by omega
  obtain ⟨O, hσ⟩ := exists_oneColour (n - m) m hmN
  refine ⟨m, mpos, fun r => ?_⟩
  have h1 := value_ge hn hm1 hm2 hN hmN O hσ
  have h2 := log_L_ge (O := O) (n := n) (by omega) (by omega) r
  have h3 : (Real.log n + 1 - Real.log π - 7 / s) * m * ((2 * n * r : ℕ) : ℝ)
      ≤ Real.log (L n m (sched' n) (2 * n * r)) := by
    refine le_trans ?_ h2
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (2 * n * r))
    exact le_trans (le_of_eq (by ring)) this
  have Lpos : (0 : ℝ) < L n m (sched' n) (2 * n * r) := by
    have : 0 < L n m (sched' n) (2 * n * r) := by
      obtain ⟨Y⟩ : Nonempty (Fin n → Cf (n - m) m) := by
        have : Nonempty (Cf (n - m) m) := by
          rcases (univ : Finset (Cf (n - m) m)).eq_empty_or_nonempty with h | ⟨x, -⟩
          · have := O.law_sum true
            rw [h, sum_empty] at this
            exact absurd this zero_ne_one
          · exact ⟨x⟩
        exact inferInstance
      obtain ⟨h, v⟩ := exists_valid (O := O) (sgn n 0) Y
      have hn0 : 0 < n := by omega
      exact lt_of_lt_of_le (total_le_log hn0 (show 0 < n - m + m by omega) _ 0 Y h v).1
        (Nh_le_L _ _ _ v.balanced)
    exact_mod_cast this
  exact (Real.exp_le_exp.2 h3).trans_eq (Real.exp_log Lpos)

theorem manyHistories : ManyHistories := by
  intro ε hε
  have lim : Tendsto (fun n : ℕ => 7 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [(tendsto_order.1 lim).2 ε hε, eventually_ge_atTop 150] with n h1 hn
  obtain ⟨m, hm, h⟩ := many_histories n hn
  refine ⟨m, hm, frequently_atTop.2 fun t => ⟨2 * n * t, ?_, sched' n, le_trans ?_ (h t)⟩⟩
  · exact Nat.le_mul_of_pos_left t (by omega)
  · refine Real.exp_le_exp.2 ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- `log₂ ((n + 1) / 2) ≤ μ_n`: rectangles reach the bound of the stair regions. -/
theorem logb_le_mu' (n : ℕ) (hn : 2 ≤ n) : Real.logb 2 (((n : ℝ) + 1) / 2) ≤ mu n :=
  logb_le_mu closingLemma n hn

/-- The explicit lower bound. -/
theorem log_le_mu (n : ℕ) (hn : 2 ≤ n) :
    Real.log n + 1 - Real.log π - 7 / Real.sqrt n ≤ mu n * Real.log 2 := by
  rcases le_or_gt n 150 with h | h
  · refine (small_range (by omega) h).trans ?_
    have := logb_le_mu' n hn
    unfold Real.logb at this
    exact (div_le_iff₀ (Real.log_pos one_lt_two)).1 this
  · obtain ⟨m, hm, hL⟩ := many_histories n h.le
    refine closingLemma n m hn hm _ (frequently_atTop.2 fun t => ?_)
    exact ⟨2 * n * t, Nat.le_mul_of_pos_left t (by omega), sched' n, hL t⟩

/-- `τ_n - log₂ n → log₂ (e / π)`. -/
theorem tendsto_tau :
    Tendsto (fun n : ℕ => tau n - Real.logb 2 n) atTop (𝓝 (Real.logb 2 (Real.exp 1 / π))) :=
  tau_limit manyHistories

/-- `μ_n - log₂ n → log₂ (e / π)`. -/
theorem tendsto_mu :
    Tendsto (fun n : ℕ => mu n - Real.logb 2 n) atTop (𝓝 (Real.logb 2 (Real.exp 1 / π))) :=
  mu_limit manyHistories closingLemma

/-- The upper bound `U n` is strictly below `log n`. -/
theorem U_lt_log (n : ℕ) (hn : 2 ≤ n) : U n < Real.log n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := Real.log π + Real.log (67 / 75) with hc
  have low : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      c - Real.log n + Real.log y ≤ Real.log (2 * Real.sin (π * y / (2 * n))) := by
    intro y hy
    have y0 := hy.1
    set x := π * y / (2 * n) with hx
    have x0 : 0 < x := by have := Real.pi_pos; positivity
    have x1 : x ≤ 4 / 5 := by
      rw [hx, div_le_iff₀ (by positivity)]
      have p := Real.pi_lt_d2
      have : π * y ≤ π * 1 := mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le
      linarith
    have s1 : x * (67 / 75) ≤ Real.sin x := by
      have h := Real.sin_gt_sub_cube x0
      have : x ^ 3 ≤ x * (16 / 25) := by
        have := mul_le_mul x1 x1 x0.le (by norm_num : (0 : ℝ) ≤ 4 / 5)
        have := mul_le_mul_of_nonneg_left this x0.le
        nlinarith
      nlinarith
    have e : Real.log π + Real.log y + Real.log (67 / 75) - Real.log n
        = Real.log (2 * (x * (67 / 75))) := by
      rw [← Real.log_mul Real.pi_ne_zero y0.ne',
        ← Real.log_mul (mul_pos Real.pi_pos y0).ne' (by norm_num),
        ← Real.log_div (mul_pos (mul_pos Real.pi_pos y0) (by norm_num)).ne' n0.ne']
      congr 1; rw [hx]; field_simp
    have le : Real.log (2 * (x * (67 / 75))) ≤ Real.log (2 * Real.sin x) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have int1 : IntervalIntegrable (fun y => Real.log (2 * Real.sin (π * y / (2 * n))))
      MeasureTheory.volume 0 1 := by
    refine MeromorphicOn.intervalIntegrable_log
      (f := fun y => 2 * Real.sin (π * y / (2 * n))) (fun x _ => ?_)
    refine AnalyticAt.meromorphicAt ?_
    exact analyticAt_const.mul (Real.analyticAt_sin.comp
      ((analyticAt_const.mul analyticAt_id).div_const))
  have int0 : IntervalIntegrable (fun y => c - Real.log n + Real.log y)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log'
  have mono : ∫ y in (0 : ℝ)..1, (c - Real.log n + Real.log y)
      ≤ ∫ y in (0 : ℝ)..1, Real.log (2 * Real.sin (π * y / (2 * n))) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one int0 int1 ?_
    rw [Filter.EventuallyLE, MeasureTheory.Measure.restrict_congr_set
      MeasureTheory.Ioc_ae_eq_Icc.symm]
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc low
  have val : ∫ y in (0 : ℝ)..1, (c - Real.log n + Real.log y) = c - Real.log n - 1 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log]
    simp; ring
  have num : 1 < c := by
    have h1 : Real.exp 1 * Real.exp (3 / 100) < π * (67 / 75) := by
      have a := Real.exp_one_lt_d9
      have b := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 3 / 100 by norm_num)
        (show (3 / 100 : ℝ) < 1 by norm_num)
      have p := Real.pi_gt_d2
      have := mul_le_mul a.le b (Real.exp_pos _).le (by norm_num)
      norm_num at this ⊢
      linarith
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_mul Real.pi_ne_zero (by norm_num)] at h2
    rw [hc]; linarith
  unfold U
  rw [val] at mono
  linarith

end RibbonTilings
