module

public import TwoFactorizations.GaussMain

/-!
# The proof of `GaussIntegral`

`N = 2n + 1`, `a = N^(1/200)`, `3 ≤ k ≤ 2a`, `ρ = a^(-80) = N^(-2/5)`. The constant of the typical profiles is `1`.
-/

@[expose] public section

namespace TwoFactorizations.Gauss

open Finset MeasureTheory Filter
open OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

set_option maxRecDepth 20000

noncomputable section

variable {k N m : ℕ} {a : ℝ}

lemma G2_pos (R : Regime N k a) : 0 < G2 k (N / 2) := by
  have NR : (0 : ℝ) < N := by exact_mod_cast R.N0
  exact mul_pos (inv_pos.2 (det_Tm2_pos R.k3)) (pow_pos (Real.sqrt_pos.2 (div_pos Real.pi_pos (by positivity))) _)

/-- The relative error of the lower bound inside a good ball. -/
lemma core_ge (R : Regime N k a) : Real.exp (-(20480 / a)) * (1 - Real.exp (-a)) ≤
    Real.exp (-eta2 N k (rho a)) * (1 - tail2 N k (rho a)) := by
  have t1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [R.a0])
  exact mul_le_mul (Real.exp_le_exp.2 (neg_le_neg (eta2_le R))) (by linarith [tail2_le R]) (by linarith)
    (Real.exp_nonneg _)

lemma ratio_bounds2 (R : Regime N (m + 1) a) :
    Real.exp (-(20480 / a)) * (1 - Real.exp (-a)) - Real.exp (-(2 * a ^ 20)) ≤ Ik N (m + 1) / target2 N (m + 1) ∧
      Ik N (m + 1) / target2 N (m + 1) ≤ Real.exp (20480 / a) + Real.exp (-(2 * a ^ 20)) := by
  have hm : 2 ≤ m := by have := R.k3; omega
  have G0 := G2_pos R
  have P : (0 : ℝ) < 2 ^ (2 * m + 1) := by positivity
  rw [ratio_eq2 hm R.N0]
  obtain ⟨lo, hi⟩ := J_bounds2 hm R.N0 R.rho0 (small2 R)
  have r := restE_le R
  have h2 : Real.exp (-(2 * a ^ 20)) * G2 (m + 1) (N / 2) ≤
      Real.exp (-(2 * a ^ 20)) * (2 ^ (2 * m + 1) * G2 (m + 1) (N / 2)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left G0.le (one_le_pow₀ one_le_two)) (Real.exp_nonneg _)
  constructor
  · rw [le_div_iff₀ (mul_pos P G0)]
    have h1 := mul_le_mul_of_nonneg_right (core_ge R) (mul_pos P G0).le
    refine le_trans ?_ lo
    have e : (2 : ℝ) ^ (2 * m + 1) * (Real.exp (-eta2 N (m + 1) (rho a)) *
        ((1 - tail2 N (m + 1) (rho a)) * G2 (m + 1) (N / 2))) =
        Real.exp (-eta2 N (m + 1) (rho a)) * (1 - tail2 N (m + 1) (rho a)) *
          (2 ^ (2 * m + 1) * G2 (m + 1) (N / 2)) := by ring
    rw [e, sub_mul]
    linarith
  · rw [div_le_iff₀ (mul_pos P G0)]
    have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (eta2_le R)) (mul_pos P G0).le
    refine hi.trans ?_
    rw [add_mul]
    refine add_le_add (le_trans (le_of_eq (by ring)) h1) (r.trans h2)

/-- The integral is at least one Gaussian integral. -/
lemma J_ge (R : Regime N (m + 1) a) : G2 (m + 1) (N / 2) ≤ ∫ x : Mat (m + 1), w2 N x := by
  have hm : 2 ≤ m := by have := R.k3; omega
  have a0 := R.a0
  have G0 := G2_pos R
  obtain ⟨lo, -⟩ := J_bounds2 hm R.N0 R.rho0 (small2 R)
  have r := restE_le R
  have e1 : eta2 N (m + 1) (rho a) ≤ 1 / 4 := by
    refine (eta2_le R).trans ?_
    rw [div_le_iff₀ a0]; linarith [R.big]
  have e2 : tail2 N (m + 1) (rho a) ≤ 1 / 4 := by
    refine (tail2_le R).trans ?_
    have h1 : 4 ≤ Real.exp a := by linarith [Real.add_one_le_exp a, R.big]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1
  have half : 1 / 2 ≤ Real.exp (-eta2 N (m + 1) (rho a)) * (1 - tail2 N (m + 1) (rho a)) := by
    have e3 : 3 / 4 ≤ Real.exp (-eta2 N (m + 1) (rho a)) := by
      linarith [Real.add_one_le_exp (-eta2 N (m + 1) (rho a))]
    have := mul_le_mul e3 (show 3 / 4 ≤ 1 - tail2 N (m + 1) (rho a) by linarith) (by norm_num)
      (Real.exp_nonneg _)
    linarith
  have four : (4 : ℝ) ≤ 2 ^ (2 * m + 1) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := pow_le_pow_right₀ one_le_two (by omega)
  have small : Real.exp (-(2 * a ^ 20)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := pow_pos a0 20
    linarith)
  have h1 := mul_le_mul four (mul_le_mul_of_nonneg_right half G0.le) (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right small G0.le
  have e : (2 : ℝ) ^ (2 * m + 1) * (Real.exp (-eta2 N (m + 1) (rho a)) *
      ((1 - tail2 N (m + 1) (rho a)) * G2 (m + 1) (N / 2))) =
      2 ^ (2 * m + 1) * (Real.exp (-eta2 N (m + 1) (rho a)) * (1 - tail2 N (m + 1) (rho a)) *
        G2 (m + 1) (N / 2)) := by ring
  rw [e] at lo
  linarith

lemma exceptional2 (R : Regime N k a) (hC : (N : ℝ) ^ (-(1 / 10 : ℝ)) = (a ^ 20)⁻¹) :
    ∑ A ∈ (profiles N k).filter (Atypical 1), gaussW A ≤ Real.exp (-(a ^ 20)) * Ik N k := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have k3 := R.k3
  have K4 := K_le R
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have G0 := G2_pos R
  have JG := J_ge R
  have J0 := lt_of_lt_of_le G0 JG
  have num := integral_wA2_le R hC
  have bx := (box1_bounds2 (k := m + 1) k3 R.N0 R.rho0.le (small2 R)).2
  have rs := restE_le R
  have two : Real.exp (eta2 N (m + 1) (rho a)) ≤ 2 := by
    have e1 : eta2 N (m + 1) (rho a) ≤ 1 / 2 := by
      refine (eta2_le R).trans ?_
      rw [div_le_iff₀ a0]; linarith [R.big]
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    exact (Real.exp_le_exp.2 e1).trans (this.trans (by norm_num))
  have coef : 2 * (4 * (((m + 1) * 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * 2 ^ ((m + 1) * (m + 1))) ≤
      Real.exp (-(2 * a ^ 20)) := by
    have h1 : 2 * (4 * (((m + 1) * 2 : ℕ) : ℝ) ^ 4) ≤ Real.exp (5 * a) := by
      have h2 : (2048 : ℝ) ≤ a := le_trans (by norm_num) R.big
      have h3 : 2 * (4 * (((m + 1) * 2 : ℕ) : ℝ) ^ 4) ≤ a ^ 5 := by
        have h4 := pow_le_pow_left₀ (Nat.cast_nonneg ((m + 1) * 2)) K4 4
        have h5 := mul_le_mul_of_nonneg_right h2 (pow_nonneg a0.le 4)
        rw [← pow_succ'] at h5
        rw [mul_pow] at h4
        norm_num only at h4 h5
        linarith only [h4, h5]
      refine h3.trans ?_
      have : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      refine (pow_le_pow_left₀ a0.le this 5).trans_eq ?_
      rw [← Real.exp_nat_mul]; norm_num
    have h2 := R.two_pow (b := 2) zero_le_two le_rfl
    have e : 2 * (4 * (((m + 1) * 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * 2 ^ ((m + 1) * (m + 1))) =
        2 * (4 * (((m + 1) * 2 : ℕ) : ℝ) ^ 4) * Real.exp (-(a ^ 150)) * 2 ^ ((m + 1) * (m + 1)) := by ring
    rw [e]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) h2
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : a ≤ a ^ 20 := le_self_pow₀ a1 (by norm_num)
    have h5 : a ^ 2 ≤ a ^ 20 := pow_le_pow_right₀ a1 (by norm_num)
    have h6 : 11 * a ^ 20 ≤ a ^ 150 := by
      have h7 : (11 : ℝ) ≤ a ^ 130 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      have h8 := mul_le_mul_of_nonneg_right h7 (pow_nonneg a0.le 20)
      rwa [← pow_add] at h8
    linarith
  have ratio : (∫ x : Mat (m + 1), wA2 N x) / (∫ x : Mat (m + 1), w2 N x) ≤ Real.exp (-(a ^ 20)) := by
    rw [div_le_iff₀ J0]
    have c0 : 0 ≤ 4 * (((m + 1) * 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * 2 ^ ((m + 1) * (m + 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (bx.trans (mul_le_mul_of_nonneg_right two G0.le)) c0
    have h2 := mul_le_mul_of_nonneg_right coef G0.le
    have h3 : 2 * Real.exp (-(2 * a ^ 20)) ≤ Real.exp (-(a ^ 20)) := by
      have h4 : 2 ≤ Real.exp (a ^ 20) := by
        have : (1 : ℝ) ≤ a ^ 20 := one_le_pow₀ a1
        linarith [Real.add_one_le_exp (a ^ 20)]
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg (-(2 * a ^ 20)))
      rwa [← Real.exp_add, show a ^ 20 + -(2 * a ^ 20) = -(a ^ 20) by ring] at h5
    have h6 := mul_le_mul_of_nonneg_right h3 G0.le
    have h7 := mul_le_mul_of_nonneg_left JG (Real.exp_nonneg (-(a ^ 20)))
    linarith
  have I0 : 0 ≤ Ik N (m + 1) := sum_nonneg fun A _ => gaussW_nonneg A
  rw [mul_comm (Real.exp (-(a ^ 20)))]
  exact (sum_gaussW_le2 R.N0 (by omega) J0).trans (mul_le_mul_of_nonneg_left ratio I0)

end

end TwoFactorizations.Gauss

namespace TwoFactorizations

open Filter OneFactorizations.GaussEstimate Gauss
open scoped Topology

/-- The Gaussian estimate `GaussIntegral`. -/
theorem gaussIntegral : GaussIntegral := by
  set A : ℕ → ℝ := fun n => ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200) with hA
  have Atop : Tendsto A atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 200)).comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id))
  have pw : ∀ (n r : ℕ), A n ^ r = ((2 * n + 1 : ℕ) : ℝ) ^ ((r : ℝ) / 200) := by
    intro n r
    rw [hA]
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have regime : ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → Regime (2 * n + 1) k (A n) := by
    filter_upwards [Atop.eventually_ge_atTop 100000] with n hn k k3 kb
    refine ⟨hn, ?_, k3, ?_⟩
    · rw [pw]; norm_num
    · have h1 : (bsize n : ℝ) ≤ A n := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h2 : (k : ℝ) ≤ ((2 * bsize n : ℕ) : ℝ) := by exact_mod_cast kb
      push_cast at h2
      linarith
  have t0 : Tendsto (fun x : ℝ => Real.exp (-(2 * x ^ 20))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => 2 * x ^ 20) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).const_mul_atTop two_pos
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h3
  have h1 : Tendsto (fun x : ℝ => 20480 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  constructor
  · intro ε hε
    have t1 : Tendsto (fun x : ℝ => Real.exp (-(20480 / x)) * (1 - Real.exp (-x)) - Real.exp (-(2 * x ^ 20)))
        atTop (𝓝 1) := by
      have h2 := (Real.continuous_exp.tendsto _).comp h1.neg
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub (1:ℝ)
      simpa using (h2.mul h3).sub t0
    have t2 : Tendsto (fun x : ℝ => Real.exp (20480 / x) + Real.exp (-(2 * x ^ 20))) atTop (𝓝 1) := by
      have h2 := (Real.continuous_exp.tendsto _).comp h1
      simpa using h2.add t0
    filter_upwards [regime,
      (t1.comp Atop).eventually_const_le (show 1 - ε < 1 by linarith),
      (t2.comp Atop).eventually_le_const (show 1 < 1 + ε by linarith)] with n R lo hi k k3 kb
    have R' := R k k3 kb
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l, u⟩ := ratio_bounds2 R'
    simp only [Function.comp] at lo hi
    change |Ik (2 * n + 1) (m + 1) / target2 (2 * n + 1) (m + 1) - 1| ≤ ε
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨1, ?_⟩
    filter_upwards [regime] with n R k k3 kb
    have R' := R k k3 kb
    have h20 : A n ^ 20 = ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
      rw [pw]; norm_num
    have hC : ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) = (A n ^ 20)⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), h20]
    have := exceptional2 R' hC
    rw [h20] at this
    convert this

end TwoFactorizations
