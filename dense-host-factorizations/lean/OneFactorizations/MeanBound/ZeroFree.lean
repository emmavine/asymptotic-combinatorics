module

public import OneFactorizations.MeanBound.NormTail
public import OneFactorizations.ClusterExpansion.RookDisc
public import OneFactorizations.Cumulants.Dense

@[expose] public section

/-!
# The zero-free disc under the weaker norm bound `2 j^{-1/3}`

Variants of the zero-free statements with the constant in the norm bound doubled.
-/

namespace OneFactorizations.MeanBound

open Finset Filter Polynomial Matrix Equiv MeasureTheory Set Metric OneFactorizations.Common
open OneFactorizations.ClusterExpansion OneFactorizations.Cumulants
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ}

def RookDisc2 : Prop :=
  ∃ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ G ∈ regs (2 * n) j, NormBoundC 2 n j G →
      ∃ f : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ η → DifferentiableAt ℂ f z) ∧
        ∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ η →
          aeval z (rookPoly G (pdens n j)) = Complex.exp (f z) ∧
            ‖f z‖ ≤ ε * ((2 * n : ℕ) : ℝ)

def ZeroFreeDisc2 : Prop :=
  ∃ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ G ∈ regs (2 * n) j, NormBoundC 2 n j G →
      ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0

def ZeroFreeAt2 (η : ℝ) (L : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ G ∈ regs (2 * n) j, NormBoundC 2 n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) -
          ∑ i ∈ Icc 1 L, iteratedDeriv i
            (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤
        C * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹

lemma norm_Bmat2 {n j : ℕ} (G : SimpleGraph (Fin (2 * n))) (h : NormBoundC 2 n j G) :
    ‖Bmat G (pdens n j)‖ ≤ 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) := by
  set c := 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) with hc
  have hc0 : 0 ≤ c := mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
  have key : ∑ u, ‖(Bmat G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 ≤ c ^ 2 * ∑ u, ‖x.ofLp u‖ ^ 2 := by
    have h1 : ∀ u, ‖(Bmat G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 =
        (∑ v, Ymat G (pdens n j) u v / (2 * n : ℕ) * (x.ofLp v).re) ^ 2 +
        (∑ v, Ymat G (pdens n j) u v / (2 * n : ℕ) * (x.ofLp v).im) ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      simp only [mulVec, dotProduct, Bmat, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : ∀ u, ‖x.ofLp u‖ ^ 2 = (x.ofLp u).re ^ 2 + (x.ofLp u).im ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    simp only [h1, h2, sum_add_distrib, mul_add]
    exact add_le_add (h fun v => (x.ofLp v).re) (h fun v => (x.ofLp v).im)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) key)).trans_eq ?_
  · exact sum_congr rfl fun u _ => by rw [ofLp_toEuclideanCLM]
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]

set_option maxHeartbeats 2000000 in
theorem rookDisc2 : RookDisc2 := by
  set η : ℝ := 1 / 20000 with hη
  refine ⟨η, by norm_num [hη], fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 500 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = K * 4 ^ K := ⟨_, rfl⟩
  -- the conditions, for large `x = j`
  have hpow : ∀ a : ℝ, a < 0 → ∀ c : ℝ, ∀ t > (0 : ℝ),
      ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ t := by
    intro a ha c t ht
    have h := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).const_mul c
    rw [neg_neg, mul_zero] at h
    exact h.eventually_le_const ht
  have hbig : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      4 * x ^ (η - 1 / 3) ≤ 1 / 2 ∧
      Real.sqrt 24 * x ^ ((η - 1 / 3) / 2) ≤ 1 / 16 ∧
      256 * Real.sqrt 24 * x ^ (1 / 20 + (η - 1 / 3) / 2) ≤ 1 ∧
      C + 1 ≤ x ^ (1 / 40 : ℝ) ∧
      2 ^ 1103 * x ^ (100 + (η - 1 / 3) * 501) ≤ 1 ∧
      4 * x ^ (η - 1 / 3) + 384 * Real.sqrt 24 ^ 3 * x ^ ((η - 1 / 3) / 2 * 3) ≤ ε := by
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hpow (η - 1 / 3) (by norm_num [hη]) 4 (1 / 2) (by norm_num),
      hpow ((η - 1 / 3) / 2) (by norm_num [hη]) (Real.sqrt 24) (1 / 16) (by norm_num),
      hpow (1 / 20 + (η - 1 / 3) / 2) (by norm_num [hη]) (256 * Real.sqrt 24) 1 one_pos,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_ge_atTop (C + 1),
      hpow (100 + (η - 1 / 3) * 501) (by norm_num [hη]) (2 ^ 1103) 1 one_pos,
      hpow (η - 1 / 3) (by norm_num [hη]) 4 (ε / 2) hε2,
      hpow ((η - 1 / 3) / 2 * 3) (by norm_num [hη]) (384 * Real.sqrt 24 ^ 3) (ε / 2) hε2]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, by linarith⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hbig
  have hb : ∀ᶠ n in atTop, x0 ≤ (bsize n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_bsize).eventually_ge_atTop x0
  filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0 j hj hjd G hG hNB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx0 (j : ℝ) (hn.trans (by exact_mod_cast hj))
  set x : ℝ := (j : ℝ) with hx
  have hx0' : 0 < x := lt_of_lt_of_le one_pos h1
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := hx0'
    exact_mod_cast this
  have hN0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  -- the size of `N` in terms of `j`
  have hNx : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ 2 ^ 100 * x ^ (100 : ℕ) := by
    have h8 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * x := by
      have h9 := Nat.lt_floor_add_one (((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200))
      have h10 : (bsize n : ℝ) ≤ x := by rw [hx]; exact_mod_cast hj
      have h11 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := h9
      linarith
    have h12 := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) h8 200
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le] at h12
    norm_num only at h12
    rw [Real.rpow_one] at h12
    rw [Real.sqrt_le_left (by positivity)]
    refine h12.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  set R : ℝ := 2 * x ^ η with hR
  set β0 : ℝ := 2 * x ^ (-(1 / 3 : ℝ)) with hβ
  set w : ℝ := 4 * x ^ (η - 1 / 3) with hw
  have hxη : 1 ≤ x ^ η := Real.one_le_rpow h1 (by norm_num [hη])
  have hwR : w = R * β0 := by
    rw [hw, hR, hβ, sub_eq_add_neg, Real.rpow_add hx0']; ring
  have hw0 : 0 < w := by rw [hw]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hx0' _)
  set ρ : ℝ := Real.sqrt (6 * w) with hρ
  have hρx : ρ = Real.sqrt 24 * x ^ ((η - 1 / 3) / 2) := by
    have e : 6 * w = 24 * x ^ (η - 1 / 3) := by rw [hw]; ring
    rw [hρ, e, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ (η - 1 / 3)),
      ← Real.rpow_mul hx0'.le, mul_one_div]
  set L : ℝ := x ^ (1 / 20 : ℝ) with hL
  have hLρ : 256 * L * ρ ≤ 1 := by
    have e : 256 * L * ρ = 256 * Real.sqrt 24 * x ^ (1 / 20 + (η - 1 / 3) / 2) := by
      rw [hL, hρx, Real.rpow_add hx0']; ring
    rw [e]; exact h4
  have hrowL : (∑ i ∈ range K, (2 * R) ^ (i + 1)) + Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ L := by
    have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
    have hs1 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ C * x ^ (1 / 40 : ℝ) := by
      have h9 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ K * (2 * R) ^ K := by
        refine (sum_le_sum fun i hi => pow_le_pow_right₀ h2R (mem_range.1 hi)).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]
      have h10 : (x ^ η) ^ K = x ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0'.le]
        congr 1
        rw [hη, hK]; norm_num
      have h11 : (2 * R) ^ K = 4 ^ K * x ^ (1 / 40 : ℝ) := by
        rw [hR, ← mul_assoc, mul_pow, h10, show (2 : ℝ) * 2 = 4 by norm_num]
      refine h9.trans_eq ?_
      rw [h11, hC, mul_assoc]
    have hs2 : Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ 1 := by
      have h9 : Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ 2 ^ 100 * x ^ (100 : ℕ) * w ^ K * (2 * w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNx (pow_nonneg hw0.le _))
          (by positivity)
      have h10 : x ^ (100 : ℕ) * (x ^ (η - 1 / 3)) ^ 501 = x ^ (100 + (η - 1 / 3) * 501) := by
        rw [← Real.rpow_natCast x 100, ← Real.rpow_natCast (x ^ (η - 1 / 3)) 501,
          ← Real.rpow_mul hx0'.le, ← Real.rpow_add hx0']
        norm_num only
      have h11 : 2 ^ 100 * x ^ (100 : ℕ) * w ^ K * (2 * w) =
          2 ^ 100 * 2 * 4 ^ 501 * (x ^ (100 : ℕ) * (x ^ (η - 1 / 3)) ^ 501) := by
        have e : w ^ K * (2 * w) = 2 * w ^ 501 := by
          rw [show (501 : ℕ) = K + 1 by omega, pow_succ w K]; ring
        have e' : w ^ 501 = 4 ^ 501 * (x ^ (η - 1 / 3)) ^ 501 := by rw [hw, mul_pow]
        rw [mul_assoc (2 ^ 100 * x ^ (100 : ℕ)), e, e']
        ring
      have h12 : (2 : ℝ) ^ 100 * 2 * 4 ^ 501 = 2 ^ 1103 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show (1103 : ℕ) = 100 + 1 + 2 * 501 from rfl,
          pow_add 2 (100 + 1), pow_add 2 100 1, pow_one]
      refine h9.trans ?_
      rw [h11, h10, h12]
      exact h6
    have h17 : C * x ^ (1 / 40 : ℝ) + 1 ≤ L := by
      have h18 : 1 ≤ x ^ (1 / 40 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      have h19 : L = x ^ (1 / 40 : ℝ) * x ^ (1 / 40 : ℝ) := by
        rw [hL, ← Real.rpow_add hx0']; norm_num
      have h20 := mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h18)
      rw [h19]
      linarith
    linarith
  have hρ1 : ρ ≤ 1 / 16 := hρx ▸ h3
  -- the matrix
  set p := pdens n j with hp
  have hrows := Ymat_row hj0 hjd G hG
  have hBsym : (Bmat G p)ᵀ = Bmat G p := by
    ext a b
    simp only [transpose_apply, Bmat, of_apply, Ymat_symm G p a b]
  have hrow0 : ∀ d, ∑ c, Bmat G p c d = 0 := fun d => by
    simp only [Bmat, of_apply, Ymat_symm G p _ d]
    rw [← Complex.ofReal_sum, ← sum_div, (hrows d).1, zero_div, Complex.ofReal_zero]
  have hrow : ∀ a, ∑ b, ‖Bmat G p a b‖ ≤ 2 := fun a => by
    simp only [Bmat, of_apply, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      ← sum_div]
    rw [div_le_iff₀ hN0]
    exact (hrows a).2
  have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
  obtain ⟨f, hf, hR'⟩ := core (Bmat G p) hBsym hrow0 hrow β0 (norm_Bmat2 G hNB) R w ρ L K h2R hwR
    hw0 h2 hρ hρ1 hLρ hrowL
  have hin : ∀ z : ℂ, ‖z‖ ≤ x ^ η → z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff, hR]
    linarith
  refine ⟨f, fun z hz => hf z (hin z hz), fun z hz => ?_⟩
  obtain ⟨e, hb'⟩ := hR' z (hin z hz)
  refine ⟨(aeval_rookPoly G p z).trans e, hb'.trans ?_⟩
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h7) (Nat.cast_nonneg _)
  have e3 : ρ ^ 3 = Real.sqrt 24 ^ 3 * x ^ ((η - 1 / 3) / 2 * 3) := by
    rw [hρx, mul_pow, ← Real.rpow_natCast (x ^ ((η - 1 / 3) / 2)) 3, ← Real.rpow_mul hx0'.le]
    norm_num only
  rw [e3, hw]
  ring

theorem zeroFreeDisc2_of_rook (h : RookDisc2) : ZeroFreeDisc2 := by
  obtain ⟨η, hη, h⟩ := h
  have hη2 : 0 < η / 2 := by positivity
  refine ⟨η / 2, hη2, ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη2).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  filter_upwards [h (Saddle.δ / 2) (by rw [Saddle.δ]; norm_num), hlim.eventually_ge_atTop 1000,
    Saddle.integral_ne_zero, eventually_gt_atTop 0] with n hn hbig hsad hn0 j hj hjd G hG hNB t ht
  obtain ⟨f, hf, hR⟩ := hn j hj hjd G hG hNB
  set ρ : ℝ := (j : ℝ) ^ (η / 2) with hρ
  have hρ1 : 1000 ≤ ρ :=
    hbig.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη2.le)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ1
  have hsq : (j : ℝ) ^ η = ρ * ρ := by
    rw [hρ, ← Real.rpow_add' (Nat.cast_nonneg _) (by linarith : η / 2 + η / 2 ≠ 0), add_halves]
  rw [hsq] at hf hR
  have hδn : Saddle.δ / 2 * ((2 * n : ℕ) : ℝ) = Saddle.δ * n := by push_cast; ring
  rw [hδn] at hR
  set R := rookPoly G (pdens n j) with hRdef
  set g : ℝ → ℂ := fun x => aeval (t / x) R with hg
  -- the points `t / z`, `z` near `1`, are in the disc
  have hin : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖t / z‖ ≤ ρ * ρ ∧ z ≠ 0 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at h1
    have h2 : 1 / 2 ≤ ‖z‖ := by linarith
    have hz0 : 0 < ‖z‖ := by linarith
    refine ⟨?_, norm_pos_iff.1 hz0⟩
    rw [norm_div, div_le_iff₀ hz0]
    have h3 := mul_le_mul_of_nonneg_right hρ1 hρ0.le
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ρ * ρ by positivity)
    linarith
  -- size of the coefficients
  set q : ℂ[X] := R.map (algebraMap ℝ ℂ) with hq
  have hqa : ∀ z : ℂ, q.eval z = aeval z R := fun z => by rw [hq, eval_map, aeval_def]
  have hco : ∀ k, ‖(R.coeff k : ℂ)‖ ≤ Real.exp (Saddle.δ * n) / (ρ * ρ) ^ k := by
    intro k
    have e : (R.coeff k : ℂ) = q.coeff k := by rw [hq, coeff_map]; rfl
    rw [e]
    refine norm_coeff_le q k _ _ (by positivity) fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨h1, h2⟩ := hR z hz.le
    rw [hqa, h1, Complex.norm_exp, Real.exp_le_exp]
    exact (Complex.re_le_norm _).trans h2
  have htail : ∀ x : ℝ, 0 < x →
      ‖g x‖ ≤ Real.exp (Saddle.δ * n) * (n + 1) * (1 + 1 / 1000 / x) ^ n := by
    intro x hx
    have hdR : R.natDegree < n + 1 := by
      have := natDegree_rookPoly_le G (pdens n j)
      rw [hRdef]; omega
    have hterm : ∀ k ∈ range (n + 1), ‖R.coeff k • (t / x) ^ k‖ ≤
        Real.exp (Saddle.δ * n) * (1 + 1 / 1000 / x) ^ n := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : ‖t / x‖ / (ρ * ρ) ≤ 1 / 1000 / x := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_right_comm]
        refine div_le_div_of_nonneg_right ?_ hx.le
        rw [div_le_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hρ1 hρ0.le
        linarith
      have h3 : (‖t / x‖ / (ρ * ρ)) ^ k ≤ (1 + 1 / 1000 / x) ^ n := by
        have h4 : (0 : ℝ) ≤ 1 / 1000 / x := by positivity
        refine (pow_le_pow_left₀ (by positivity) (h1.trans (le_add_of_nonneg_left zero_le_one)) k).trans ?_
        exact pow_le_pow_right₀ (le_add_of_nonneg_right h4) (Nat.le_of_lt_succ hk)
      rw [Complex.real_smul, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_right (hco k) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    simp only [hg]
    rw [aeval_eq_sum_range' hdR]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨hint, hid⟩ := gamma_identity hn0 G (pdens n j) t
  have hne := hsad g (fun z => f (t / z))
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hin z hz
      exact (hf _ h1).comp z ((differentiableAt_const t).div differentiableAt_id h2))
    (fun z hz => (hR _ (hin z hz).1).2)
    (fun x hx => by
      have hx' : (x : ℂ) ∈ closedBall (1 : ℂ) (1 / 2) := by
        rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1, hx.2]
      exact (hR _ (hin _ hx').1).1)
    htail hint
  intro h0
  apply hne
  exact hid.trans (by rw [h0, mul_zero])

theorem zeroFreeAt2_of_disc (h : ZeroFreeDisc2) :
    ∃ η > (0 : ℝ), ∃ L0 : ℕ, ∃ C : ℝ, ∀ L ≥ L0, ZeroFreeAt2 η L C := by
  obtain ⟨η, hη, h⟩ := h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n j : ℕ, 1 ≤ bsize n → bsize n ≤ j →
      ((2 * n : ℕ) : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m :=
    ⟨_, fun n j h hj => by rw [hm]; exact pow_le_of_bsize_le h hj 5⟩
  refine ⟨η, hη, ⌈1000 / η⌉₊, 2 * c, fun L hL => ?_⟩
  unfold ZeroFreeAt2
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  filter_upwards [h, hlim.eventually_ge_atTop 2, tendsto_bsize.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn h2 hb hn0 j hj hjd G hG hNB
  have hz := hn j hj hjd G hG hNB
  refine ⟨hz, ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.trans hj
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη.le)
  have h0 : (Wpoly G (pdens n j)).eval 0 = 1 := by
    refine eval_zero_Wpoly G _ fun h0 => hz 0 (by rw [norm_zero]; positivity) ?_
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, h0, map_zero]
  refine (log_eval_one_approx _ h0 _ hR hz L).trans ?_
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : 1000 / η ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
    rw [div_le_iff₀ hη] at h1
    have h2 : (m : ℝ) = 1000 := by rw [hm]; norm_num
    rw [h2]
    push_cast
    linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hN := hc n j hb hj
  have hN0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hdeg : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast natDegree_Wpoly_le G (pdens n j)
  have hc0 : 0 ≤ c := by
    have h1 := hc n j hb hj
    have h2 : (0 : ℝ) < (j : ℝ) ^ m := pow_pos (by linarith) _
    exact (pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos (by
      exact_mod_cast (by omega : 0 < 2 * n)) 5) h1) h2.le).le
  have hN5 : ((2 * n : ℕ) : ℝ) ^ 5 ≤ c * ((j : ℝ) ^ η) ^ (L + 1) :=
    hN.trans (mul_le_mul_of_nonneg_left hpow hc0)
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5 hX ⊢
  generalize ((2 * n : ℕ) : ℝ) = N at hN5 hN0 hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hN0.le 4)
  rw [← pow_succ'] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans hN5) two_pos.le

end

end OneFactorizations.MeanBound
