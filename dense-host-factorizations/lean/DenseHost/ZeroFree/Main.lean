module

public import DenseHost.Steps
public import DenseHost.Hosts
public import OneFactorizations.MeanBound.ZeroFree

@[expose] public section

/-!
# Lemma 4.1 (zero-free disc and truncated logarithm) for every norm exponent

Adaptation of `OneFactorizations/MeanBound/ZeroFree.lean` of the library with `1/3` replaced by `ρ` and `N^(1/200)` by `N^κ/2`.
-/

namespace DenseHost

open Finset Filter Polynomial Matrix Equiv MeasureTheory Set Metric OneFactorizations OneFactorizations.Common
open OneFactorizations.ClusterExpansion OneFactorizations.Cumulants OneFactorizations.Sequential
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

/-- `‖Y/N‖ ≤ 4 j^(-ρ)` from the norm bound of the centred adjacency matrix. -/
lemma norm_Bmat_of_centred {n j : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hn : 0 < n) (hj : 0 < j)
    (hjd : j ≤ dg n) (G : SimpleGraph (Fin (2 * n))) (h : opNorm (centred G j) ≤ 3 * (j : ℝ) ^ (-ρ)) :
    ‖Bmat G (pdens n j)‖ ≤ 4 * (j : ℝ) ^ (-ρ) := by
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have jN : (j : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast (show j ≤ 2 * n by unfold dg at hjd; omega)
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have dgR : ((dg n : ℕ) : ℝ) = N - 1 := by
    rw [hN]; unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
  set c := 4 * (j : ℝ) ^ (-ρ) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := of fun u v => Ymat G (pdens n j) u v / (2 * n : ℕ) with hM
  have eM : M = ((N - 1) / N) • centred G j + (N⁻¹ : ℝ) • DenseHost.proj (2 * n) := by
    ext u v
    have hN1 : N - 1 ≠ 0 := by
      have : (0 : ℝ) < ((dg n : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hj hjd)
      rw [dgR] at this; exact this.ne'
    have hpinv : (pdens n j)⁻¹ = (N - 1) / j := by rw [pdens, inv_div, dgR]
    simp only [hM, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, centred, adj, DenseHost.proj,
      smul_eq_mul, Ymat, ← hN, hpinv]
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.irrefl, if_true, if_false]
      field_simp
      ring
    · by_cases hA : G.Adj u v
      · simp only [if_neg huv, if_pos hA]
        field_simp
        ring
      · simp only [if_neg huv, if_neg hA]
        field_simp
        ring
  have nM : opNorm M ≤ c := by
    rw [eM]
    refine (opNorm_add_le _ _).trans ?_
    rw [opNorm_smul, opNorm_smul]
    have a1 : |(N - 1) / N| ≤ 1 := by
      have N1 : (1 : ℝ) ≤ N := le_trans j1 jN
      rw [abs_of_nonneg (div_nonneg (by linarith) N0.le), div_le_one N0]
      linarith
    have h1 := mul_le_mul a1 h (by unfold opNorm; positivity) zero_le_one
    have h2 := mul_le_mul_of_nonneg_left (opNorm_proj_le (N := 2 * n)) (show 0 ≤ |(N⁻¹ : ℝ)| from abs_nonneg _)
    have h3 : |(N⁻¹ : ℝ)| ≤ (j : ℝ) ^ (-ρ) := by
      rw [abs_of_pos (inv_pos.2 N0)]
      refine (inv_anti₀ j0 jN).trans ?_
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le j1 (by linarith)
    rw [hc]
    linarith
  have key0 := (opNorm_le_iff M hc0).1 nM
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
  have key : ∑ u, ‖(Bmat G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 ≤ c ^ 2 * ∑ u, ‖x.ofLp u‖ ^ 2 := by
    have h1 : ∀ u, ‖(Bmat G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 =
        (∑ v, M u v * (x.ofLp v).re) ^ 2 + (∑ v, M u v * (x.ofLp v).im) ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      simp only [mulVec, dotProduct, Bmat, hM, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : ∀ u, ‖x.ofLp u‖ ^ 2 = (x.ofLp u).re ^ 2 + (x.ofLp u).im ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    simp only [h1, h2, sum_add_distrib, mul_add]
    exact add_le_add (key0 fun v => (x.ofLp v).re) (key0 fun v => (x.ofLp v).im)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) key)).trans_eq ?_
  · exact sum_congr rfl fun u _ => by rw [ofLp_toEuclideanCLM]
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]

/-- Uniformly in the degrees `j ≥ N^κ/2`, `j` is large. -/
lemma eventually_deg {κ : ℝ} (hκ : 0 < κ) (x0 : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ((2 * n : ℕ) : ℝ) ^ κ / 2 ≤ j → x0 ≤ j := by
  have h : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ κ / 2) atTop atTop := by
    refine Tendsto.atTop_div_const two_pos ((tendsto_rpow_atTop hκ).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => ?_) tendsto_id)))
    simp only [id]; omega
  filter_upwards [h.eventually_ge_atTop x0] with n hn j hj
  exact hn.trans hj

lemma N_le_of_deg {κ x : ℝ} {n : ℕ} (hκ : 0 < κ) (h : ((2 * n : ℕ) : ℝ) ^ κ / 2 ≤ x) :
    ((2 * n : ℕ) : ℝ) ≤ (2 * x) ^ (1 / κ) := by
  have h1 : ((2 * n : ℕ) : ℝ) ^ κ ≤ 2 * x := by linarith
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
    (show 0 ≤ 1 / κ by positivity)
  rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hκ.ne', Real.rpow_one] at h2

/-- The polynomial of all matchings has a small holomorphic logarithm on a large disc. -/
theorem rookDisc_gen (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hρ13 : ρ ≤ 1 / 3) :
    ∃ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, ((2 * n : ℕ) : ℝ) ^ κ / 2 ≤ j → j ≤ dg n →
      ∀ G ∈ regs (2 * n) j, opNorm (centred G j) ≤ 3 * (j : ℝ) ^ (-ρ) →
        ∃ f : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ η → DifferentiableAt ℂ f z) ∧
          ∀ z : ℂ, ‖z‖ ≤ (j : ℝ) ^ η →
            aeval z (rookPoly G (pdens n j)) = Complex.exp (f z) ∧ ‖f z‖ ≤ ε * ((2 * n : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 / (κ * ρ)⌉₊ + 2 := ⟨_, rfl⟩
  have hKR : 2 / (κ * ρ) + 2 ≤ (K : ℝ) := by
    rw [hK]; push_cast; linarith [Nat.le_ceil (2 / (κ * ρ))]
  have K0 : (0 : ℝ) < K := by
    have : 0 ≤ 2 / (κ * ρ) := by positivity
    linarith
  set η : ℝ := ρ / (8 * (K + 1)) with hη
  have η0 : 0 < η := by positivity
  have ηK : η * (K + 1) = ρ / 8 := by
    rw [hη]; field_simp
  have ηρ : η ≤ ρ / 8 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K + 1 by linarith) η0.le
    linarith
  have hKρ : 1 / κ ≤ (K : ℝ) * (ρ - η) / 2 * (8 / 7) := by
    have h1 : 2 / κ ≤ (K : ℝ) * ρ := by
      have := mul_le_mul_of_nonneg_right (show 2 / (κ * ρ) ≤ (K : ℝ) by linarith) hρ.le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h2 : (K : ℝ) * (ρ * (7 / 8)) ≤ K * (ρ - η) := mul_le_mul_of_nonneg_left (by linarith) K0.le
    have h3 : 2 / κ = 2 * (1 / κ) := by ring
    linarith
  set a : ℝ := 1 / (2 * κ) + ((K : ℝ) + 1) * (η - ρ) with ha
  have a0 : a < 0 := by
    have h1 : ((K : ℝ) + 1) * (η - ρ) ≤ K * (η - ρ) := by
      have : η - ρ ≤ 0 := by linarith
      nlinarith
    have h2 : 0 < (1 : ℝ) / κ := by positivity
    have h3 : (1 : ℝ) / (2 * κ) = 1 / κ / 2 := by ring
    rw [ha, h3]
    linarith
  refine ⟨η, η0, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = K * 4 ^ K := ⟨_, rfl⟩
  have hpow : ∀ a : ℝ, a < 0 → ∀ c : ℝ, ∀ t > (0 : ℝ), ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ t := by
    intro a ha c t ht
    have h := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).const_mul c
    rw [neg_neg, mul_zero] at h
    exact h.eventually_le_const ht
  set s48 : ℝ := Real.sqrt 48 with hs48
  set A : ℝ := (2 : ℝ) ^ (1 / (2 * κ)) * (2 * 8 ^ (K + 1)) with hA
  have hbig : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      8 * x ^ (η - ρ) ≤ 1 / 2 ∧
      s48 * x ^ ((η - ρ) / 2) ≤ 1 / 16 ∧
      256 * s48 * x ^ (ρ / 4 + (η - ρ) / 2) ≤ 1 ∧
      C + 1 ≤ x ^ (ρ / 8) ∧
      A * x ^ a ≤ 1 ∧
      8 * x ^ (η - ρ) + 384 * s48 ^ 3 * x ^ ((η - ρ) / 2 * 3) ≤ ε := by
    have hε2 : 0 < ε / 2 := by positivity
    have e1 : η - ρ < 0 := by linarith
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hpow (η - ρ) e1 8 (1 / 2) (by norm_num),
      hpow ((η - ρ) / 2) (by linarith) s48 (1 / 16) (by norm_num),
      hpow (ρ / 4 + (η - ρ) / 2) (by linarith) (256 * s48) 1 one_pos,
      (tendsto_rpow_atTop (show (0 : ℝ) < ρ / 8 by positivity)).eventually_ge_atTop (C + 1),
      hpow a a0 A 1 one_pos,
      hpow (η - ρ) e1 8 (ε / 2) hε2,
      hpow ((η - ρ) / 2 * 3) (by linarith) (384 * s48 ^ 3) (ε / 2) hε2]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, by linarith⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hbig
  filter_upwards [eventually_deg hκ x0, eventually_gt_atTop 0] with n hn hn0 j hj hjd G hG hNB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx0 (j : ℝ) (hn j hj)
  set x : ℝ := (j : ℝ) with hx
  have hx0' : 0 < x := lt_of_lt_of_le one_pos h1
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := hx0'
    exact_mod_cast this
  have hN0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hNx : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ 2 ^ (1 / (2 * κ)) * x ^ (1 / (2 * κ)) := by
    have h8 := Real.sqrt_le_sqrt (N_le_of_deg hκ hj)
    refine h8.trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hx0'.le]
    congr 2 <;> ring
  set R : ℝ := 2 * x ^ η with hR
  set β0 : ℝ := 4 * x ^ (-ρ) with hβ
  set w : ℝ := 8 * x ^ (η - ρ) with hw
  have hxη : 1 ≤ x ^ η := Real.one_le_rpow h1 η0.le
  have hwR : w = R * β0 := by
    rw [hw, hR, hβ, sub_eq_add_neg, Real.rpow_add hx0']; ring
  have hw0 : 0 < w := by rw [hw]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hx0' _)
  set ρc : ℝ := Real.sqrt (6 * w) with hρc
  have hρx : ρc = s48 * x ^ ((η - ρ) / 2) := by
    have e : 6 * w = 48 * x ^ (η - ρ) := by rw [hw]; ring
    rw [hρc, e, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ (η - ρ)), ← Real.rpow_mul hx0'.le,
      mul_one_div]
  set L : ℝ := x ^ (ρ / 4) with hL
  have hLρ : 256 * L * ρc ≤ 1 := by
    have e : 256 * L * ρc = 256 * s48 * x ^ (ρ / 4 + (η - ρ) / 2) := by
      rw [hL, hρx, Real.rpow_add hx0']; ring
    rw [e]; exact h4
  have hrowL : (∑ i ∈ range K, (2 * R) ^ (i + 1)) + Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ L := by
    have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
    have hs1 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ C * x ^ (ρ / 8) := by
      have h9 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ K * (2 * R) ^ K := by
        refine (sum_le_sum fun i hi => pow_le_pow_right₀ h2R (mem_range.1 hi)).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]
      have h10 : (x ^ η) ^ K ≤ x ^ (ρ / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0'.le]
        refine Real.rpow_le_rpow_of_exponent_le h1 ?_
        have := mul_le_mul_of_nonneg_left (show (K : ℝ) ≤ K + 1 by linarith) η0.le
        linarith
      have h11 : (2 * R) ^ K = 4 ^ K * (x ^ η) ^ K := by
        rw [hR, ← mul_assoc, mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
      refine h9.trans ?_
      rw [h11, hC, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10 (by positivity)) K0.le
    have hs2 : Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ 1 := by
      have e : w ^ K * (2 * w) = 2 * 8 ^ (K + 1) * x ^ (((K : ℝ) + 1) * (η - ρ)) := by
        have e1 : w ^ K * (2 * w) = 2 * w ^ (K + 1) := by rw [pow_succ]; ring
        rw [e1, hw, mul_pow, ← Real.rpow_natCast (x ^ (η - ρ)), ← Real.rpow_mul hx0'.le]
        push_cast
        rw [mul_comm (η - ρ)]; ring
      rw [mul_assoc, e]
      refine (mul_le_mul_of_nonneg_right hNx (by positivity)).trans (le_trans (le_of_eq ?_) h6)
      rw [hA, ha, Real.rpow_add hx0']; ring
    have h17 : C * x ^ (ρ / 8) + 1 ≤ L := by
      have h18 : 1 ≤ x ^ (ρ / 8) := Real.one_le_rpow h1 (by positivity)
      have h19 : L = x ^ (ρ / 8) * x ^ (ρ / 8) := by
        rw [hL, ← Real.rpow_add hx0']; congr 1; ring
      have h20 := mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h18)
      rw [h19]
      linarith
    linarith
  have hρ1 : ρc ≤ 1 / 16 := hρx ▸ h3
  set p := pdens n j with hp
  have hrows := Ymat_row hj0 hjd G hG
  have hBsym : (Bmat G p)ᵀ = Bmat G p := by
    ext a b
    simp only [transpose_apply, Bmat, of_apply, Ymat_symm G p a b]
  have hrow0 : ∀ d, ∑ c, Bmat G p c d = 0 := fun d => by
    simp only [Bmat, of_apply, Ymat_symm G p _ d]
    rw [← Complex.ofReal_sum, ← sum_div, (hrows d).1, zero_div, Complex.ofReal_zero]
  have hrow : ∀ a, ∑ b, ‖Bmat G p a b‖ ≤ 2 := fun a => by
    simp only [Bmat, of_apply, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast, ← sum_div]
    rw [div_le_iff₀ hN0]
    exact (hrows a).2
  have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
  have hB : ‖Bmat G p‖ ≤ β0 := norm_Bmat_of_centred hρ (by linarith) hn0 hj0 hjd G hNB
  obtain ⟨f, hf, hR'⟩ := core (Bmat G p) hBsym hrow0 hrow β0 hB R w ρc L K h2R hwR hw0 h2 hρc hρ1 hLρ hrowL
  have hin : ∀ z : ℂ, ‖z‖ ≤ x ^ η → z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff, hR]
    linarith
  refine ⟨f, fun z hz => hf z (hin z hz), fun z hz => ?_⟩
  obtain ⟨e, hb'⟩ := hR' z (hin z hz)
  refine ⟨(aeval_rookPoly G p z).trans e, hb'.trans ?_⟩
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h7) (Nat.cast_nonneg _)
  have e3 : ρc ^ 3 = s48 ^ 3 * x ^ ((η - ρ) / 2 * 3) := by
    rw [hρx, mul_pow, ← Real.rpow_natCast (x ^ ((η - ρ) / 2)) 3, ← Real.rpow_mul hx0'.le]
    norm_num only
  rw [e3, hw]
  ring

/-- No zero of `W` on a large disc. -/
theorem zeroFreeDisc_gen (κ ρ0 : ℝ) (hκ : 0 < κ) (hρ0 : 0 < ρ0) (hρ13 : ρ0 ≤ 1 / 3) :
    ∃ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, ((2 * n : ℕ) : ℝ) ^ κ / 2 ≤ j → j ≤ dg n →
      ∀ G ∈ regs (2 * n) j, opNorm (centred G j) ≤ 3 * (j : ℝ) ^ (-ρ0) →
        ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0 := by
  obtain ⟨η, hη, h⟩ := rookDisc_gen κ ρ0 hκ hρ0 hρ13
  have hη2 : 0 < η / 2 := by positivity
  refine ⟨η / 2, hη2, ?_⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hη2).eventually_ge_atTop (1000 : ℝ))
  filter_upwards [h (Saddle.δ / 2) (by rw [Saddle.δ]; norm_num), eventually_deg hκ x0,
    Saddle.integral_ne_zero, eventually_gt_atTop 0] with n hn hbig0 hsad hn0 j hj hjd G hG hNB t ht
  obtain ⟨f, hf, hR⟩ := hn j hj hjd G hG hNB
  have hbig : (1000 : ℝ) ≤ (j : ℝ) ^ (η / 2) := hx0 _ (hbig0 j hj)
  set ρ : ℝ := (j : ℝ) ^ (η / 2) with hρ
  have hρ1 : 1000 ≤ ρ := hbig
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

/-- Lemma 4.1 of the article, for every norm exponent `ρ` and all degrees `≥ N^κ/2`. -/
theorem section4a : Section4a := by
  intro κ ρ0 hκ _ hρ0 hρ13
  obtain ⟨η, hη, h⟩ := zeroFreeDisc_gen κ ρ0 hκ hρ0 hρ13
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈5 / κ⌉₊ := ⟨_, rfl⟩
  have hmR : 5 / κ ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil _
  refine ⟨⌈(m : ℝ) / η⌉₊, fun L hL => ⟨2 * 2 ^ m, ?_⟩⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hη).eventually_ge_atTop (2 : ℝ)).and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h, eventually_deg hκ x0, eventually_gt_atTop 0] with n hn hbig hn0 j hj hjd G hG hNB
  have hz := hn j hj hjd G hG hNB
  obtain ⟨h2, hj1⟩ := hx0 _ (hbig j hj)
  have h0 : (Wpoly G (pdens n j)).eval 0 = 1 := by
    refine eval_zero_Wpoly G _ fun h0 => hz 0 (by rw [norm_zero]; positivity) ?_
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, h0, map_zero]
  have happ := log_eval_one_approx _ h0 _ h2 hz L
  -- positivity of `W(1)`
  have W1 : 0 < (Wpoly G (pdens n j)).eval 1 := by
    by_contra hneg
    have hc : ContinuousOn (fun t : ℝ => (Wpoly G (pdens n j)).eval t) (Set.Icc 0 1) :=
      (Wpoly G (pdens n j)).continuous.continuousOn
    have : (0 : ℝ) ∈ Set.Icc ((Wpoly G (pdens n j)).eval 1) ((Wpoly G (pdens n j)).eval 0) :=
      ⟨not_lt.1 hneg, by rw [h0]; exact zero_le_one⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc this
    have hnorm : ‖(t : ℂ)‖ ≤ (j : ℝ) ^ η := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    apply hz (t : ℂ) hnorm
    have e : aeval (t : ℂ) (Wpoly G (pdens n j)) = (((Wpoly G (pdens n j)).eval t : ℝ) : ℂ) := by
      rw [aeval_def, ← eval_map]
      exact eval_map_apply (f := algebraMap ℝ ℂ) t
    rw [e]
    exact_mod_cast he
  have hp : 0 < pdens n j := by
    have j0 : 0 < j := by
      have : (0 : ℝ) < j := by linarith
      exact_mod_cast this
    unfold pdens
    exact div_pos (by exact_mod_cast j0) (by exact_mod_cast lt_of_lt_of_le j0 hjd)
  have Mc : 0 < (matchings (2 * n)).card := by
    have : (0 : ℝ) < ((matchings (2 * n)).card : ℝ) := by
      rw [show (matchings (2 * n)).card = (2 * n - 1).doubleFactorial by
        rw [← SmallBlocks.mOn_univ, Common.card_mOn, if_pos (by simp), card_univ, Fintype.card_fin]]
      exact_mod_cast Nat.doubleFactorial_pos _
    exact_mod_cast this
  have McR : (0 : ℝ) < ((matchings (2 * n)).card : ℝ) := by exact_mod_cast Mc
  have hZ := Wpoly_eval_one G hp.ne' Mc.ne'
  have pre : 0 < ((matchings (2 * n)).card : ℝ) * pdens n j ^ n := mul_pos McR (pow_pos hp n)
  have Zpos : 0 < Z G := by
    have : (0 : ℝ) < (Z G : ℝ) := by rw [hZ]; exact mul_pos pre W1
    exact_mod_cast this
  refine ⟨Zpos, ?_⟩
  have elog : Real.log (Z G) - (Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) + Ptaylor L n j G) =
      Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G := by
    rw [hZ, Real.log_mul pre.ne' W1.ne']; ring
  rw [elog]
  unfold Ptaylor
  refine happ.trans ?_
  have hN0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hdeg : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast natDegree_Wpoly_le G (pdens n j)
  have hj0 : (0 : ℝ) < j := by linarith
  have hN5 : ((2 * n : ℕ) : ℝ) ^ 5 ≤ 2 ^ m * (j : ℝ) ^ m := by
    have h1 := pow_le_pow_left₀ hN0.le (N_le_of_deg hκ hj) 5
    refine h1.trans ?_
    rw [← mul_pow, ← Real.rpow_natCast ((2 * (j : ℝ)) ^ (1 / κ)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (2 * (j : ℝ)) m]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    refine le_trans (le_of_eq ?_) hmR
    push_cast; ring
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : (m : ℝ) / η ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
    rw [div_le_iff₀ hη] at h1
    push_cast
    linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hN5' : ((2 * n : ℕ) : ℝ) ^ 5 ≤ 2 ^ m * ((j : ℝ) ^ η) ^ (L + 1) :=
    hN5.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5' hX ⊢
  generalize ((2 * n : ℕ) : ℝ) = M at hN5' hN0 hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hN0.le 4)
  rw [← pow_succ'] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans hN5') two_pos.le

end

end DenseHost
