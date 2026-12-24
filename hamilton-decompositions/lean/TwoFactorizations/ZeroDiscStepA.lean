module

public import TwoFactorizations.ZeroDiscIdentity

/-!
# The identity: `identityStep : IdentityStep`
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter Polynomial Matrix
open OneFactorizations (regs Ymat)
open OneFactorizations.ClusterExpansion (haf Qf sz ex fct ind E mom gs en beta Bd conv Adm2 haf_smul mom_en
  mom_gauss adm2_of_bound gs_bound en_bound bd_of_norm)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

lemma conv_dlt (f : ℕ → ℂ) : conv dlt f = f := by
  funext m
  unfold conv dlt
  rw [sum_eq_single (0, m)]
  · simp
  · intro q hq h
    have : q.1 ≠ 0 := by
      intro h0
      refine h (Prod.ext h0 ?_)
      have := HasAntidiagonal.mem_antidiagonal.1 hq
      rw [h0, zero_add] at this
      exact this
    rw [Pi.single_eq_of_ne this, zero_mul]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (zero_add m)) h

lemma en_gev : Gev 1 1 en := fun m => by
  rw [one_pow, mul_one]; exact en_bound m

lemma qc_eq_quad (x : ℂ) : qc x = quad ((x - 1) / (4 * x)) := rfl

/-- The tilt: `E_Ω` of the polynomial site functions is `D · E_Γ` of the two-field site functions. -/
lemma tilt (Ω Γ : Fin N → Fin N → ℂ) (x : ℂ) (hx : 5 ≤ ‖x‖) (hΩsym : ∀ a b, Ω a b = Ω b a)
    (hΩrow : ∀ d, ∑ c, Ω c d = 0) (hΓsym : ∀ a b, Γ a b = Γ b a)
    (hΩ : Bd Ω (1 / 4096)) (W : Fin N → Fin N → ℂ) (hW : W = fun a b => lam x * Ω a b)
    (hWbd : Bd W (1 / 4096))
    (hsolve : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, W c d * (v d - y d)) → ∀ c, y c = ∑ d, Γ c d * v d)
    (U : Finset (Fin N)) :
    E Ω (phiq x Uᶜ) = mom W gs 0 * E Γ (phi2 (uu x) (hh2 x) univ U) := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  have hxi : ‖x⁻¹‖ ≤ 1 / 5 := by
    rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) hx
  have hl1 : ‖lam x‖ ≤ 1 := by
    unfold lam
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    have := norm_add_le (1 : ℂ) x⁻¹
    rw [norm_one] at this
    linarith
  have hl4 : 1 / 4 ≤ ‖lam x‖ := by
    unfold lam
    rw [norm_div, Complex.norm_two, le_div_iff₀ two_pos]
    have := norm_sub_norm_le (1 : ℂ) (-x⁻¹)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  set r : ℂ := lam x ^ (1 / 2 : ℂ) with hr
  have hr2 : r ^ 2 = lam x := by
    rw [hr, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hr2
    rw [← hr2, norm_zero] at hl4
    norm_num at hl4
  have hrn : 1 / 2 ≤ ‖r‖ := by
    have h : ‖r‖ ^ 2 = ‖lam x‖ := by rw [← norm_pow, hr2]
    nlinarith [norm_nonneg r]
  have hc : ‖(x - 1) / (4 * x)‖ ≤ 1 := by
    have e : (x - 1) / (4 * x) = (1 - x⁻¹) / 4 := by field_simp
    rw [e, norm_div, RCLike.norm_ofNat, div_le_iff₀ (by norm_num)]
    have := norm_sub_le (1 : ℂ) x⁻¹
    rw [norm_one] at this
    linarith
  have hρ : Real.sqrt (Real.exp 1 * (1 / 4096)) ≤ 1 / 32 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.exp_one_lt_d9
    nlinarith
  have hδ : (0 : ℝ) < 1 / 4096 := by norm_num
  have hgs : Adm2 (1 / 32 : ℝ) gs := adm2_of_bound gs_bound (by norm_num) (by norm_num)
  have hgs' : Adm2 (2 * (1 / 32) : ℝ) gs := adm2_of_bound gs_bound (by norm_num) (by norm_num)
  have hen : Adm2 (1 / 32 : ℝ) en := adm2_of_bound en_bound (by norm_num) (by norm_num)
  have hadm : ∀ f : ℕ → ℂ, Gev 3 8 f → Adm2 (1 / 32 : ℝ) f := fun f h =>
    h.adm2 (by norm_num) (by norm_num) (by norm_num)
  have hWsym : ∀ a b, W a b = W b a := fun a b => by rw [hW]; dsimp only; rw [hΩsym]
  -- the site functions
  set f : Fin N → ℕ → ℂ := phiq x Uᶜ with hf
  set χ : Fin N → ℕ → ℂ := phi2 (uu x) (hh2 x) univ U with hχ
  have hfU : ∀ a ∈ U, f a = dlt := fun a ha => by
    rw [hf, phiq, if_neg (by simpa using ha)]
  have hfV : ∀ a ∉ U, f a = qc x := fun a ha => by
    rw [hf, phiq, if_pos (by simpa using ha)]
  have hfen : ∀ a, Gev 3 2 (conv (f a) en) := by
    intro a
    by_cases ha : a ∈ U
    · rw [hfU a ha, conv_dlt]
      exact en_gev.mono (by norm_num) (by norm_num) zero_le_one zero_le_one
    · rw [hfV a ha, qc_eq_quad]
      exact (en_gev.conv_quad le_rfl hc).mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfadm : ∀ a, Adm2 (1 / 32 : ℝ) (f a) := by
    intro a
    refine summable_of_ne_finset_zero (s := range 3) fun m hm => ?_
    rw [mem_range, not_lt] at hm
    have : f a m = 0 := by
      by_cases ha : a ∈ U
      · rw [hfU a ha, dlt, Pi.single_eq_of_ne (by omega)]
      · rw [hfV a ha, qc, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [this, norm_zero, zero_mul, zero_mul]
  have hψ : ∀ a, (fun m => conv (f a) en m / r ^ m) = conv (χ a) gs := by
    intro a
    by_cases ha : a ∈ U
    · have e : χ a = fun m => conv dlt (hseq (lam x)) m / r ^ m := by
        rw [conv_dlt, hχ, phi2, if_pos ha]
        rfl
      rw [e, conv_hseq_gs _ _ hr2 hr0, hfU a ha]
    · have e : χ a = fun m => conv (qc x) (hseq (lam x)) m / r ^ m := by
        have e1 : (x - 1) / (4 * x) = (1 - x⁻¹) / 4 := by field_simp
        rw [qc_eq_quad, e1, ← useq_eq, hχ, phi2, if_neg ha, if_pos (mem_univ a)]
        rfl
      rw [e, conv_hseq_gs _ _ hr2 hr0, hfV a ha]
  have hχadm : ∀ a, Adm2 (1 / 32 : ℝ) (χ a) := by
    intro a
    refine hadm _ fun m => ?_
    have key : ∀ g : ℕ → ℂ, Gev 3 4 g → ‖g m / r ^ m‖ ≤ 3 * 8 ^ m / Real.sqrt m.factorial := by
      intro g hg
      rw [norm_div, norm_pow]
      have h1 : (1 / 2 : ℝ) ^ m ≤ ‖r‖ ^ m := pow_le_pow_left₀ (by norm_num) hrn m
      refine (div_le_div₀ ((norm_nonneg _).trans (hg m)) (hg m) (by positivity) h1).trans_eq ?_
      have e : (8 : ℝ) ^ m = 4 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
      rw [e, div_pow, one_pow]
      field_simp
    by_cases ha : a ∈ U
    · have e : χ a m = hseq (lam x) m / r ^ m := by rw [hχ, phi2, if_pos ha]; rfl
      rw [e]
      exact key _ ((hseq_bound hl1).mono (by norm_num) (by norm_num) zero_le_one (by norm_num))
    · have e : χ a m = useq x m / r ^ m := by rw [hχ, phi2, if_neg ha, if_pos (mem_univ a)]; rfl
      rw [e]
      refine key _ ?_
      rw [useq_eq]
      have hc' : ‖(1 - x⁻¹) / 4‖ ≤ 1 := by
        have e1 : (x - 1) / (4 * x) = (1 - x⁻¹) / 4 := by field_simp
        rw [← e1]; exact hc
      have h := ((hseq_bound hl1).mono le_rfl (show (2 : ℝ) ≤ 2 from le_rfl) zero_le_one zero_le_two).conv_quad
        one_le_two hc'
      exact h.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- shift by the zero row sums
  have s1 : E Ω f = E Ω (fun a => conv (f a) en) := by
    rw [E_conv_sites hδ hΩ hρ f en hfadm hen]
    refine tsum_congr fun n => ?_
    rw [mom_en hΩsym hΩrow hδ hΩ hρ hen]
  -- rescaling
  have s2 : E Ω (fun a => conv (f a) en) = E W (fun a m => conv (f a) en m / r ^ m) := by
    refine tsum_congr fun n => ?_
    have h1 : haf W n = r ^ sz n * haf Ω n := by
      rw [hW, ← hr2, haf_smul]
      by_cases hpar : sz n % 2 = 0
      · rw [← pow_mul]; congr 2; omega
      · rw [haf_odd Ω hpar, mul_zero, mul_zero]
    have h2 : ∏ a, conv (f a) en (n a) / r ^ n a = (∏ a, conv (f a) en (n a)) / r ^ sz n := by
      rw [prod_div_distrib, prod_pow_eq_pow_sum]; rfl
    rw [h1, h2]
    field_simp
  -- the change of covariance
  have s3 : E W (fun a => conv (χ a) gs) = mom W gs 0 * E Γ χ := by
    rw [E_conv_sites hδ hWbd hρ χ gs hχadm hgs]
    unfold E
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mom_gauss hWsym hΓsym hδ hWbd hρ (by norm_num) hgs hgs' hsolve]
    ring
  rw [s1, s2, funext hψ, s3]

/-- Row sums of `Y`. -/
lemma Ymat_row_zero {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) {G : SimpleGraph (Fin (2 * n + 1))}
    (hG : G ∈ regs (2 * n + 1) (2 * j)) (u : Fin (2 * n + 1)) : ∑ v, Ymat G (pdens n j) u v = 0 := by
  have hdeg : (univ.filter (G.Adj u)).card = 2 * j := by
    have := (mem_regs.1 hG) u
    convert this
  have h1 : ∀ v, Ymat G (pdens n j) u v =
      (if G.Adj u v then (pdens n j)⁻¹ else 0) - 1 + (if v = u then 1 else 0) := by
    intro v
    unfold Ymat
    by_cases h : u = v
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
      split_ifs <;> ring
  rw [sum_congr rfl fun v _ => h1 v, sum_add_distrib, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ u),
    sum_ite, sum_const_zero, add_zero, sum_const, sum_const, hdeg, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold pdens
  push_cast
  field_simp
  ring

def Ym {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun u v => (Ymat G p u v : ℂ)

lemma norm_Ym {n j : ℕ} (G : SimpleGraph (Fin (2 * n + 1))) (h : NormBound 2 n j G) :
    ‖Ym G (pdens n j)‖ ≤ 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * n + 1 : ℕ) := by
  set c := 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) with hc
  have hc0 : 0 ≤ c := mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set M : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  have h' : ∀ x : Fin (2 * n + 1) → ℝ, ∑ u, (∑ v, Ymat G (pdens n j) u v * x v) ^ 2 ≤
      (c * M) ^ 2 * ∑ u, x u ^ 2 := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (h x) (sq_nonneg M)
    rw [mul_sum] at h1
    have e : ∀ u, M ^ 2 * (∑ v, Ymat G (pdens n j) u v / M * x v) ^ 2 =
        (∑ v, Ymat G (pdens n j) u v * x v) ^ 2 := by
      intro u
      rw [← mul_pow, mul_sum]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      field_simp
    rw [sum_congr rfl fun u _ => e u] at h1
    refine h1.trans_eq ?_
    rw [hc]; ring
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc0 hM0.le) fun x => ?_
  have key : ∑ u, ‖(Ym G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 ≤ (c * M) ^ 2 * ∑ u, ‖x.ofLp u‖ ^ 2 := by
    have h1 : ∀ u, ‖(Ym G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 =
        (∑ v, Ymat G (pdens n j) u v * (x.ofLp v).re) ^ 2 +
        (∑ v, Ymat G (pdens n j) u v * (x.ofLp v).im) ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
      simp only [mulVec, dotProduct, Ym, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : ∀ u, ‖x.ofLp u‖ ^ 2 = (x.ofLp u).re ^ 2 + (x.ofLp u).im ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
    simp only [h1, h2, sum_add_distrib, mul_add]
    exact add_le_add (h' fun v => (x.ofLp v).re) (h' fun v => (x.ofLp v).im)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) key)).trans_eq ?_
  · exact sum_congr rfl fun u _ => by rw [ofLp_toEuclideanCLM]
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc0 hM0.le)]

lemma gaussMoment_C_mul (c : ℂ) (p : ℂ[X]) : gaussMoment (Polynomial.C c * p) = c * gaussMoment p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, gaussMoment_add, gaussMoment_add, hp, hq, mul_add]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, gaussMoment_C_mul_X_pow,
      gaussMoment_C_mul_X_pow, mul_assoc]

theorem identityStep : IdentityStep := by
  have hlim : Tendsto (fun j : ℝ => j ^ (-(1 / 3 - etaZ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num [etaZ])
  have hb : Tendsto (fun n => (bsize n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_bsize
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlim.eventually_le_const (show (0 : ℝ) < 1 / 200000 by norm_num))
  filter_upwards [hb.eventually_ge_atTop (max J 1), eventually_ge_atTop 100] with n hbJ hn j hj hjn G hG
    hNB t ht
  have hjJ : max J 1 ≤ (j : ℝ) := hbJ.trans (by exact_mod_cast hj)
  have hj1 : (1 : ℝ) ≤ j := (le_max_right _ _).trans hjJ
  have hj0 : 0 < j := by exact_mod_cast (lt_of_lt_of_le one_pos hj1)
  have hsmall : (j : ℝ) ^ (-(1 / 3 - etaZ)) ≤ 1 / 200000 := hJ _ ((le_max_left _ _).trans hjJ)
  set p := pdens n j with hp
  set A0 : Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ := fun a b => t * (Ymat G p a b : ℂ) with hA0
  set w : Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ := fun a b => A0 a b + 1 with hw
  have hYsym : ∀ a b, Ymat G p a b = Ymat G p b a := fun a b =>
    OneFactorizations.ClusterExpansion.Ymat_symm G p a b
  have hwsym : ∀ a b, w a b = w b a := fun a b => by simp only [hw, hA0, hYsym a b]
  have hwd : ∀ a, w a a = 1 := fun a => by simp [hw, hA0, Ymat]
  set Q : ℂ[X] := ∑ U ∈ (univ : Finset (Fin (2 * n + 1))).powerset,
    Polynomial.C (haf (C1 w) (ind U)) * Qv A0 Uᶜ with hQ
  refine ⟨Q, ?_, fun x hx => ?_⟩
  · have h1 : aeval t (Wpoly G p) = ((regs (2 * n + 1) 2).card : ℂ)⁻¹ * ∑ F ∈ regs (2 * n + 1) 2, ∏ q ∈ edgePairs F, w q.1 q.2 := by
      unfold Wpoly
      rw [map_mul, aeval_C, map_sum]
      congr 1
      · rw [map_inv₀, map_natCast]
      refine sum_congr rfl fun F _ => ?_
      rw [map_prod]
      refine prod_congr rfl fun q _ => ?_
      rw [map_add, map_one, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, hw, hA0]
      ring
    rw [h1, sum_twoFactors w hwsym hwd, hQ, gaussMoment_sum]
    congr 1
    refine sum_congr rfl fun U _ => ?_
    rw [gaussMoment_C_mul, ← sum_half_eq_gaussMoment]
  · -- the value of `Q`
    have hM0 : (0 : ℝ) < (2 * n + 1) := by positivity
    have hx5 : 5 ≤ ‖x‖ := by
      refine le_trans ?_ hx
      have : (200 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 200 ≤ (2 * n + 1))
      linarith
    have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hx5; linarith
    have hx1n : 4 / 5 * ‖x‖ ≤ ‖x - 1‖ := by
      have := norm_sub_norm_le x 1
      rw [norm_one] at this
      linarith
    have hx1 : x - 1 ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1n; linarith
    set κ : ℂ := 4 * x / (x - 1) ^ 2 with hκ
    set Ω : Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ := fun a b => κ * A0 a b with hΩ
    have hΩm : Matrix.of Ω = (κ * t) • Ym G p := by
      ext a b
      simp [hΩ, hA0, Ym, mul_assoc]
    have hκn : ‖κ‖ ≤ 25 / (2 * (2 * n + 1)) := by
      rw [hκ, norm_div, norm_mul, norm_pow, RCLike.norm_ofNat]
      have h1 : 0 < ‖x‖ := by linarith
      have h2 : (4 / 5 * ‖x‖) ^ 2 ≤ ‖x - 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx1n 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 25 by norm_num)
      have h4 : ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * ‖x‖ := by linarith
      push_cast at h4 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h4 h1.le]
    have hYn := norm_Ym G hNB
    rw [← hp] at hYn
    have htj : ‖t‖ * (j : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 200000 := by
      refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
      rw [← Real.rpow_add (lt_of_lt_of_le one_pos hj1)]
      have : etaZ + -(1 / 3) = -(1 / 3 - etaZ) := by ring
      rw [this]; exact hsmall
    have hΩn : ‖Matrix.of Ω‖ ≤ 1 / 4096 := by
      rw [hΩm, norm_smul, norm_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hκn (norm_nonneg t)) hYn (norm_nonneg _)
        (by positivity)).trans ?_
      push_cast
      have e : 25 / (2 * (2 * (n : ℝ) + 1)) * ‖t‖ * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * n + 1)) =
          25 * (‖t‖ * (j : ℝ) ^ (-(1 / 3 : ℝ))) := by field_simp
      rw [e]
      linarith
    have hΩsym : ∀ a b, Ω a b = Ω b a := fun a b => by simp only [hΩ, hA0, hYsym a b]
    have hΩrow : ∀ d, ∑ c, Ω c d = 0 := by
      intro d
      have h := Ymat_row_zero hj0 hjn hG d
      rw [← hp] at h
      have h' : ∑ c, (Ymat G p c d : ℂ) = 0 := by
        rw [sum_congr rfl fun c _ => by rw [hYsym c d]]
        exact_mod_cast h
      simp only [hΩ, hA0, ← mul_sum, h', mul_zero]
    set Wf : Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ := fun a b => Wmat G p t x a b with hWf
    have hWΩ : Wf = fun a b => lam x * Ω a b := by
      funext a b
      simp only [hWf, Wmat, of_apply, hΩ, hA0, hκ, lam]
      field_simp
      ring
    have hWm : Wmat G p t x = lam x • Matrix.of Ω := by
      ext a b
      have := congrFun (congrFun hWΩ a) b
      simpa [hWf] using this
    have hl1 : ‖lam x‖ ≤ 1 := by
      unfold lam
      rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
      have h1 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
      have := norm_add_le (1 : ℂ) x⁻¹
      rw [norm_one] at this
      linarith
    have hWn : ‖Wmat G p t x‖ ≤ 1 / 4096 := by
      rw [hWm, norm_smul]
      exact (mul_le_mul hl1 hΩn (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    set Wm := Wmat G p t x with hWmd
    have hunit : IsUnit (1 + Wm) := by
      have h : ‖-Wm‖ < 1 := by rw [norm_neg]; linarith
      have := isUnit_one_sub_of_norm_lt_one h
      rwa [sub_neg_eq_add] at this
    set T := Ring.inverse (1 + Wm) * Wm with hT
    have hTeq : (1 + Wm) * T = Wm := Ring.mul_inverse_cancel_left _ _ hunit
    have hWt : Wmᵀ = Wm := by
      ext a b
      simp only [Matrix.transpose_apply, hWmd, Wmat, of_apply, hYsym a b]
    have hTsym : Tᵀ = T := by
      have h2 : Tᵀ * (1 + Wm) = Wm := by
        have hs1 : (1 + Wm)ᵀ = 1 + Wm := by rw [Matrix.transpose_add, Matrix.transpose_one, hWt]
        calc Tᵀ * (1 + Wm) = Tᵀ * (1 + Wm)ᵀ := by rw [hs1]
          _ = ((1 + Wm) * T)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = Wm := by rw [hTeq, hWt]
      have h3 : (1 + Wm) * Wm = Wm * (1 + Wm) := by
        rw [add_mul, mul_add, one_mul, mul_one]
      have h4 : T * (1 + Wm) = Wm := by
        apply hunit.mul_left_cancel
        rw [← mul_assoc, hTeq, h3]
      exact hunit.mul_right_cancel (h2.trans h4.symm)
    have hGam : ∀ a b, Gam G p t x a b = T a b := by
      intro a b
      have : T b a = T a b := congrFun (congrFun hTsym a) b
      unfold Gam
      rw [← hWmd, ← hT, this, add_self_div_two]
    have hΓsym : ∀ a b, Gam G p t x a b = Gam G p t x b a := fun a b => by
      unfold Gam; rw [add_comm]
    have hsolve : ∀ y v : Fin (2 * n + 1) → ℂ, (∀ c, y c = ∑ d, Wf c d * (v d - y d)) →
        ∀ c, y c = ∑ d, Gam G p t x c d * v d := by
      intro y v h c
      have h4 : (1 + Wm) *ᵥ y = Wm *ᵥ v := by
        funext a
        rw [add_mulVec, one_mulVec, Pi.add_apply]
        have h5 : (Wm *ᵥ v) a - (Wm *ᵥ y) a = y a := by
          conv_rhs => rw [h a]
          simp only [mulVec, dotProduct, hWf, ← sum_sub_distrib, ← hWmd]
          exact sum_congr rfl fun d _ => by ring
        linear_combination -h5
      have h6 : y = T *ᵥ v := by
        have h7 : (1 + Wm) *ᵥ y = (1 + Wm) *ᵥ (T *ᵥ v) := by rw [h4, mulVec_mulVec, hTeq]
        obtain ⟨q, hq⟩ := hunit
        have h8 := congrArg (fun t => (↑q⁻¹ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) *ᵥ t) h7
        simp only [mulVec_mulVec, ← mul_assoc] at h8 ⊢
        rw [← hq] at h8
        simpa only [Units.inv_mul, one_mul, one_mulVec] using h8
      rw [sum_congr rfl fun d _ => by rw [hGam c d]]
      exact congrFun h6 c
    have htilt : ∀ U : Finset (Fin (2 * n + 1)), E Ω (phiq x Uᶜ) =
        mom Wf gs 0 * E (Gam G p t x) (phi2 (uu x) (hh2 x) univ U) :=
      tilt Ω (Gam G p t x) x hx5 hΩsym hΩrow hΓsym (bd_of_norm (Matrix.of Ω) hΩn) Wf hWΩ
        (bd_of_norm Wm hWn) hsolve
    have hC : Cmat G p t x = fun a b => 4 / (x - 1) ^ 2 * C1 w a b := by
      funext a b
      unfold Cmat C1
      split_ifs
      · rw [mul_zero]
      · simp only [hw, hA0]
        ring
    unfold Rfun Xi2
    rw [hQ, eval_finsetSum, ← hWf, mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    have hev := eval_Qv A0 x hx0 hx1 Uᶜ
    rw [← hκ, ← hΩ] at hev
    rw [eval_mul, Polynomial.eval_C, hev, htilt U, hC, haf_smul]
    by_cases hpar : U.card % 2 = 0
    swap
    · rw [haf_odd (C1 w) (by rw [sz_ind]; exact hpar)]; ring
    obtain ⟨m, hm⟩ : ∃ m, U.card = 2 * m := ⟨U.card / 2, by omega⟩
    have h1 : sz (ind U) / 2 = m := by rw [sz_ind]; omega
    have h2 : (2 * n + 1) = Uᶜ.card + 2 * m := by
      rw [← hm, card_compl, Fintype.card_fin]
      have := card_le_univ U
      rw [Fintype.card_fin] at this
      omega
    have h3 : ((x - 1) / 2) ^ (2 * m) * (4 / (x - 1) ^ 2) ^ m = 1 := by
      rw [pow_mul, ← mul_pow]
      have : ((x - 1) / 2) ^ 2 * (4 / (x - 1) ^ 2) = 1 := by field_simp; ring
      rw [this, one_pow]
    have h4 : ((x - 1) / 2) ^ (2 * n + 1) = ((x - 1) / 2) ^ Uᶜ.card * ((x - 1) / 2) ^ (2 * m) := by
      rw [← pow_add, ← h2]
    rw [h1, h4]
    linear_combination (-(haf (C1 w) (ind U) * ((x - 1) / 2) ^ Uᶜ.card *
      (mom Wf gs 0 * E (Gam G p t x) (phi2 (uu x) (hh2 x) univ U)))) * h3

end

end TwoFactorizations
