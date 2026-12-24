module

public import TwoFactorizations.ZeroDiscCluster
public import TwoFactorizations.ZeroDiscStepA

/-!
# `clusterStep : ClusterStep`

`det_log` is the determinant part of `OneFactorizations.ClusterExpansion.core`, stated alone.
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter Matrix Metric OneFactorizations.ClusterExpansion
open OneFactorizations (regs Ymat)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

lemma det_log (B : Matrix (Fin N) (Fin N) ℂ) (hsym : Bᵀ = B) (β0 : ℝ) (hB : ‖B‖ ≤ β0) (R w ρ : ℝ)
    (hR0 : 0 < R) (hw : w = R * β0) (hw0 : 0 < w) (hw1 : w ≤ 1 / 2)
    (hρ : ρ = Real.sqrt (6 * w)) (hρ1 : ρ ≤ 1 / 16) :
    ∃ k : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ k z) ∧
      ∀ z ∈ ball (0 : ℂ) R, mom (fun a b => z * B a b) gs 0 = Complex.exp (k z) ∧ ‖k z‖ ≤ N * w := by
  have hβ0 : 0 ≤ β0 := (norm_nonneg _).trans hB
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.2 (by linarith)
  set δ := 2 * w with hδd
  have hδ : 0 < δ := by positivity
  have hρδ : Real.sqrt (Real.exp 1 * δ) ≤ ρ := by
    rw [hρ]
    refine Real.sqrt_le_sqrt ?_
    have := Real.exp_one_lt_d9
    rw [hδd]
    nlinarith
  set U := ball (0 : ℂ) R with hU
  have hUo : IsOpen U := isOpen_ball
  set Ω : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => z • B with hΩ
  set T : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => Ring.inverse (1 + z • B) * B with hT
  set Γ : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => z • T z with hΓ
  have hΩn : ∀ z ∈ U, ‖Ω z‖ ≤ w := fun z hz => by
    rw [hΩ, hw, norm_smul]
    exact mul_le_mul (mem_ball_zero_iff.1 hz).le hB (norm_nonneg _) hR0.le
  have hunit : ∀ z ∈ U, IsUnit (1 + z • B) := fun z hz => by
    have h : ‖-(Ω z)‖ < 1 := by rw [norm_neg]; linarith [hΩn z hz]
    have := isUnit_one_sub_of_norm_lt_one h
    rwa [sub_neg_eq_add] at this
  have hTeq : ∀ z ∈ U, (1 + z • B) * T z = B := fun z hz => by
    rw [hT]; exact Ring.mul_inverse_cancel_left _ _ (hunit z hz)
  have hΓeq : ∀ z ∈ U, (1 + z • B) * Γ z = z • B := fun z hz => by
    rw [hΓ]
    simp only [Matrix.mul_smul]
    rw [hTeq z hz]
  have hTn : ∀ z ∈ U, ‖T z‖ ≤ 2 * β0 := fun z hz => by
    have h1 : T z = B - Ω z * T z := by
      have := hTeq z hz
      rw [add_mul, one_mul] at this
      exact eq_sub_of_add_eq this
    have h2 : ‖T z‖ ≤ β0 + w * ‖T z‖ := by
      conv_lhs => rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add hB
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hΩn z hz) (norm_nonneg _))))
    have h3 := mul_le_mul_of_nonneg_right hw1 (norm_nonneg (T z))
    linarith
  have hΓn : ∀ z ∈ U, ‖Γ z‖ ≤ δ := fun z hz => by
    rw [hΓ, norm_smul, hδd, hw]
    have h := mul_le_mul (mem_ball_zero_iff.1 hz).le (hTn z hz) (norm_nonneg _) hR0.le
    linarith
  have hΓsym : ∀ z ∈ U, (Γ z)ᵀ = Γ z := fun z hz => by
    have h1 := hΓeq z hz
    have h2 : (Γ z)ᵀ * (1 + z • B) = z • B := by
      have hs : (z • B)ᵀ = z • B := by rw [Matrix.transpose_smul, hsym]
      have hs1 : (1 + z • B)ᵀ = 1 + z • B := by
        rw [Matrix.transpose_add, Matrix.transpose_one, hs]
      calc (Γ z)ᵀ * (1 + z • B) = (Γ z)ᵀ * (1 + z • B)ᵀ := by rw [hs1]
        _ = ((1 + z • B) * Γ z)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = z • B := by rw [h1, hs]
    have h3 : (1 + z • B) * (z • B) = (z • B) * (1 + z • B) := by
      rw [add_mul, mul_add, one_mul, mul_one]
    have h4 : Γ z * (1 + z • B) = z • B := by
      apply (hunit z hz).mul_left_cancel
      rw [← mul_assoc, h1, h3]
    exact (hunit z hz).mul_right_cancel (h2.trans h4.symm)
  -- extended by symmetrisation outside the disc
  set G : ℂ → Fin N → Fin N → ℂ := fun z a b => (Γ z a b + Γ z b a) / 2 with hG
  have hGsym : ∀ z a b, G z a b = G z b a := fun z a b => by simp only [hG, add_comm]
  have hGΓ : ∀ z ∈ U, G z = fun a b => Γ z a b := fun z hz => by
    funext a b
    have : Γ z b a = Γ z a b := congrFun (congrFun (hΓsym z hz) a) b
    simp only [hG, this, add_self_div_two]
  have hΓdiff : ∀ a b, DifferentiableOn ℂ (fun z => Γ z a b) U := by
    intro a b z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hA : DifferentiableAt ℂ (fun z : ℂ => 1 + z • B) z :=
      (differentiableAt_id.smul_const B).const_add 1
    have hinv : DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 + z • B)) z := by
      have hi : DifferentiableAt ℂ Ring.inverse (1 + z • B) :=
        differentiableAt_inverse (𝕜 := ℂ) (hunit z hz)
      exact DifferentiableAt.comp (f := fun z : ℂ => 1 + z • B) z hi hA
    have h : DifferentiableAt ℂ Γ z := differentiableAt_id.smul (hinv.mul_const B)
    exact ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.differentiableAt).comp z h
  have hGdiff : ∀ a b, DifferentiableOn ℂ (fun z => G z a b) U := fun a b =>
    ((hΓdiff a b).add (hΓdiff b a)).div_const 2
  have hGbd : ∀ z ∈ U, Bd (G z) δ := fun z hz => by
    rw [hGΓ z hz]; exact bd_of_norm _ (hΓn z hz)
  -- the determinant factor
  have hg : Adm2 ρ gs := adm2_of_bound gs_bound hρ0.le (by linarith)
  have hg' : Adm2 (2 * ρ) gs := adm2_of_bound gs_bound (by positivity) (by linarith)
  set Bf : Fin N → Fin N → ℂ := fun a b => B a b with hBf
  have hBsym : ∀ a b, B a b = B b a := fun a b => congrFun (congrFun hsym b) a
  set W : ℂ → Fin N → Fin N → ℂ := fun z a b => z * B a b with hW
  have hWsym : ∀ z a b, W z a b = W z b a := fun z a b => by simp only [hW, hBsym a b]
  have hWbd : ∀ z ∈ U, Bd (W z) δ := fun z hz =>
    bd_of_norm (Ω z) ((hΩn z hz).trans (by linarith))
  set D : ℂ → ℂ := fun z => mom (W z) gs 0 with hD
  set F : (Fin N → ℕ) → ℂ → ℂ := fun p z => (∏ a, gs (p a)) * haf (W z) p with hF
  have hDF : D = fun z => ∑' p, F p z := by
    funext z; simp only [hD, mom, zero_add, hF]
  have hWdiff : ∀ a b, DifferentiableOn ℂ (fun z => W z a b) U := fun a b =>
    (differentiable_id.mul_const (B a b)).differentiableOn
  have hFd : ∀ p, DifferentiableOn ℂ (F p) U := fun p =>
    (haf_diff W hWsym hWdiff p).const_mul _
  set u : (Fin N → ℕ) → ℝ := fun p => ∏ a, ‖gs (p a)‖ * beta ρ (p a) with hu
  have hadmg : Adm ρ gs := hg.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _))
    fun m => le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _)) (one_le_pow₀ one_le_two)
  have hus : Summable u := summable_weights hρ0.le fun _ => hadmg
  have hFle : ∀ p, ∀ z ∈ U, ‖F p z‖ ≤ u p := fun p z hz =>
    norm_term_le hδ (hWbd z hz) hρδ (fun _ => gs) p
  have hDd : DifferentiableOn ℂ D U := by
    rw [hDF]; exact Complex.differentiableOn_tsum_of_summable_norm hus hFd hUo hFle
  have hD0 : D 0 = 1 := by
    rw [hDF]
    dsimp only
    rw [tsum_eq_single 0]
    · simp [hF, haf_zero, gs]
    · intro p hp
      have h : haf (W 0) p = 0 := by
        rw [show W 0 = fun a b => 0 * Bf a b from rfl, haf_smul]
        rcases Nat.eq_zero_or_pos (sz p / 2) with h0 | h0
        · have h1 : sz p ≠ 0 := fun h => hp (funext fun a => by
            have := (sum_eq_zero_iff.1 h) a (mem_univ a); exact this)
          have h2 : sz p % 2 ≠ 0 := by omega
          rw [haf, if_neg h2, mul_zero]
        · rw [zero_pow h0.ne', zero_mul]
      simp [hF, h]
  -- the logarithmic derivative of `D`
  set τ : ℂ → ℂ := fun z => -(∑ c, T z c c) / 2 with hτ
  have hTdiff : ∀ a b, DifferentiableOn ℂ (fun z => T z a b) U := by
    intro a b z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hA : DifferentiableAt ℂ (fun z : ℂ => 1 + z • B) z :=
      (differentiableAt_id.smul_const B).const_add 1
    have hinv : DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 + z • B)) z := by
      have hi : DifferentiableAt ℂ Ring.inverse (1 + z • B) :=
        differentiableAt_inverse (𝕜 := ℂ) (hunit z hz)
      exact DifferentiableAt.comp (f := fun z : ℂ => 1 + z • B) z hi hA
    have h : DifferentiableAt ℂ T z := hinv.mul_const B
    exact ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.differentiableAt).comp z h
  have hτd : DifferentiableOn ℂ τ U :=
    ((DifferentiableOn.fun_sum fun c _ => hTdiff c c).neg).div_const 2
  have hDz : ∀ z ∈ U, z * deriv D z = z * (τ z * D z) := by
    intro z hz
    have hder := (Complex.hasSum_deriv_of_summable_norm hus hFd hUo hFle hz).mul_left z
    rw [← hDF] at hder
    have hterm : ∀ p, z * deriv (F p) z = ∑ c, (1 / 2 : ℂ) * ((∏ a, gs (p a)) * p c *
        haf (W z) p) := by
      intro p
      have e : F p = fun z => (∏ a, gs (p a)) * haf Bf p * z ^ (sz p / 2) := by
        funext y
        have e0 : haf (W y) p = y ^ (sz p / 2) * haf Bf p := haf_smul Bf y p
        simp only [hF]
        rw [e0]
        ring
      have e2 : haf (W z) p = z ^ (sz p / 2) * haf Bf p := haf_smul Bf z p
      have e3 : ∑ c, (1 / 2 : ℂ) * ((∏ a, gs (p a)) * p c * haf (W z) p) =
          (sz p : ℂ) / 2 * ((∏ a, gs (p a)) * haf (W z) p) := by
        unfold sz
        rw [Nat.cast_sum, sum_div, sum_mul]
        exact sum_congr rfl fun c _ => by ring
      rw [e3, e, ((hasDerivAt_pow (sz p / 2) z).const_mul _).deriv, e2]
      by_cases hpar : sz p % 2 = 0
      · obtain ⟨r, hr⟩ : ∃ r, sz p = 2 * r := ⟨sz p / 2, by omega⟩
        have h1 : sz p / 2 = r := by omega
        rw [h1, hr]
        push_cast
        rcases r with _ | r
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; ring
      · have : haf Bf p = 0 := by rw [haf, if_neg hpar]
        simp [this]
    have hsc : ∀ c : Fin N, Summable fun p : Fin N → ℕ => (∏ a, gs (p a)) * p c * haf (W z) p := by
      intro c
      refine Summable.of_norm_bounded (summable_weights2 hρ0.le fun _ : Fin N => hg) fun p => ?_
      have h5 : (p c : ℝ) ≤ ∏ a, (2 : ℝ) ^ p a := by
        have h6 : (p c : ℝ) ≤ 2 ^ p c := by exact_mod_cast (Nat.lt_two_pow_self).le
        refine h6.trans ?_
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ one_le_two
          (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ c))
      have h9 : 0 ≤ ∏ a, ‖gs (p a)‖ := prod_nonneg fun a _ => norm_nonneg _
      rw [norm_mul, norm_mul, norm_prod, Complex.norm_natCast, prod_mul_distrib,
        prod_mul_distrib]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 h9) (haf_bound hδ (hWbd z hz) hρδ p)
        (norm_nonneg _) (mul_nonneg h9 (prod_nonneg fun a _ => by positivity))).trans_eq ?_
      ring
    have hL1 : ∀ c : Fin N, ∑' p : Fin N → ℕ, (∏ a, gs (p a)) * p c * haf (W z) p =
        -(G z c c * D z) := by
      intro c
      have h1 := sum_gs_shift (W z) (e1 c) c
      have h2 : ∀ p : Fin N → ℕ, e1 c + p - e1 c = p := fun p => by
        funext a; simp
      simp only [h2] at h1
      rw [h1]
      have h3 : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, W z c d * (v d - y d)) →
          ∀ c, y c = ∑ d, G z c d * v d := by
        intro y v h c
        have h4 : (1 + z • B) *ᵥ y = (z • B) *ᵥ v := by
          funext a
          rw [add_mulVec, one_mulVec, Pi.add_apply]
          have h5 : ((z • B) *ᵥ v) a - ((z • B) *ᵥ y) a = y a := by
            conv_rhs => rw [h a]
            simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, hW, ← sum_sub_distrib]
            exact sum_congr rfl fun d _ => by ring
          linear_combination -h5
        have h6 : y = Γ z *ᵥ v := by
          have h7 : (1 + z • B) *ᵥ y = (1 + z • B) *ᵥ (Γ z *ᵥ v) := by
            rw [h4, mulVec_mulVec, hΓeq z hz]
          obtain ⟨q, hq⟩ := hunit z hz
          have h8 := congrArg (fun t => (↑q⁻¹ : Matrix (Fin N) (Fin N) ℂ) *ᵥ t) h7
          simp only [mulVec_mulVec, ← mul_assoc] at h8 ⊢
          rw [← hq] at h8
          simpa only [Units.inv_mul, one_mul, one_mulVec] using h8
        rw [hGΓ z hz]
        exact congrFun h6 c
      rw [mom_gauss (hWsym z) (hGsym z) hδ (hWbd z hz) hρδ hρ0 hg hg' h3]
      have h9 : haf (G z) (e1 c + e1 c) = G z c c := by
        rw [haf_wick _ (hGsym z), sum_eq_single c]
        · simp [haf_zero]
        · intro d _ hd
          simp [Pi.single_eq_of_ne hd]
        · simp
      rw [h9]
      simp only [hD]
      ring
    have hsum : HasSum (fun p => z * deriv (F p) z)
        (∑ c, (1 / 2 : ℂ) * -(G z c c * D z)) := by
      simp only [hterm]
      refine hasSum_sum fun c _ => ?_
      rw [← hL1 c]
      exact ((hsc c).hasSum).mul_left _
    rw [hder.unique hsum]
    have h10 : ∀ c, G z c c = z * T z c c := fun c => by
      rw [hGΓ z hz]; simp [hΓ]
    simp only [h10, hτ]
    rw [neg_div, neg_mul, mul_neg, sum_div, sum_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by ring
  have hDeriv : ∀ z ∈ U, deriv D z = τ z * D z := by
    have hc1 : ContinuousOn (deriv D) U := (hDd.deriv hUo).continuousOn
    have hc2 : ContinuousOn (fun z => τ z * D z) U := (hτd.mul hDd).continuousOn
    have hne : ∀ z ∈ U, z ≠ 0 → deriv D z = τ z * D z := fun z hz h0 =>
      mul_left_cancel₀ h0 (hDz z hz)
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    swap
    · exact hne z hz h0
    have hU0 : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds hz
    have t1 := (hc1.continuousAt hU0).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have t2 := (hc2.continuousAt hU0).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [nhdsWithin_le_nhds hU0, self_mem_nhdsWithin] with y hy hy0
    exact hne y hy hy0
  obtain ⟨g, hgd⟩ := hτd.isExactOn_ball
  set k : ℂ → ℂ := fun z => g z - g 0 with hk
  have hkd : ∀ z ∈ U, HasDerivAt k (τ z) z := fun z hz => (hgd z hz).sub_const _
  have h0U : (0 : ℂ) ∈ U := mem_ball_self hR0
  have hDk : ∀ z ∈ U, D z = Complex.exp (k z) := by
    intro z hz
    set h : ℂ → ℂ := fun z => D z * Complex.exp (-k z) with hh
    have hhd : ∀ y ∈ U, HasDerivAt h 0 y := by
      intro y hy
      have h1 : HasDerivAt D (τ y * D y) y := by
        rw [← hDeriv y hy]
        exact (hDd.differentiableAt (hUo.mem_nhds hy)).hasDerivAt
      refine (h1.mul (hkd y hy).neg.cexp).congr_deriv ?_
      rw [Pi.neg_apply]; ring
    have h2 : h z = h 0 := hUo.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun y hy => (hhd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hhd y hy).deriv) hz h0U
    have h3 : h 0 = 1 := by simp [hh, hD0, hk]
    rw [h3, hh] at h2
    have h4 := congrArg (· * Complex.exp (k z)) h2
    simpa only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
      one_mul] using h4
  have hkn : ∀ z ∈ U, ‖k z‖ ≤ N * w := by
    intro z hz
    have hτn : ∀ y ∈ U, ‖τ y‖ ≤ N * β0 := by
      intro y hy
      have h1 : ∀ c, ‖T y c c‖ ≤ 2 * β0 := fun c => by
        refine le_trans ?_ (hTn y hy)
        have h3 := Matrix.l2_opNorm_mulVec (T y) (WithLp.toLp 2 (Pi.single c 1))
        have h4 : ‖(WithLp.toLp 2 (Pi.single c (1 : ℂ)) : EuclideanSpace ℂ (Fin N))‖ = 1 := by
          rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
        rw [h4, mul_one] at h3
        refine le_trans ?_ h3
        refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ c)
        simp [mulVec_single]
      rw [hτ, norm_div, norm_neg, Complex.norm_two, div_le_iff₀ two_pos]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ => h1 c).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h5 := (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hkd y hy).hasDerivWithinAt) hτn h0U hz
    have h6 : k 0 = 0 := by simp [hk]
    rw [h6, sub_zero, sub_zero] at h5
    refine h5.trans ?_
    rw [hw, mul_assoc, mul_comm R]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hβ0)
      (Nat.cast_nonneg _)
  exact ⟨k, fun z hz => (hkd z hz).differentiableAt, fun z hz => ⟨hDk z hz, hkn z hz⟩⟩

end

end TwoFactorizations
