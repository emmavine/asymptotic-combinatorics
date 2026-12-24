module

public import HamiltonDecompositions.HamRowAsym

/-!
# `rowHam : RowHam`

Proposition 5.2 (2), formula (5.3): for a typical profile, the probability that a row is a Hamilton cycle is
`rowP N k (1 + O(k N^(-1/10)))` times the probability that its cells have no cycle.
-/

@[expose] public section

namespace HamiltonDecompositions.Row

open Finset Equiv MeasureTheory Complex Filter
open HamiltonDecompositions.LH (inv_of_mem ne_of_mem)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem card_mOn)
open TwoFactorizations (profiles degMats bsize Atypical)
open TwoFactorizations.Cell (cellsH halfs mem_halfs)
open scoped Classical Real Topology

noncomputable section

/-! ## The central estimate -/

section central

variable {E W : Type*} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W] {c : E → Fin 2 → Option W} {m δ ρ : ℝ}

def Dn (W : Type*) [Fintype W] [DecidableEq W] (m : ℝ) : ℝ := ((1 / 2 : ℝ) • (L0 m : Matrix W W ℝ)).det

theorem Dn_mul_G0 [Nonempty W] (hm : 0 < m) :
    Dn W m * G0 (Fintype.card W) (m / 8)
      = √(2 * π * m * (Fintype.card W + 1)) ^ Fintype.card W / √(Fintype.card W + 1) := by
  set d := Fintype.card W with hd
  set k : ℝ := d + 1 with hk
  have hk0 : 0 < k := by positivity
  unfold Dn G0
  rw [Matrix.det_smul, det_L0, ← hd, ← hk]
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hs2 : √k ^ 2 = k := Real.sq_sqrt hk0.le
  have e : (1 / 2 : ℝ) * m * k * √(π / (m / 8)) / √k = √(2 * π * m * k) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h1 : √(π / (m / 8)) ^ 2 = π / (m / 8) := Real.sq_sqrt (by positivity)
    have : (1 / 2 * m * k * √(π / (m / 8)) / √k) * (1 / 2 * m * k * √(π / (m / 8)) / √k)
        = (1 / 2 * m * k) ^ 2 * √(π / (m / 8)) ^ 2 / √k ^ 2 := by ring
    rw [this, h1, hs2]
    field_simp
    ring
  rw [← e]
  simp only [div_pow, mul_pow]
  field_simp
  exact hs2

theorem one_le_Dn_mul_G0 [Nonempty W] (hm : 1 ≤ m) : 1 ≤ Dn W m * G0 (Fintype.card W) (m / 8) := by
  rw [Dn_mul_G0 (by linarith)]
  set d := Fintype.card W with hd
  have hd1 : 1 ≤ d := Fintype.card_pos
  set k : ℝ := d + 1 with hk
  have hk0 : 0 < k := by positivity
  rw [one_le_div (Real.sqrt_pos.2 hk0)]
  have h1 : k ≤ 2 * π * m * k := by
    refine le_mul_of_one_le_left hk0.le ?_
    have := Real.pi_gt_three
    nlinarith
  have h2 : 1 ≤ √(2 * π * m * k) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ k := by rw [hk]; linarith [Nat.cast_nonneg (α := ℝ) d]
    linarith
  exact (Real.sqrt_le_sqrt h1).trans (le_self_pow₀ h2 (by omega))

theorem odd_integral {f : (W → ℝ) → ℂ} (h : ∀ θ, f (-θ) = -f θ) (r : ℝ) : ∫ θ in box W r, f θ = 0 := by
  have hb : MeasurableSet (box W r) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmem : ∀ θ : W → ℝ, -θ ∈ box W r ↔ θ ∈ box W r := by
    intro θ
    unfold box
    simp only [Set.mem_univ_pi, Set.mem_Icc, Pi.neg_apply]
    refine forall_congr' fun j => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have h1 : ∫ θ, (box W r).indicator f (-θ) = ∫ θ, (box W r).indicator f θ :=
    integral_neg_eq_self ((box W r).indicator f) volume
  have h2 : (fun θ => (box W r).indicator f (-θ)) = fun θ => -(box W r).indicator f θ := by
    funext θ
    by_cases ht : θ ∈ box W r
    · rw [Set.indicator_of_mem ((hmem θ).2 ht), Set.indicator_of_mem ht, h]
    · rw [Set.indicator_of_notMem (mt (hmem θ).1 ht), Set.indicator_of_notMem ht, neg_zero]
  rw [h2, integral_neg] at h1
  rw [← integral_indicator hb]
  exact CharZero.neg_eq_self_iff.1 h1

set_option maxHeartbeats 2000000 in
/-- **The integral of `G`.** -/
theorem integral_Gf [Nonempty W] (hc : ∀ v, c v 0 ≠ c v 1) (hpc : ∀ a b, a ≠ b → |(pc c a b : ℝ) - m| ≤ δ * m)
    (hm : 1 ≤ m) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hdδ : Fintype.card W * δ ≤ 1 / 4) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 8)
    (hs : (Fintype.card W : ℝ) ^ 2 * (δ + 8 * ρ) ≤ 1) (hdm : (Fintype.card W : ℝ) ≤ m / 4)
    (hN : Fintype.card E * ρ ^ 4 ≤ 1) :
    ‖(∫ θ in box W π, Gf c θ) - (Dn W m * G0 (Fintype.card W) (m / 8) : ℝ)‖ ≤
      (4 * (Fintype.card W * δ) + Fintype.card E * ρ ^ 4
        + Real.exp (-(m * ρ ^ 2 / 16)) * √2 ^ Fintype.card W
        + 2 * ((Fintype.card W : ℝ) ^ 2 * (δ + 8 * ρ)) ^ 2
        + ((Fintype.card E : ℝ) * Fintype.card W * (2 * π)) ^ Fintype.card W * Real.exp (-(m * ρ ^ 2 / 16)))
      * (Dn W m * G0 (Fintype.card W) (m / 8)) := by
  set d := Fintype.card W with hd
  set NE : ℝ := (Fintype.card E : ℝ) with hNE
  have hm0 : 0 < m := by linarith
  have hd1 : 1 ≤ d := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hNE0 : 0 ≤ NE := Nat.cast_nonneg _
  set D := Dn W m with hD
  set I := G0 d (m / 8) with hI
  have hDI : 1 ≤ D * I := one_le_Dn_mul_G0 hm
  have hI0 : 0 < I := G0_pos _ (by positivity)
  have hD0 : 0 < D := pos_of_mul_pos_left (by linarith) hI0.le
  set B := box W ρ with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBc : IsCompact B := isCompact_box ρ
  have hπ8 : ρ ≤ π := by linarith [Real.pi_gt_three]
  have hBsub : B ⊆ box W π := by
    intro θ hθ j _
    have := hθ j (Set.mem_univ j)
    exact ⟨by linarith [this.1], this.2.trans hπ8⟩
  have habs : ∀ θ ∈ B, ∀ j, |θ j| ≤ ρ := fun θ hθ j => abs_le.2 (hθ j (Set.mem_univ j))
  have hphi : ∀ θ ∈ B, ∀ v, |phi c v θ| ≤ ρ := by
    intro θ hθ v
    have h : ∀ a, |ext0 θ a| ≤ ρ := by
      intro a
      cases a with
      | none => simpa [ext0] using hρ
      | some j => exact habs θ hθ j
    unfold phi
    rw [sum_qv, abs_div, abs_two]
    have := abs_sub (ext0 θ (c v 0)) (ext0 θ (c v 1))
    linarith [h (c v 0), h (c v 1)]
  have hcos : ∀ θ ∈ B, ∀ v, 1 / 2 ≤ Real.cos (phi c v θ) := by
    intro θ hθ v
    have h1 := hphi θ hθ v
    have h2 : phi c v θ ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hρ1) 2
    have h3 := Real.one_sub_sq_div_two_le_cos (x := phi c v θ)
    norm_num at h2
    linarith
  have hcos0 : ∀ θ ∈ B, ∀ v, Real.cos (phi c v θ) ≠ 0 := fun θ hθ v => by
    have := hcos θ hθ v; linarith
  have htan : ∀ θ ∈ B, ∀ v, |Real.tan (phi c v θ)| ≤ 2 * ρ := by
    intro θ hθ v
    have h1 := hcos θ hθ v
    have hpos : 0 < Real.cos (phi c v θ) := by linarith
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine (Real.abs_sin_le_abs.trans (hphi θ hθ v)).trans ?_
    nlinarith
  -- the products of cosines
  set K : (W → ℝ) → ℝ := fun θ => ∏ v, Real.cos (phi c v θ) with hK
  have hKc : Continuous K := by
    rw [hK]
    exact continuous_finsetProd _ fun v _ => Real.continuous_cos.comp (continuous_phi v)
  have hsumphi : ∀ θ : W → ℝ, ∑ v, phi c v θ ^ 2 / 2 = Qc c θ / 8 := by
    intro θ
    unfold Qc
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    unfold phi; ring
  have hKbounds : ∀ θ ∈ B, (1 - NE * ρ ^ 4) * Real.exp (-(Qc c θ / 8)) ≤ K θ ∧ K θ ≤ Real.exp (-(Qc c θ / 8))
      ∧ 0 ≤ K θ := by
    intro θ hθ
    have h0 : ∀ v ∈ (univ : Finset E), 0 ≤ Real.cos (phi c v θ) := fun v _ => by
      have := hcos θ hθ v; linarith
    refine ⟨?_, ?_, prod_nonneg h0⟩
    · have h1 : Real.exp (-(Qc c θ / 8) - ∑ v, phi c v θ ^ 4) ≤ K θ := by
        rw [← hsumphi, ← sum_neg_distrib, ← sum_sub_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun v _ => gauss_le_cos ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) ((hphi θ hθ v).trans (by linarith))
      refine le_trans ?_ h1
      have h2 : ∑ v, phi c v θ ^ 4 ≤ NE * ρ ^ 4 := by
        refine (sum_le_sum fun v _ => ?_).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul, hNE])
        have e : phi c v θ ^ 4 = |phi c v θ| ^ 4 := (Even.pow_abs (by decide : Even 4) _).symm
        rw [e]
        exact pow_le_pow_left₀ (abs_nonneg _) (hphi θ hθ v) 4
      rw [sub_eq_add_neg (-(Qc c θ / 8)), Real.exp_add, mul_comm (1 - NE * ρ ^ 4)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have := Real.add_one_le_exp (-∑ v, phi c v θ ^ 4)
      linarith
    · rw [← hsumphi, ← sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod₀ h0 fun v _ => cos_le_gauss ?_
      exact (hphi θ hθ v).trans (by linarith [Real.pi_gt_three])
  set P := ∫ θ in B, K θ with hP
  have hKi : IntegrableOn K B := hKc.continuousOn.integrableOn_compact hBc
  have hP0 : 0 ≤ P := setIntegral_nonneg hBm fun θ hθ => (hKbounds θ hθ).2.2
  -- the Gaussian integrals
  have hQ := fun θ => Qc_bounds hc hpc θ
  have hQcont : Continuous (Qc c) := by unfold Qc; fun_prop
  set J := ∫ θ in B, Real.exp (-(Qc c θ / 8)) with hJ
  have hJi : IntegrableOn (fun θ => Real.exp (-(Qc c θ / 8))) B :=
    (Real.continuous_exp.comp (hQcont.div_const 8).neg).continuousOn.integrableOn_compact hBc
  have hPJ : (1 - NE * ρ ^ 4) * J ≤ P ∧ P ≤ J := by
    constructor
    · rw [hJ, ← integral_const_mul]
      exact setIntegral_mono_on (hJi.const_mul _) hKi hBm fun θ hθ => (hKbounds θ hθ).1
    · exact setIntegral_mono_on hKi hJi hBm fun θ hθ => (hKbounds θ hθ).2.1
  set cm : ℝ := (1 - δ) * (m / 8) with hcm
  set cp : ℝ := (1 + δ) * (m / 8) with hcp
  have hcm0 : 0 < cm := mul_pos (by linarith) (by positivity)
  have hcp0 : 0 < cp := mul_pos (by linarith) (by positivity)
  set εt := Real.exp (-(m * ρ ^ 2 / 16)) * √2 ^ d with hεt
  have hεt0 : 0 ≤ εt := by positivity
  have hJup : J ≤ I * (1 + 2 * (d * δ)) := by
    have h1 : J ≤ ∫ θ : W → ℝ, Real.exp (-cm * Q0 θ) := by
      refine (setIntegral_mono_on hJi (integrable_Q0 hcm0).integrableOn hBm fun θ _ => ?_).trans
        (setIntegral_le_integral (integrable_Q0 hcm0) (Eventually.of_forall fun _ => (Real.exp_pos _).le))
      refine Real.exp_le_exp.2 ?_
      have := (hQ θ).1
      have e : -cm * Q0 θ = -((1 - δ) * m * Q0 θ / 8) := by rw [hcm]; ring
      rw [e]; linarith
    refine h1.trans ?_
    rw [integral_Q0, ← hd, hcm, G0_scale d (by positivity) (by linarith), ← hI]
    refine mul_le_mul_of_nonneg_left ?_ hI0.le
    have h2 : (√(1 - δ))⁻¹ ≤ (1 - δ)⁻¹ := by
      refine inv_anti₀ (by linarith) ?_
      rw [Real.le_sqrt (by linarith) (by linarith)]
      nlinarith
    refine (pow_le_pow_left₀ (by positivity) h2 d).trans ?_
    have h3 : 1 - d * δ ≤ (1 - δ) ^ d := by
      have := one_add_mul_le_pow (a := -δ) (by linarith) d
      rw [← sub_eq_add_neg] at this
      linarith
    have h4 : (0 : ℝ) < 1 - d * δ := by linarith
    rw [inv_pow]
    refine (inv_anti₀ h4 h3).trans ?_
    rw [inv_le_iff_one_le_mul₀ h4]
    have h5 : 0 ≤ (d : ℝ) * δ := by positivity
    nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ 1 - 2 * (d * δ))]
  have hJlo : I * (1 - d * δ - εt) ≤ J := by
    set Gp := G0 d cp with hGp
    have hGp0 : 0 < Gp := G0_pos _ hcp0
    have hGpI : Gp ≤ I ∧ I * (1 - d * δ) ≤ Gp := by
      rw [hGp, hcp, G0_scale d (by positivity) (by linarith), ← hI]
      have h1 : 1 ≤ √(1 + δ) := by rw [Real.one_le_sqrt]; linarith
      constructor
      · refine mul_le_of_le_one_right hI0.le (pow_le_one₀ (by positivity) ?_)
        exact inv_le_one_of_one_le₀ h1
      · refine mul_le_mul_of_nonneg_left ?_ hI0.le
        have h2 : √(1 + δ) ≤ 1 + δ := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        have h3 : 1 - δ ≤ (√(1 + δ))⁻¹ := by
          refine le_trans ?_ (inv_anti₀ (by positivity) h2)
          rw [← one_div, le_div_iff₀ (by linarith)]
          nlinarith
        refine le_trans ?_ (pow_le_pow_left₀ (by linarith) h3 d)
        have := one_add_mul_le_pow (a := -δ) (by linarith) d
        rw [← sub_eq_add_neg] at this
        linarith
    have htail : ∫ θ in Bᶜ, Real.exp (-cp * Q0 θ) ≤ εt * Gp := by
      have h1 : ∫ θ in Bᶜ, Real.exp (-cp * Q0 θ)
          ≤ ∫ θ in Bᶜ, Real.exp (-(cp * ρ ^ 2 / 2)) * Real.exp (-(cp / 2) * Q0 θ) := by
        refine setIntegral_mono_on (integrable_Q0 hcp0).integrableOn
          ((integrable_Q0 (by positivity)).const_mul _).integrableOn hBm.compl fun θ hθ => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hρQ : ρ ^ 2 ≤ Q0 θ := by
          refine le_trans ?_ (sq_le_Q0 θ)
          have : ∃ j, ρ ≤ |θ j| := by
            by_contra hcon
            push Not at hcon
            exact hθ fun j _ => abs_le.1 (hcon j).le
          obtain ⟨j, hj⟩ := this
          refine le_trans ?_ (single_le_sum (fun i _ => sq_nonneg (θ i)) (mem_univ j))
          rw [← sq_abs (θ j)]
          exact pow_le_pow_left₀ hρ hj 2
        nlinarith [mul_le_mul_of_nonneg_left hρQ hcp0.le]
      refine h1.trans ((setIntegral_le_integral ((integrable_Q0 (by positivity)).const_mul _)
        (Eventually.of_forall fun _ => by positivity)).trans ?_)
      rw [integral_const_mul, integral_Q0, ← hd]
      have e : G0 d (cp / 2) = Gp * √2 ^ d := by
        rw [show cp / 2 = 2⁻¹ * cp by ring, G0_scale d hcp0 (by norm_num), Real.sqrt_inv, inv_inv, hGp]
      rw [e, hεt]
      have h2 : Real.exp (-(cp * ρ ^ 2 / 2)) ≤ Real.exp (-(m * ρ ^ 2 / 16)) := by
        refine Real.exp_le_exp.2 ?_
        rw [hcp]
        nlinarith [mul_nonneg (mul_nonneg hδ hm0.le) (sq_nonneg ρ)]
      calc Real.exp (-(cp * ρ ^ 2 / 2)) * (Gp * √2 ^ d)
          ≤ Real.exp (-(m * ρ ^ 2 / 16)) * (Gp * √2 ^ d) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    have h1 : ∫ θ in B, Real.exp (-cp * Q0 θ) ≤ J := by
      refine setIntegral_mono_on (integrable_Q0 hcp0).integrableOn hJi hBm fun θ _ => ?_
      refine Real.exp_le_exp.2 ?_
      have := (hQ θ).2
      have e : -cp * Q0 θ = -((1 + δ) * m * Q0 θ / 8) := by rw [hcp]; ring
      rw [e]; linarith
    have h2 := integral_add_compl hBm (integrable_Q0 (W := W) hcp0)
    rw [integral_Q0, ← hd, ← hGp] at h2
    by_cases h3 : εt ≤ 1
    swap
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hI0.le ?_) (setIntegral_nonneg hBm fun _ _ => (Real.exp_pos _).le)
      have : 0 ≤ (d : ℝ) * δ := by positivity
      push Not at h3; linarith
    have h4 : I * (1 - d * δ) * (1 - εt) ≤ Gp * (1 - εt) := mul_le_mul_of_nonneg_right hGpI.2 (by linarith)
    have h5 : 0 ≤ I * (d * δ) * εt := by positivity
    nlinarith
  -- the integral on the central box
  set X := Xm c m with hX
  set h1f : (W → ℝ) → ℂ := fun θ => (K θ : ℂ) * (1 + (X.trace : ℂ)) with h1f_def
  set h2f : (W → ℝ) → ℂ := fun θ => (K θ : ℂ) * (Complex.I * ((Ym c m θ).trace : ℂ)) with h2f_def
  set h3f : (W → ℝ) → ℂ := fun θ => Gf c θ / (D : ℂ) - h1f θ - h2f θ with h3f_def
  set ε : ℝ := δ + 8 * ρ with hε
  have hε0 : 0 ≤ ε := by positivity
  have h1c : Continuous h1f := by
    rw [h1f_def]; fun_prop
  have h2c : ContinuousOn h2f B := by
    have hD' : ContinuousOn (fun θ => (Ym c m θ).trace) B := by
      have htc : ∀ v, ContinuousOn (fun θ => Real.tan (phi c v θ)) B := fun v =>
        Real.continuousOn_tan.comp (continuous_phi v).continuousOn fun θ hθ => hcos0 θ hθ v
      unfold Ym Matrix.trace Matrix.diag
      refine continuousOn_finsetSum _ fun j _ => ?_
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_)
      show ContinuousOn (fun θ => ∑ v, Real.tan (phi c v θ) / 2 * tv c v i * qv c v j) B
      exact continuousOn_finsetSum _ fun v _ => (((htc v).div_const 2).mul continuousOn_const).mul continuousOn_const
    rw [h2f_def]
    exact (Complex.continuous_ofReal.comp hKc).continuousOn.mul
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hD'))
  have h3c : ContinuousOn h3f B := by
    rw [h3f_def]
    exact ((continuous_Gf.continuousOn.div_const _).sub h1c.continuousOn).sub h2c
  have h1i : IntegrableOn h1f B := h1c.continuousOn.integrableOn_compact hBc
  have h2i : IntegrableOn h2f B := h2c.integrableOn_compact hBc
  have h3i : IntegrableOn h3f B := h3c.integrableOn_compact hBc
  -- the pointwise bound of the remainder
  have h3b : ∀ θ ∈ B, ‖h3f θ‖ ≤ ((d : ℝ) ^ 2 * ε) ^ 2 * K θ := by
    intro θ hθ
    set M : Matrix W W ℂ := Matrix.of fun j l => (X j l : ℂ) + Complex.I * (Ym c m θ j l : ℂ) with hM
    have hMb : ∀ j l, ‖M j l‖ ≤ ε := by
      intro j l
      rw [hM, Matrix.of_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, hε]
      refine add_le_add (abs_Xm hc hm0 hδ hpc j l) ?_
      exact (abs_Ym hc hm0 hδ1 hpc (htan θ hθ) j l).trans (by linarith)
    have hdet := det_one_add M hε0 hMb (by rw [← hd]; exact hs)
    have htr : M.trace = (X.trace : ℂ) + Complex.I * ((Ym c m θ).trace : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, hM, Matrix.of_apply, sum_add_distrib, ofReal_sum, mul_sum]
    have hmat : (Matrix.of fun j l => (Lm c j l : ℂ) / 2 + Complex.I * (Dm c θ j l : ℂ))
        = (((1 / 2 : ℝ) • (L0 m : Matrix W W ℝ)).map (algebraMap ℝ ℂ)) * (1 + M) := by
      have eX : (L0 m : Matrix W W ℝ) * X = Lm c - L0 m := by
        rw [hX]; unfold Xm
        rw [← Matrix.mul_assoc, L0_Li hm0.ne', Matrix.one_mul]
      have eY : (L0 m : Matrix W W ℝ) * Ym c m θ = (2 : ℝ) • Dm c θ := by
        unfold Ym
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, L0_Li hm0.ne', Matrix.one_mul]
      have hM' : M = X.map (algebraMap ℝ ℂ) + Complex.I • (Ym c m θ).map (algebraMap ℝ ℂ) := by
        ext j l; rfl
      have eX' := congrArg (fun A : Matrix W W ℝ => A.map (algebraMap ℝ ℂ)) eX
      have eY' := congrArg (fun A : Matrix W W ℝ => A.map (algebraMap ℝ ℂ)) eY
      simp only [Matrix.map_mul] at eX' eY'
      have e0 : ((1 / 2 : ℝ) • (L0 m : Matrix W W ℝ)).map (algebraMap ℝ ℂ)
          = (1 / 2 : ℂ) • (L0 m : Matrix W W ℝ).map (algebraMap ℝ ℂ) := by
        ext j l; simp [Matrix.smul_apply]
      rw [e0, hM', Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, eX', eY']
      ext j l
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply,
        smul_eq_mul, Complex.coe_algebraMap]
      push_cast
      ring
    have hdetD : (((1 / 2 : ℝ) • (L0 m : Matrix W W ℝ)).map (algebraMap ℝ ℂ)).det = (D : ℂ) := by
      rw [hD]; unfold Dn
      exact (RingHom.map_det (algebraMap ℝ ℂ) _).symm
    have hG : Gf c θ = (K θ : ℂ) * ((D : ℂ) * (1 + M).det) := by
      rw [Gf_central θ (hcos0 θ hθ), hmat, Matrix.det_mul, hdetD, hK]
      push_cast
      rfl
    have e : h3f θ = (K θ : ℂ) * ((1 + M).det - 1 - M.trace) := by
      have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
      simp only [h3f_def, h1f_def, h2f_def]
      rw [hG, htr]
      field_simp
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hKbounds θ hθ).2.2, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hKbounds θ hθ).2.2
    rw [← hd] at hdet
    exact hdet
  have h3int : ‖∫ θ in B, h3f θ‖ ≤ ((d : ℝ) ^ 2 * ε) ^ 2 * P := by
    rw [hP, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hKi.const_mul _) ?_
    exact (ae_restrict_iff' hBm).2 (Eventually.of_forall h3b)
  have h2int : ∫ θ in B, h2f θ = 0 := by
    refine odd_integral (fun θ => ?_) ρ
    have ephi : ∀ v, phi c v (-θ) = -phi c v θ := by
      intro v; unfold phi
      simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, neg_div]
    have eK : K (-θ) = K θ := by
      simp only [hK, ephi, Real.cos_neg]
    have eD : Dm c (-θ) = -Dm c θ := by
      ext j l
      unfold Dm
      simp only [Matrix.of_apply, Matrix.neg_apply, ephi, Real.tan_neg, neg_div, neg_mul, sum_neg_distrib]
    have eY : Ym c m (-θ) = -Ym c m θ := by
      unfold Ym; rw [eD, Matrix.mul_neg, smul_neg]
    simp only [h2f_def, eK, eY, Matrix.trace_neg]
    push_cast; ring
  have htrX : |X.trace| ≤ d * δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j _ => abs_Xm hc hm0 hδ hpc j j).trans_eq ?_
    rw [sum_const, card_univ, ← hd, nsmul_eq_mul]
  have hBint : ∫ θ in B, Gf c θ = (D : ℂ) * ((P : ℂ) * (1 + (X.trace : ℂ)) + ∫ θ in B, h3f θ) := by
    have e : ∀ θ, Gf c θ = (D : ℂ) * (h1f θ + h2f θ + h3f θ) := by
      intro θ
      have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
      simp only [h3f_def]
      field_simp
      ring
    have h12 : IntegrableOn (fun θ => h1f θ + h2f θ) B := h1i.add h2i
    have s1 : ∫ θ in B, (h1f θ + h2f θ + h3f θ) = (∫ θ in B, h1f θ) + (∫ θ in B, h2f θ) + ∫ θ in B, h3f θ := by
      rw [integral_add h12 h3i, integral_add h1i h2i]
    have s2 : ∫ θ in B, h1f θ = (P : ℂ) * (1 + (X.trace : ℂ)) := by
      simp only [h1f_def]
      rw [integral_mul_const, integral_complex_ofReal, ← hP]
    rw [setIntegral_congr_fun hBm (fun θ _ => e θ), integral_const_mul, s1, s2, h2int, add_zero]
  -- outside the central box
  have hout : ‖∫ θ in box W π \ B, Gf c θ‖
      ≤ ((NE * d * (2 * π)) ^ d * Real.exp (-(m * ρ ^ 2 / 16))) := by
    have hfin : volume (box W π \ B) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) (isCompact_box π).measure_lt_top
    have h1 : ∀ θ ∈ box W π \ B, ‖Gf c θ‖ ≤ (NE * d) ^ d * Real.exp (-(m * ρ ^ 2 / 16)) := by
      intro θ hθ
      have h := Gf_tail hc hpc θ hθ.1
      rw [← hd, ← hNE] at h
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      have hsq : ρ ^ 2 ≤ ∑ j, θ j ^ 2 := by
        have : ∃ j, ρ ≤ |θ j| := by
          by_contra hcon
          push Not at hcon
          exact hθ.2 fun j _ => abs_le.1 (hcon j).le
        obtain ⟨j, hj⟩ := this
        refine le_trans ?_ (single_le_sum (fun i _ => sq_nonneg (θ i)) (mem_univ j))
        rw [← sq_abs (θ j)]
        exact pow_le_pow_left₀ hρ hj 2
      have h2 : m / 2 ≤ (1 - δ) * m - d := by
        nlinarith [mul_le_mul_of_nonneg_right hδ1 hm0.le]
      have h3 := mul_le_mul h2 hsq (sq_nonneg ρ) (le_trans (by positivity) h2)
      nlinarith
    have h2 := norm_setIntegral_le_of_norm_le_const hfin h1
    have h3 : volume.real (box W π \ B) ≤ (2 * π) ^ d := by
      refine (measureReal_mono Set.sdiff_subset (isCompact_box π).measure_lt_top.ne).trans_eq ?_
      unfold box
      rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
      simp only [Real.volume_Icc, sub_neg_eq_add]
      rw [prod_const, card_univ, ← hd, ENNReal.toReal_ofReal (by positivity), two_mul]
    refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
    rw [mul_pow (NE * d) (2 * π)]
    ring
  have hsplit : ∫ θ in box W π, Gf c θ = (∫ θ in B, Gf c θ) + ∫ θ in box W π \ B, Gf c θ := by
    have hi : IntegrableOn (Gf c) (box W π) := continuous_Gf.continuousOn.integrableOn_compact (isCompact_box π)
    have := integral_inter_add_sdiff (μ := volume) (s := box W π) hBm hi
    rw [Set.inter_eq_self_of_subset_right hBsub] at this
    exact this.symm
  -- assembly
  set p := P / I with hp
  have hPp : P = p * I := by rw [hp, div_mul_cancel₀ _ hI0.ne']
  have hp0 : 0 ≤ p := div_nonneg hP0 hI0.le
  have hpup : p ≤ 1 + 2 * (d * δ) := by
    rw [hp, div_le_iff₀ hI0, mul_comm]; exact hPJ.2.trans hJup
  have hplo : 1 - NE * ρ ^ 4 - d * δ - εt ≤ p := by
    rw [hp, le_div_iff₀ hI0]
    have hN' : 0 ≤ 1 - NE * ρ ^ 4 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hJlo hN'
    refine le_trans ?_ (h1.trans hPJ.1)
    have h2 : 0 ≤ (NE * ρ ^ 4) * (d * δ + εt) := by positivity
    nlinarith [mul_nonneg h2 hI0.le]
  have hp1 : |p - 1| ≤ NE * ρ ^ 4 + 2 * (d * δ) + εt := by
    have h1 : 0 ≤ NE * ρ ^ 4 := by positivity
    have h2 : 0 ≤ (d : ℝ) * δ := by positivity
    rw [abs_le]; constructor <;> linarith
  have hp2 : p ≤ 2 := by linarith
  have hmain : ‖(∫ θ in B, Gf c θ) - ((D * I : ℝ) : ℂ)‖
      ≤ (|p - 1| + d * δ * p + ((d : ℝ) ^ 2 * ε) ^ 2 * p) * (D * I) := by
    set R := ∫ θ in B, h3f θ with hR
    have hRI : ‖R‖ ≤ ((d : ℝ) ^ 2 * ε) ^ 2 * p * I := by
      refine h3int.trans_eq ?_
      rw [hPp]; ring
    have e : (∫ θ in B, Gf c θ) - ((D * I : ℝ) : ℂ)
        = (D : ℂ) * ((((p - 1) * I + p * I * X.trace : ℝ) : ℂ) + R) := by
      rw [hBint, hPp]
      push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0]
    have h1 : ‖(((p - 1) * I + p * I * X.trace : ℝ) : ℂ) + R‖
        ≤ (|p - 1| + d * δ * p + ((d : ℝ) ^ 2 * ε) ^ 2 * p) * I := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 : |(p - 1) * I + p * I * X.trace| ≤ |p - 1| * I + d * δ * p * I := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hI0]
        · rw [abs_mul, abs_of_nonneg (mul_nonneg hp0 hI0.le)]
          have := mul_le_mul_of_nonneg_left htrX (mul_nonneg hp0 hI0.le)
          linarith
      have e2 : (|p - 1| + d * δ * p + ((d : ℝ) ^ 2 * ε) ^ 2 * p) * I
          = (|p - 1| * I + d * δ * p * I) + ((d : ℝ) ^ 2 * ε) ^ 2 * p * I := by ring
      rw [e2]
      exact add_le_add h2 hRI
    refine (mul_le_mul_of_nonneg_left h1 hD0.le).trans_eq ?_
    ring
  have hfinal : |p - 1| + d * δ * p + ((d : ℝ) ^ 2 * ε) ^ 2 * p
      ≤ 4 * (d * δ) + NE * ρ ^ 4 + εt + 2 * ((d : ℝ) ^ 2 * ε) ^ 2 := by
    have h1 : d * δ * p ≤ d * δ * 2 := mul_le_mul_of_nonneg_left hp2 (by positivity)
    have h2 : ((d : ℝ) ^ 2 * ε) ^ 2 * p ≤ ((d : ℝ) ^ 2 * ε) ^ 2 * 2 := mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
    linarith
  rw [hsplit, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  have h1 := hmain.trans (mul_le_mul_of_nonneg_right hfinal (by positivity))
  have h2 : (NE * d * (2 * π)) ^ d * Real.exp (-(m * ρ ^ 2 / 16))
      ≤ (NE * d * (2 * π)) ^ d * Real.exp (-(m * ρ ^ 2 / 16)) * (D * I) :=
    le_mul_of_one_le_right (by positivity) hDI
  refine (add_le_add h1 (hout.trans h2)).trans_eq ?_
  ring

end central

end

end HamiltonDecompositions.Row
