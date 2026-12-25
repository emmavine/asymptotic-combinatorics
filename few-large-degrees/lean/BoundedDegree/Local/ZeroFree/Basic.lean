module

public import BoundedDegree.Local.CentralPlan
public import BoundedDegree.Local.Coefficients.Moments

@[expose] public section

/-!
# Lemma XIV.3 (bounds on the local measure) and the reality of `𝒲`
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory
open scoped Real Classical ComplexConjugate

noncomputable section

variable {N : ℕ}

/-- `|ξ| ≤ 4√a` on the unit circle. -/
lemma norm_xi_le {j a : ℕ} (hj : 4 * a ≤ j) (hj0 : 0 < j) (φ : ℝ) :
    ‖xi (a / j) j (circ φ)‖ ≤ 4 * Real.sqrt a := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hp0 : (0 : ℝ) ≤ a / j := by positivity
  have hp : (a : ℝ) / j ≤ 1 / 4 := by
    rw [div_le_iff₀ hj']
    have : (4 : ℝ) * a ≤ j := by exact_mod_cast hj
    linarith
  have hσ : Real.sqrt (j * (a / j) * (1 - a / j)) ≤ Real.sqrt a := by
    refine Real.sqrt_le_sqrt ?_
    have e : (j : ℝ) * (a / j) = a := by field_simp
    rw [e]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  have hd : 1 / 2 ≤ ‖denom (a / j) (circ φ)‖ := by
    unfold denom
    have h := norm_sub_norm_le ((1 - a / j : ℝ) : ℂ) (-(((a : ℝ) / j : ℝ) : ℂ) * circ φ)
    rw [norm_mul, norm_neg, norm_circ, mul_one, Complex.norm_of_nonneg hp0,
      Complex.norm_of_nonneg (by linarith), neg_mul, sub_neg_eq_add] at h
    linarith
  unfold xi
  rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
  have h2 : ‖circ φ - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_circ, norm_one]; norm_num
  have h3 : Real.sqrt (j * (a / j) * (1 - a / j)) * ‖circ φ - 1‖ ≤ Real.sqrt a * 2 :=
    mul_le_mul hσ h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  have h4 : 4 * Real.sqrt a * (1 / 2) ≤ 4 * Real.sqrt a * ‖denom (a / j) (circ φ)‖ :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

/-- `θ₀ ≥ 2^(-a) e^(-2a)`. -/
lemma theta_ge {j a : ℕ} (ha : 1 ≤ a) (hj : 4 * a ≤ j) :
    (1 / 2) ^ a * Real.exp (-(2 * a)) ≤ theta (a / j) j a := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  set p : ℝ := a / j with hp_def
  have hp0 : 0 < p := div_pos ha0 hj0
  have hp : p ≤ 1 / 4 := by
    rw [hp_def, div_le_iff₀ hj0]
    have : (4 : ℝ) * a ≤ j := by exact_mod_cast hj
    linarith
  have h1 : (1 / 2 : ℝ) ^ a ≤ j.choose a * p ^ a := by
    have hd : ((j : ℝ) / 2) ^ a ≤ (j.descFactorial a : ℝ) := by
      have h := Nat.pow_sub_le_descFactorial j a
      have h' : (((j + 1 - a : ℕ) : ℝ)) ^ a ≤ (j.descFactorial a : ℝ) := by exact_mod_cast h
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ a) h'
      rw [Nat.cast_sub (by omega)]
      have : (4 : ℝ) * a ≤ j := by exact_mod_cast hj
      push_cast; linarith
    have hf : (a.factorial : ℝ) ≤ (a : ℝ) ^ a := by exact_mod_cast Nat.factorial_le_pow a
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
    push_cast at hd
    have hf0 : (0 : ℝ) < a.factorial := by exact_mod_cast a.factorial_pos
    have h3 : ((j : ℝ) / 2) ^ a * p ^ a = (a : ℝ) ^ a * (1 / 2) ^ a := by
      rw [← mul_pow, ← mul_pow]; congr 1; rw [hp_def]; field_simp
    have h4 := mul_le_mul_of_nonneg_right hd (pow_nonneg hp0.le a)
    rw [h3] at h4
    have h5 := (mul_le_mul_of_nonneg_right hf (by positivity : (0 : ℝ) ≤ (1 / 2) ^ a)).trans h4
    rw [mul_assoc] at h5
    exact le_of_mul_le_mul_left h5 hf0
  have h2 : Real.exp (-(2 * a)) ≤ (1 - p) ^ (j - a) := by
    have hq : (0 : ℝ) < 1 - p := by linarith
    have h3 : Real.exp (-(2 * p)) ≤ 1 - p := by
      rw [Real.exp_neg]
      refine inv_le_of_inv_le₀ hq ?_
      refine le_trans ?_ (Real.add_one_le_exp (2 * p))
      rw [inv_eq_one_div, div_le_iff₀ hq]
      nlinarith
    have h4 : Real.exp (-(2 * a)) = Real.exp (-(2 * p)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; rw [hp_def]; field_simp
    rw [h4]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le h3 j).trans ?_
    exact pow_le_pow_of_le_one hq.le (by linarith) (Nat.sub_le _ _)
  unfold theta
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

lemma mom_zero {j a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * a < j) : mom j a 0 = 1 := by
  rw [mom_falling ha1 ha (Nat.zero_le _)]
  simp

/-- **XIV.3 (c)**: `ψ(x)` is close to `1` for small `x`, uniformly in `j` and `a ≤ Δ`. -/
lemma norm_psi_sub_one_le (Δ : ℕ) : ∃ cmax > (0 : ℝ), ∀ j a : ℕ, 1 ≤ a → a ≤ Δ → 4 * a ≤ j →
    ∀ x : ℂ, ‖x‖ ≤ cmax → ‖psi j a x - 1‖ ≤ 1 / 2 := by
  set T : ℝ := (1 / 2) ^ Δ * Real.exp (-(2 * Δ)) with hT
  have hT0 : 0 < T := by positivity
  set S : ℝ := 4 * Real.sqrt Δ + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨min (1 / S) (T / (4 * S)), lt_min (by positivity) (by positivity), ?_⟩
  intro j a ha haΔ hj x hx
  have hj0 : 0 < j := by omega
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hp2 : (a : ℝ) / j < 1 / 2 := by
    rw [div_lt_iff₀ hj']
    have : (4 : ℝ) * a ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) < a := by exact_mod_cast ha
    linarith
  have hθ : T ≤ theta (a / j) j a := by
    refine le_trans ?_ (theta_ge ha hj)
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) haΔ
    · refine Real.exp_le_exp.2 ?_
      have : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
      linarith
  have hθ0 : 0 < theta (a / j) j a := lt_of_lt_of_le hT0 hθ
  have cd := continuous_dens (j := j) (a := a) hp2
  have cX := continuous_xi (j := j) (a := a) hp2
  have i1 : Integrable (fun φ => dens (a / j) j a φ) arc := by
    unfold arc; exact cd.integrableOn_Ioc
  have i2 : Integrable (fun φ => dens (a / j) j a φ * exp (x * xi (a / j) j (circ φ))) arc := by
    unfold arc
    exact (cd.mul (Complex.continuous_exp.comp (continuous_const.mul cX))).integrableOn_Ioc
  have h0 : ∫ φ, dens (a / j) j a φ ∂arc = 1 := by
    have := mom_zero (j := j) (a := a) ha (by omega)
    unfold mom at this
    simpa using this
  have e : psi j a x - 1
      = ∫ φ, dens (a / j) j a φ * (exp (x * xi (a / j) j (circ φ)) - 1) ∂arc := by
    simp only [mul_sub, mul_one]
    rw [integral_sub i2 i1, h0, psi]
  have hd : ∀ φ, ‖dens (a / j) j a φ‖ ≤ 1 / (2 * π * T) := by
    intro φ
    unfold dens
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_inv, norm_circ, inv_one, one_pow, mul_one,
      Complex.norm_of_nonneg (by positivity)]
    refine div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) ?_) (by positivity)
      (mul_le_mul_of_nonneg_left hθ (by positivity))
    unfold denom
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_circ, mul_one, Complex.norm_of_nonneg (by linarith),
      Complex.norm_of_nonneg (by positivity)]
    linarith
  have hx1 : ‖x‖ * S ≤ 1 := by
    have := hx.trans (min_le_left _ _)
    rwa [le_div_iff₀ hS0] at this
  have hx2 : ‖x‖ * (4 * S) ≤ T := by
    have := hx.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hexp : ∀ φ, ‖exp (x * xi (a / j) j (circ φ)) - 1‖ ≤ 2 * (‖x‖ * S) := by
    intro φ
    have h1 : ‖x * xi (a / j) j (circ φ)‖ ≤ ‖x‖ * S := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_xi_le hj hj0 φ).trans ?_) (norm_nonneg _)
      have : Real.sqrt a ≤ Real.sqrt Δ := Real.sqrt_le_sqrt (by exact_mod_cast haΔ)
      linarith
    exact (Complex.norm_exp_sub_one_le (h1.trans hx1)).trans (by linarith)
  have hb : ‖psi j a x - 1‖ ≤ ∫ _ : ℝ, 1 / (2 * π * T) * (2 * (‖x‖ * S)) ∂arc := by
    rw [e]
    refine norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun φ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hd φ) (hexp φ) (norm_nonneg _) (by positivity)
  have hm : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  rw [integral_const, hm, smul_eq_mul] at hb
  refine hb.trans ?_
  have e2 : 2 * π * (1 / (2 * π * T) * (2 * (‖x‖ * S))) = 2 * (‖x‖ * S) / T := by
    have := Real.pi_ne_zero
    field_simp
  rw [e2, div_le_iff₀ hT0]
  linarith

/-! ## Reality -/

lemma conj_circ (φ : ℝ) : conj (circ φ) = circ (2 * π - φ) := by
  unfold circ
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have : ((2 * π - φ : ℝ) : ℂ) * I = (φ : ℂ) * -I + 2 * π * I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma measurePreserving_refl : MeasurePreserving (fun φ : ℝ => 2 * π - φ) arc arc := by
  have h := (volume : Measure ℝ).measurePreserving_sub_left (2 * π)
  have h' := h.restrict_preimage (s := Set.Ico 0 (2 * π)) measurableSet_Ico
  have e : (fun φ : ℝ => 2 * π - φ) ⁻¹' Set.Ico 0 (2 * π) = Set.Ioc 0 (2 * π) := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e, Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)))] at h'
  exact h'

lemma conj_dens (p : ℝ) (d h : ℕ) (φ : ℝ) : conj (dens p d h φ) = dens p d h (2 * π - φ) := by
  unfold dens denom
  simp only [map_div₀, map_mul, map_pow, map_add, map_inv₀, Complex.conj_ofReal, conj_circ]

lemma conj_xi (p : ℝ) (j : ℕ) (φ : ℝ) : conj (xi p j (circ φ)) = xi p j (circ (2 * π - φ)) := by
  unfold xi denom
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_ofReal, conj_circ]

/-- `𝒲(t, x)` is real for real `t` and `x`. -/
lemma Wc_im (G : SimpleGraph (Fin N)) (j a : ℕ) (t x : ℝ) : (Wc G j a t x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have hmp : MeasurePreserving (fun (φ : Fin N → ℝ) v => 2 * π - φ v)
      (Measure.pi fun _ => arc) (Measure.pi fun _ => arc) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_refl
  have hemb : MeasurableEmbedding (fun (φ : Fin N → ℝ) v => 2 * π - φ v) :=
    (MeasurableEquiv.piCongrRight fun _ : Fin N =>
      (MeasurableEquiv.subLeft (2 * π))).measurableEmbedding
  unfold Wc
  rw [← integral_conj, ← hmp.integral_comp hemb (Wf G j a t x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  unfold Wf edgeW
  simp only [map_mul, map_prod, Complex.conj_ofReal, conj_dens, ← Complex.exp_conj, map_sub,
    map_pow, map_sum, map_div₀, map_add, map_one, map_natCast, map_ofNat, apply_ite (starRingEnd ℂ),
    conj_xi]

end

end BoundedDegree.Local
