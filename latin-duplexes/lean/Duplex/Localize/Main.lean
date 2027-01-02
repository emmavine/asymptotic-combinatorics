module

public import Duplex.Localize.Tensor
public import Duplex.Localize.Sizes
public import Duplex.Localize.Value

@[expose] public section

/-!
# Localization of the coefficient

Up to an error `1 / m`, the normalized sum over diagonals is the sum of the sectors of the net of stationary points.
-/

namespace Duplex.Localize
open Finset Duplex.Words Duplex.Gains Duplex.Points Duplex.Scales NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Localization (bracket Factors)
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m K : ℕ} {μ : Triple m → ℝ} {g d c ζ r : ℝ} {S : Finset (Vect m)} {val : Vect m → ℝ}

lemma factorial_three (m : ℕ) : (3 * m).factorial ≤ 27 ^ m * m.factorial ^ 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (3 * (m + 1)).factorial = (3 * m + 3) * ((3 * m + 2) * ((3 * m + 1) * (3 * m).factorial)) := by
      rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    rw [e, Nat.factorial_succ]
    calc _ ≤ (3 * (m + 1)) * ((3 * (m + 1)) * ((3 * (m + 1)) * (27 ^ m * m.factorial ^ 3))) := by
          gcongr <;> omega
      _ = _ := by ring

lemma leftover_poly (K : ℕ) (S : Finset (Vect m)) : NearTransversals.Contour.Poly (leftover K S) := by
  unfold leftover
  exact test_poly.sub (NearTransversals.Contour.Poly.sum _ fun v _ => sectorTotal_poly K (point v))

lemma leftover_rescale (c : Fin 3 → ℂ) (K : ℕ) (S : Finset (Vect m)) (z : Point m) :
    leftover K S (rescale c z) = (∏ i, c i) ^ m * leftover K S z := by
  simp only [leftover, rescale_test, rescale_total, mul_sub, mul_sum]

lemma form_point (hm : 0 < m) (μ : Triple m → ℝ) (u : Vect m) : form (table μ) (point u) = Duplex.cubic μ u := by
  rw [form_scaled hm, scaled_point hm, NearTransversals.cubic, Duplex.cubic]
  exact sum_congr rfl fun v _ => by rw [probability_table hm]; rfl

lemma factor_poly (μ : Triple m → ℝ) : NearTransversals.Contour.Poly (factor μ) := by
  unfold factor form
  refine (NearTransversals.Contour.Poly.const _).mul (NearTransversals.Contour.Poly.div_const ?_ _)
  exact NearTransversals.Contour.Poly.sum _ fun x _ => NearTransversals.Contour.Poly.sum _ fun y _ =>
    NearTransversals.Contour.Poly.sum _ fun t _ => (((NearTransversals.Contour.Poly.const _).mul (.coord _)).mul (.coord _)).mul (.coord _)

section
variable (hm : 0 < m) (hS : Net (g / 100) ζ c μ S val) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d)
include hm hS h hg hg1 hd

/-- The data of the contour integral. -/
theorem factors (f : Fit g c ζ r m K) (hc : 0 < c) (hnear : ∀ u, Unit u → deficit u ≤ (g / 50) ^ 2 → 1 - ζ ≤ ‖Duplex.cubic μ u‖ →
    ∃ v ∈ S, ∃ z, Phases z ∧ gapSq z u v ≤ 8 / g * ζ) :
    Factors (quadratic (tensor d μ)) 3 (3 * m) (ζ / 3) (3 * √3 * √d) (cost m) (fun z => ∏ _t : Fin m, factor μ z)
      (fun z => ((3 * √3 : ℝ) : ℂ) ^ m * leftover K S z) (fun _ : Fin m => 3) (fun _ => factor μ) where
  deg_pos _ := by norm_num
  deg_le _ := le_rfl
  sum_deg := by simp [mul_comm]
  prod _ := rfl
  move _ := factor_transport hm hd h
  cap y := by
    have g2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
    have ζ1 : ζ ≤ 1 := f.ζ_le.trans (f.r_le.trans (by rw [div_le_one (by norm_num)]; linarith))
    have ζ0 := f.ζ_pos
    obtain ⟨z, hz, hyz⟩ := normalize_blocks hm (readVec y)
    have uz := unit_spread hm hz
    obtain ⟨b, b0, b1, hb, hP⟩ := cap_unit hm hS h hg hg1 f hc hnear uz
    rw [point_spread hm] at hP
    have hF : form (table μ) z = Duplex.cubic μ (spread z) := by rw [← form_point hm, point_spread hm]
    set t : ℝ := b ^ (1 / 3 : ℝ) with ht
    have t0 : 0 ≤ t := Real.rpow_nonneg b0 _
    have t3 : t ^ 3 = b := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul b0]; norm_num
    have t1 : t ≤ 1 := Real.rpow_le_one b0 b1 (by norm_num)
    set L := ‖∏ i, (lengths (readVec y) i : ℂ)‖ with hL
    have L1 : 3 * √3 * L ≤ ‖y‖ ^ 3 := by
      have h1 := product_lengths (readVec y)
      rw [write_read, tripartiteScale, ← hL] at h1
      rwa [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at h1
    have L0 : 0 ≤ L := norm_nonneg _
    have bern : 1 - ζ ≤ (1 - ζ / 3) ^ 3 := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(ζ / 3) by linarith) 3
      norm_num at this
      rw [sub_eq_add_neg 1 (ζ / 3)]; linarith
    refine ⟨t, t0, t1, fun _ => ?_, ?_⟩
    · rw [t3, factor, hyz, rescale_form, norm_mul, norm_mul, ← hL, hF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      calc _ = (b * ‖Duplex.cubic μ (spread z)‖) * (3 * √3 * L) := by ring
        _ ≤ (1 - ζ) * ‖y‖ ^ 3 := mul_le_mul hb L1 (by positivity) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right bern (by positivity)
    · rw [hyz, leftover_rescale, norm_mul, norm_mul, norm_pow, norm_pow, ← hL, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), pow_mul, mul_pow t, t3, mul_pow b]
      calc _ = (3 * √3 * L) ^ m * ‖leftover K S z‖ := by rw [mul_pow (3 * √3) L]; ring
        _ ≤ (‖y‖ ^ 3) ^ m * (cost m * b ^ m) := by gcongr
        _ = _ := by ring

/-- The remainder of the coefficient. -/
theorem leftover_pairing (f : Fit g c ζ r m K) (hc : 0 < c) (hnear : ∀ u, Unit u → deficit u ≤ (g / 50) ^ 2 →
    1 - ζ ≤ ‖Duplex.cubic μ u‖ → ∃ v ∈ S, ∃ z, Phases z ∧ gapSq z u v ≤ 8 / g * ζ) {ρ η α a : ℝ}
    (s : SteinerMatchings.Localization.Scale (ζ / 3) ρ η α a (3 * √3 * √d) 3 (3 * m)) :
    ‖pairing (partialForm (table μ) m) (leftover K S)‖ ≤ cost m * (1 - ζ / 3 / 4) ^ (3 * m) := by
  have card : Fintype.card (Coord m) ≤ 4 * (3 * m) := by simp [Fintype.card_prod]; omega
  have key := (factors hm hS h hg hg1 hd f hc hnear).localized (tensor_control hm hd h) s (cost_pos m).le card
    (NearTransversals.Contour.Poly.prod _ fun _ _ => factor_poly μ) ((NearTransversals.Contour.Poly.const _).mul (leftover_poly K S))
  refine le_trans ?_ key
  have sq : ((3 * √3 : ℝ) : ℂ) ^ m * ((3 * √3 : ℝ) : ℂ) ^ m = 27 ^ m := by
    rw [← mul_pow]; congr 1
    rw [← Complex.ofReal_mul, show (3 * √3 * (3 * √3) : ℝ) = 9 * (√3 * √3) by ring, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e : (fun z => original (fun z => ∏ _t : Fin m, factor μ z) (fun z => ((3 * √3 : ℝ) : ℂ) ^ m * leftover K S z) z) =
      fun z => (27 : ℂ) ^ m * original (partialForm (table μ) m) (leftover K S) z := by
    funext z
    simp only [original, factor, partialForm, prod_const, card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, map_mul,
      map_pow, Complex.conj_ofReal, mul_pow (((3 * √3 : ℝ) : ℂ))]
    rw [← sq]; ring
  have p : pairing (partialForm (table μ) m) (leftover K S) =
      (∫ z, original (partialForm (table μ) m) (leftover K S) z) / ((Real.pi : ℂ) ^ Fintype.card (Coord m) * (m.factorial : ℂ) ^ 3) := rfl
  rw [bracket, e, MeasureTheory.integral_const_mul, p]
  generalize ∫ z, original (partialForm (table μ) m) (leftover K S) z = I
  have f3 : (((3 * m).factorial : ℕ) : ℝ) ≤ 27 ^ m * (m.factorial : ℝ) ^ 3 := by exact_mod_cast factorial_three m
  have f0 : (0 : ℝ) < ((3 * m).factorial : ℕ) := by positivity
  rw [norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_ofNat]
  have P0 : 0 < ‖(Real.pi : ℂ)‖ ^ Fintype.card (Coord m) := by
    have : ‖(Real.pi : ℂ)‖ = Real.pi := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this]; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖I‖ * (‖(Real.pi : ℂ)‖ ^ Fintype.card (Coord m) * ((3 * m).factorial : ℕ)) ≤
        ‖I‖ * (‖(Real.pi : ℂ)‖ ^ Fintype.card (Coord m) * (27 ^ m * (m.factorial : ℝ) ^ 3)) := by gcongr
    _ = _ := by ring

end

/-- The pairing with what remains is the difference of the statement. -/
lemma pairing_leftover (hm : 0 < m) (μ : Triple m → ℝ) (K : ℕ) (S : Finset (Vect m)) :
    pairing (partialForm (table μ) m) (leftover K S) = (m : ℂ) ^ (3 * m) * Duplex.diagonals μ / (m.factorial : ℂ) ^ 2 -
      ∑ u ∈ S, pairing (partialForm (table μ) m) (sectorTotal K (point u)) := by
  have pf : NearTransversals.Contour.Poly (partialForm (table μ) m) := by
    unfold partialForm
    exact ((form_poly _).pow _).mul (freeForm_poly.pow _)
  have h1 := pairing_sum_right (univ : Finset (Option S)) (fun o z => o.elim (leftover K S z) fun v => sectorTotal K (point v.1) z) pf
    (fun o _ => by cases o with
      | none => exact leftover_poly K S
      | some v => exact sectorTotal_poly K _)
  have h2 : (fun z => ∑ o : Option S, o.elim (leftover K S z) fun v => sectorTotal K (point v.1) z) = test := by
    funext z
    rw [Fintype.sum_option]
    simp only [Option.elim, leftover]
    rw [sum_coe_sort S fun v => sectorTotal K (point v) z]; ring
  rw [h2, pairing_diagonals hm, Fintype.sum_option] at h1
  have h3 := sum_coe_sort S fun v => pairing (partialForm (table μ) m) (sectorTotal K (point v))
  rw [h1, ← h3]
  simp only [Option.elim]
  exact (add_sub_cancel_right _ _).symm

/-- **Localization.** -/
theorem localTarget : LocalTarget := by
  intro g η hg hg1 hη hη1 c hc
  have hκ : 600 * η ≤ 1 / 400 := by linarith
  obtain ⟨m₁, h₁⟩ := net_strong g (1 / 400) hg hg1 (by norm_num) η hη hκ
  obtain ⟨m₂, h₂⟩ := exists_fit hg hg1 (show 0 < gapConst g by unfold gapConst; positivity)
  obtain ⟨m₃, h₃⟩ := exists_scale
  obtain ⟨m₄, h₄⟩ := exists_final
  refine ⟨max (max m₁ m₂) (max (max m₃ m₄) 1), fun m hm d μ hd hdm hr S val hS => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hm
  obtain ⟨hS', hnear⟩ := h₁ m a1 d μ hd hdm hr c hc S val hS
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast a5
  have s3 : 1 ≤ 3 * √3 := by have : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num); linarith
  have s3' : 3 * √3 ≤ 6 := by have : √3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num); linarith
  have d1 : 1 ≤ √d := Real.one_le_sqrt.mpr hd
  have d2 : √d ≤ m ^ᵣ (1 / 10 ^ 7) := by
    refine (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : √d ≤ d).trans (hdm.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le m1 (by linarith)
  obtain ⟨ρ, η', α, a, s⟩ := h₃ m a3 (3 * √3 * √d) (one_le_mul_of_one_le_of_one_le s3 d1)
    (mul_le_mul s3' d2 (by positivity) (by norm_num))
  rw [← pairing_leftover a5]
  exact (leftover_pairing a5 hS' hr hg hg1 hd (h₂ m a2) (by unfold gapConst; positivity) hnear s).trans (h₄ m a4)

end

end Duplex.Localize
