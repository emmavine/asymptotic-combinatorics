module

public import LargeDegrees.Spectral.MeanField

@[expose] public section

/-!
# The Fourier representation and the bound of the modulus

`Z_d(G) ≤ e^{N H/2} V`, `H = s log s - d log d - (s-d) log (s-d) = s h(d/s)`,
`V = (2π)^(-N) ∫ exp(-(K/2)(1 - |m|²))`, `K = κ N`, over the torus.
-/

namespace LargeDegrees.Spectral

open Finset BoundedDegree BoundedDegree.Local MeasureTheory
open scoped Classical Real

noncomputable section

variable {N s d : ℕ}

/-- The uniform measure (total mass `(2π)^N`) of the torus. -/
abbrev torus (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => arc

/-- The integrand of the Fourier representation. -/
def intg (G : SimpleGraph (Fin N)) (d : ℕ) (q : ℝ) (φ : Fin N → ℝ) : ℂ :=
  (∏ e ∈ G.edgeFinset, (1 + (q : ℂ) * edgeW (fun v => circ (φ v)) e)) * ∏ v, (circ (φ v))⁻¹ ^ d

lemma intg_eq (G : SimpleGraph (Fin N)) (d : ℕ) (q : ℝ) (φ : Fin N → ℝ) :
    intg G d q φ = ∑ K ∈ univ.filter (fun K : SimpleGraph (Fin N) => K ≤ G),
      (q : ℂ) ^ K.edgeFinset.card * ∏ v, (circ (φ v) ^ K.degree v * (circ (φ v))⁻¹ ^ d) := by
  rw [intg, prod_one_add_edges, sum_mul]
  refine sum_congr rfl fun K _ => ?_
  rw [prod_mul_distrib, prod_const, prod_edgeW, prod_mul_distrib, mul_assoc]

lemma integrable_term (K : SimpleGraph (Fin N)) (d : ℕ) (c : ℂ) : Integrable (fun φ : Fin N → ℝ =>
    c * ∏ v, (circ (φ v) ^ K.degree v * (circ (φ v))⁻¹ ^ d)) (torus N) := by
  refine Integrable.const_mul (Integrable.fintype_prod (f := fun v x =>
    circ x ^ K.degree v * (circ x)⁻¹ ^ d) fun v => ?_) _
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_circ.pow _).mul ((continuous_circ.inv₀ circ_ne_zero).pow _)).aestronglyMeasurable
  · simp [norm_circ]

/-- **Fourier representation.** -/
theorem fourier (G : SimpleGraph (Fin N)) (d : ℕ) (q : ℝ) :
    ∫ φ, intg G d q φ ∂torus N
      = ((2 * π : ℝ) : ℂ) ^ N * ∑ K ∈ factorsOf G d, (q : ℂ) ^ K.edgeFinset.card := by
  simp only [intg_eq]
  rw [integral_finsetSum _ fun K _ => integrable_term K d _]
  have hK : ∀ K : SimpleGraph (Fin N), ∫ φ : Fin N → ℝ,
      (q : ℂ) ^ K.edgeFinset.card * ∏ v, (circ (φ v) ^ K.degree v * (circ (φ v))⁻¹ ^ d) ∂torus N
        = if IsRegular K d then (q : ℂ) ^ K.edgeFinset.card * ((2 * π : ℝ) : ℂ) ^ N else 0 := by
    intro K
    rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun v x => circ x ^ K.degree v * (circ x)⁻¹ ^ d)]
    simp only [integral_character, isRegular_iff_degree]
    split_ifs with hd
    · rw [prod_congr rfl fun v _ => if_pos (hd v), prod_const, card_univ, Fintype.card_fin]
    · push Not at hd
      obtain ⟨v, hv⟩ := hd
      rw [prod_eq_zero (mem_univ v) (if_neg hv), mul_zero]
  simp only [hK]
  rw [← sum_filter, filter_filter, mul_sum]
  exact sum_congr rfl fun K _ => mul_comm _ _

/-- `s h(d/s)`. -/
def Hs (s d : ℕ) : ℝ := s * Real.log s - d * Real.log d - ((s - d : ℕ) : ℝ) * Real.log ((s - d : ℕ) : ℝ)

lemma norm_edge_le {t q : ℝ} (hq : 0 < q) (z : ℂ) (hz : ‖z‖ = 1) (ht : t = q / (1 + q) ^ 2) :
    ‖1 + (q : ℂ) * z‖ ≤ (1 + q) * Real.exp (-(t * (1 - z.re))) := by
  have h0 : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, hz]; ring
  have h1 : ‖1 + (q : ℂ) * z‖ ^ 2 = (1 + q) ^ 2 * (1 - 2 * (t * (1 - z.re))) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have h2 : (1 + q) ^ 2 * (1 - 2 * (t * (1 - z.re))) = (1 + q) ^ 2 - 2 * q * (1 - z.re) := by
      rw [ht]; field_simp
    rw [h2]
    nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * -(t * (1 - z.re)))
  push_cast at this ⊢
  linarith

/-- `V`: the normalised integral over the torus. -/
def Vt (N : ℕ) (k : ℝ) : ℝ :=
  ((2 * π) ^ N)⁻¹ * ∫ φ, Real.exp (-(k / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N))) ∂torus N

lemma continuous_Vt_int (k : ℝ) :
    Continuous fun φ : Fin N → ℝ => Real.exp (-(k / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N))) := by
  have h : Continuous fun φ : Fin N → ℝ => ∑ v, circ (φ v) :=
    continuous_finsetSum _ fun v _ => continuous_circ.comp (continuous_apply v)
  fun_prop

lemma norm_sum_circ_le (φ : Fin N → ℝ) : ‖∑ v, circ (φ v)‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_circ]

lemma defect_nonneg (hN : 0 < N) (φ : Fin N → ℝ) : 0 ≤ (N : ℝ) - ‖∑ v, circ (φ v)‖ ^ 2 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sub_nonneg, div_le_iff₀ hN', ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_circ_le φ) 2

lemma integrable_Vt (hN : 0 < N) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun φ : Fin N → ℝ => Real.exp (-(k / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N)))) (torus N) := by
  refine Integrable.of_bound (continuous_Vt_int k).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun φ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (by linarith) (defect_nonneg hN φ)

/-- The modulus of the integrand. -/
lemma norm_intg_le (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (hd1 : 1 ≤ d) (hds : d < s)
    {r : ℝ} (hr : SpecBound G r) (φ : Fin N → ℝ) :
    ‖intg G d ((d : ℝ) / (s - d : ℕ)) φ‖
      ≤ Real.exp (N * s / 2 * Real.log (s / (s - d : ℕ)))
        * Real.exp (-(kap s d r / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N))) := by
  obtain ⟨b, hb⟩ : ∃ b, s = d + b := ⟨s - d, by omega⟩
  have hbd : s - d = b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hs' : (s : ℝ) = d + b := by exact_mod_cast hb
  have hs0 : (0 : ℝ) < s := by rw [hs']; positivity
  rw [hbd]
  set q : ℝ := (d : ℝ) / b with hq
  have hq0 : 0 < q := by positivity
  have h1q : 1 + q = s / b := by rw [hq, hs']; field_simp; ring
  have hL : Lam s d = q / (1 + q) ^ 2 := by
    rw [h1q, Lam, hq, hs']; field_simp; ring
  have hL0 : 0 ≤ Lam s d := by rw [hL]; positivity
  have h1 : ‖intg G d q φ‖ = ∏ e ∈ G.edgeFinset, ‖1 + (q : ℂ) * edgeW (fun v => circ (φ v)) e‖ := by
    rw [intg, norm_mul, norm_prod, norm_prod]
    simp [norm_circ]
  have hE : (G.edgeFinset.card : ℝ) = N * s / 2 := by
    have : (2 : ℝ) * G.edgeFinset.card = N * s := by exact_mod_cast two_card_edges hG
    linarith
  rw [h1]
  calc _ ≤ ∏ e ∈ G.edgeFinset, ((1 + q) * Real.exp (-(Lam s d * (1 - (edgeW (fun v => circ (φ v)) e).re)))) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e he => norm_edge_le hq0 _ ?_ hL
        induction e using Sym2.ind with
        | _ u w =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          rw [edgeW_mk _ he.ne, norm_mul, norm_circ, norm_circ, one_mul]
    _ = Real.exp (N * s / 2 * Real.log (s / b))
          * Real.exp (-(Lam s d * ∑ e ∈ G.edgeFinset, (1 - (edgeW (fun v => circ (φ v)) e).re))) := by
        rw [prod_mul_distrib, prod_const, ← Real.exp_sum, sum_neg_distrib, ← mul_sum, ← hE, h1q,
          ← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
        have h2 := mul_le_mul_of_nonneg_left
          (mean_field hN hG hr (fun v => circ (φ v)) fun v => norm_circ _) hL0
        refine le_trans (le_of_eq ?_) h2
        rw [kap]; ring

/-- **`Z_d(G) ≤ e^{N H/2} V`.** -/
theorem Zf_le_Vt (hN : 0 < N) {G : SimpleGraph (Fin N)} (hG : IsRegular G s) (hd1 : 1 ≤ d) (hds : d < s)
    {r : ℝ} (hr : SpecBound G r) (hk : 0 ≤ kap s d r) :
    (Zf G d : ℝ) ≤ Real.exp (N * Hs s d / 2) * Vt N (kap s d r) := by
  have hb0 : (0 : ℝ) < (s - d : ℕ) := by exact_mod_cast (by omega : 0 < s - d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set q : ℝ := (d : ℝ) / (s - d : ℕ) with hq
  have hq0 : 0 < q := by positivity
  have h2π : (0 : ℝ) < (2 * π) ^ N := by positivity
  have h1 := fourier G d q
  have hcard : ∀ K ∈ factorsOf G d, q ^ K.edgeFinset.card = Real.exp (N * d / 2 * Real.log q) := by
    intro K hK
    have hE : (K.edgeFinset.card : ℝ) = N * d / 2 := by
      have : (2 : ℝ) * K.edgeFinset.card = N * d := by exact_mod_cast two_card_edges (mem_factorsOf.1 hK).2
      linarith
    rw [← hE, ← Real.log_pow, Real.exp_log (by positivity)]
  have h2 : ∑ K ∈ factorsOf G d, (q : ℂ) ^ K.edgeFinset.card
      = ((Zf G d * Real.exp (N * d / 2 * Real.log q) : ℝ) : ℂ) := by
    rw [Zf, ← nsmul_eq_mul, ← sum_const, Complex.ofReal_sum]
    exact sum_congr rfl fun K hK => by rw [← hcard K hK]; push_cast; rfl
  rw [h2] at h1
  have h3 : (2 * π) ^ N * (Zf G d * Real.exp (N * d / 2 * Real.log q)) = ‖∫ φ, intg G d q φ ∂torus N‖ := by
    rw [h1, norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)]
  have h4 : ‖∫ φ, intg G d q φ ∂torus N‖ ≤ ∫ φ, Real.exp (N * s / 2 * Real.log (s / (s - d : ℕ)))
        * Real.exp (-(kap s d r / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N))) ∂torus N :=
    norm_integral_le_of_norm_le ((integrable_Vt hN hk).const_mul _)
      (Filter.Eventually.of_forall fun φ => norm_intg_le hN hG hd1 hds hr φ)
  rw [← h3, integral_const_mul] at h4
  have h5 : ∫ φ, Real.exp (-(kap s d r / 2 * (N - ‖∑ v, circ (φ v)‖ ^ 2 / N))) ∂torus N
      = (2 * π) ^ N * Vt N (kap s d r) := by
    rw [Vt, ← mul_assoc, mul_inv_cancel₀ h2π.ne', one_mul]
  rw [h5] at h4
  have h6 : Real.exp (N * s / 2 * Real.log (s / (s - d : ℕ)))
      = Real.exp (N * Hs s d / 2) * Real.exp (N * d / 2 * Real.log q) := by
    rw [← Real.exp_add, hq, Real.log_div hs0.ne' hb0.ne', Real.log_div hd0.ne' hb0.ne', Hs]
    congr 1
    have : ((s - d : ℕ) : ℝ) = s - d := by rw [Nat.cast_sub hds.le]
    generalize Real.log ((s - d : ℕ) : ℝ) = lb
    rw [this]; ring
  rw [h6] at h4
  have h7 := Real.exp_pos (N * d / 2 * Real.log q)
  have h8 : ((2 * π) ^ N * Real.exp (N * d / 2 * Real.log q)) * (Zf G d : ℝ)
      ≤ ((2 * π) ^ N * Real.exp (N * d / 2 * Real.log q)) * (Real.exp (N * Hs s d / 2) * Vt N (kap s d r)) := by
    calc _ = (2 * π) ^ N * (Zf G d * Real.exp (N * d / 2 * Real.log q)) := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- `V ≤ 1`. -/
lemma Vt_le_one (hN : 0 < N) {k : ℝ} (hk : 0 ≤ k) : Vt N k ≤ 1 := by
  have h2π : (0 : ℝ) < (2 * π) ^ N := by positivity
  rw [Vt, inv_mul_le_iff₀ h2π, mul_one]
  have h1 := integral_mono (integrable_Vt hN hk) (integrable_const (μ := torus N) (1 : ℝ)) fun φ => by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by linarith) (defect_nonneg hN φ)
  refine h1.trans (le_of_eq ?_)
  have h2 : ∫ φ : Fin N → ℝ, ∏ _v : Fin N, (1 : ℝ) ∂torus N = _ := integral_fintype_prod_eq_pow (𝕜 := ℝ) (fun _ => 1)
  simp only [prod_const_one] at h2
  rw [h2, Fintype.card_fin]
  congr 1
  simp [arc, Measure.real, Real.volume_Ioc, Real.pi_pos.le]

end

end LargeDegrees.Spectral
