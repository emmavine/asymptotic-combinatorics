module

public import LargeDegrees.ImportedStatement
public import LargeDegrees.Spectral.Fourier

@[expose] public section

/-!
# Localisation of the Fourier integral: definitions, modulus, mean field with the common phase
-/

namespace LargeDegrees.Imported

open Finset BoundedDegree BoundedDegree.Local MeasureTheory LargeDegrees.Spectral
open scoped Classical Real

noncomputable section

variable {N s : ℕ}

/-- `|1 - l + l e^{it}|`. -/
def psi (l t : ℝ) : ℝ := ‖((1 - l : ℝ) : ℂ) + (l : ℂ) * circ t‖

/-- `θ_u + θ_v`. -/
def esum (θ : Fin N → ℝ) (e : Sym2 (Fin N)) : ℝ :=
  e.lift ⟨fun u v => θ u + θ v, fun _ _ => add_comm _ _⟩

@[simp] lemma esum_mk (θ : Fin N → ℝ) (u v : Fin N) : esum θ s(u, v) = θ u + θ v := rfl

/-- The modulus of the integrand. -/
def fmod (H : SimpleGraph (Fin N)) (l : ℝ) (θ : Fin N → ℝ) : ℝ := ∏ e ∈ H.edgeFinset, psi l (esum θ e)

lemma psi_nonneg (l t : ℝ) : 0 ≤ psi l t := norm_nonneg _

lemma fmod_nonneg (H : SimpleGraph (Fin N)) (l : ℝ) (θ : Fin N → ℝ) : 0 ≤ fmod H l θ :=
  prod_nonneg fun _ _ => psi_nonneg _ _

lemma circ_re (t : ℝ) : (circ t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
lemma circ_im (t : ℝ) : (circ t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

lemma circ_add (a b : ℝ) : circ (a + b) = circ a * circ b := by
  unfold circ; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma psi_sq (l t : ℝ) : psi l t ^ 2 = 1 - 2 * (l * (1 - l)) * (1 - Real.cos t) := by
  rw [psi, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    circ_re, circ_im]
  linear_combination l ^ 2 * Real.sin_sq_add_cos_sq t

lemma psi_le_one {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (t : ℝ) : psi l t ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circ, Complex.norm_of_nonneg h0, Complex.norm_of_nonneg (by linarith)]
  linarith

lemma psi_le_exp {l : ℝ} (t : ℝ) : psi l t ≤ Real.exp (-(l * (1 - l) * (1 - Real.cos t))) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [psi_sq, ← Real.exp_nat_mul]
  have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * -(l * (1 - l) * (1 - Real.cos t)))
  push_cast at this ⊢
  linarith

/-- `ψ(t) ≥ |cos (t/2)|`. -/
lemma cos_le_psi (l t : ℝ) : |Real.cos (t / 2)| ≤ psi l t := by
  refine abs_le_of_sq_le_sq ?_ (psi_nonneg _ _)
  rw [psi_sq]
  have h := Real.cos_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  have h1 : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
  have h2 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  rw [h]; linarith

/-- Lower bound of a good factor. -/
lemma exp_le_psi {l t : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (ht : |t| ≤ 1) :
    Real.exp (-(l * (1 - l) * t ^ 2)) ≤ psi l t := by
  refine le_of_sq_le_sq ?_ (psi_nonneg _ _)
  set x := l * (1 - l) * t ^ 2 with hx
  have hL : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
  have hL0 : 0 ≤ l * (1 - l) := mul_nonneg h0 (by linarith)
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
  have hx0 : 0 ≤ x := mul_nonneg hL0 (sq_nonneg _)
  have hx1 : x ≤ 1 / 4 := by
    have := mul_le_mul hL ht2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  have h2 : 1 - x ≤ psi l t ^ 2 := by
    rw [psi_sq]
    have h3 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h4 := mul_le_mul_of_nonneg_left (show 1 - Real.cos t ≤ t ^ 2 / 2 by linarith) hL0
    rw [hx]; linarith
  refine le_trans ?_ h2
  rw [← Real.exp_nat_mul]
  have e : ((2 : ℕ) : ℝ) * -x = -(2 * x) := by push_cast; ring
  rw [e, Real.exp_neg]
  have h5 := Real.add_one_le_exp (2 * x)
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h6 : 1 ≤ (1 - x) * (2 * x + 1) := by nlinarith
  exact h6.trans (mul_le_mul_of_nonneg_left h5 (by linarith))

/-- Modulus bound of the whole product. -/
lemma fmod_le_exp (H : SimpleGraph (Fin N)) {l : ℝ} (θ : Fin N → ℝ) :
    fmod H l θ ≤ Real.exp (-(l * (1 - l) * ∑ e ∈ H.edgeFinset, (1 - Real.cos (esum θ e)))) := by
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => psi_nonneg _ _) fun _ _ => psi_le_exp _

lemma re_edgeW (θ : Fin N → ℝ) {e : Sym2 (Fin N)} (he : ¬e.IsDiag) :
    (edgeW (fun v => circ (θ v)) e).re = Real.cos (esum θ e) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeW_mk _ (by simpa using he), ← circ_add, circ_re, esum_mk]

/-- **Mean field with the common phase.** -/
lemma mean_field_phase (hN : 0 < N) {H : SimpleGraph (Fin N)} (hH : IsRegular H s) {r : ℝ} (hr : SpecBound H r)
    (θ : Fin N → ℝ) :
    ((s : ℝ) - r) / 2 * (N - ‖∑ v, circ (θ v)‖ ^ 2 / N) + s * (∑ v, Real.sin (θ v)) ^ 2 / N
      ≤ ∑ e ∈ H.edgeFinset, (1 - Real.cos (esum θ e)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set x : Fin N → ℝ := fun v => Real.cos (θ v) with hx
  set y : Fin N → ℝ := fun v => Real.sin (θ v) with hy
  set mx : ℝ := (∑ v, x v) / N with hmx
  set my : ℝ := (∑ v, y v) / N with hmy
  have dec : ∀ (z : Fin N → ℝ) (m : ℝ), m = (∑ v, z v) / N →
      quad H z = s * N * m ^ 2 + quad H (fun v => z v - m) ∧ ∑ v, (z v - m) = 0 ∧
      ∑ v, z v ^ 2 = N * m ^ 2 + ∑ v, (z v - m) ^ 2 := by
    intro z m hm
    have h0 : ∑ v, (z v - m) = 0 := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]; field_simp; ring
    have h1 := quad_split hH (fun v => z v - m) m h0
    have h2 : (fun v => m + (z v - m)) = z := by funext v; ring
    rw [h2] at h1
    refine ⟨h1, h0, ?_⟩
    have : ∀ v, z v ^ 2 = m ^ 2 + 2 * m * (z v - m) + (z v - m) ^ 2 := fun v => by ring
    simp only [this, sum_add_distrib, ← mul_sum, h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨qx, x0, sx⟩ := dec x mx hmx
  obtain ⟨qy, y0, sy⟩ := dec y my hmy
  have bx := (abs_le.1 (hr _ x0)).2
  have by' := (abs_le.1 (hr _ y0)).1
  have hsq : ∑ v, x v ^ 2 + ∑ v, y v ^ 2 = N := by
    rw [← sum_add_distrib]; simp [hx, hy, Real.cos_sq_add_sin_sq]
  have hE : (H.edgeFinset.card : ℝ) = N * s / 2 := by
    have : (2 : ℝ) * H.edgeFinset.card = N * s := by exact_mod_cast two_card_edges hH
    linarith
  have hsum : quad H x - quad H y = 2 * ∑ e ∈ H.edgeFinset, Real.cos (esum θ e) := by
    have h := congrArg Complex.re (sum_adj H fun v => circ (θ v))
    have h2 : (2 * ∑ e ∈ H.edgeFinset, edgeW (fun v => circ (θ v)) e).re
        = 2 * ∑ e ∈ H.edgeFinset, Real.cos (esum θ e) := by
      rw [Complex.mul_re, Complex.re_sum]
      norm_num
      refine sum_congr rfl fun e he => re_edgeW θ ?_
      exact H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
    rw [h2] at h
    rw [← h]
    simp only [quad, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, circ_re, circ_re, circ_im, circ_im, hx, hy]
    ring
  have hM : ‖∑ v, circ (θ v)‖ ^ 2 = (N : ℝ) ^ 2 * (mx ^ 2 + my ^ 2) := by
    have hre : (∑ v, circ (θ v)).re = N * mx := by
      rw [Complex.re_sum, hmx]; simp only [circ_re, hx]; field_simp
    have him : (∑ v, circ (θ v)).im = N * my := by
      rw [Complex.im_sum, hmy]; simp only [circ_im, hy]; field_simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have hy' : ∑ v, Real.sin (θ v) = N * my := by rw [hmy]; simp only [hy]; field_simp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hE, hM, hy']
  have key : quad H x - quad H y ≤ s * N * (mx ^ 2 - my ^ 2)
      + r * (N - N * mx ^ 2 - N * my ^ 2) := by
    have : ∑ v, (x v - mx) ^ 2 + ∑ v, (y v - my) ^ 2 = N - N * mx ^ 2 - N * my ^ 2 := by linarith
    rw [← this, qx, qy]; linarith
  have e1 : ((s : ℝ) - r) / 2 * (N - (N : ℝ) ^ 2 * (mx ^ 2 + my ^ 2) / N) + s * (N * my) ^ 2 / N
      = N * s / 2 - (s * N * (mx ^ 2 - my ^ 2) + r * (N - N * mx ^ 2 - N * my ^ 2)) / 2 := by
    field_simp; ring
  rw [e1]; linarith

end

end LargeDegrees.Imported
