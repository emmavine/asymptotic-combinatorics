module

public import BoundedDegree.Local.Core.Price.Plan
public import BoundedDegree.Local.Core.Price.Shift.Bounds
public import BoundedDegree.Local.Core.Price.Shift.Inv
public import BoundedDegree.Local.Core.Price.Shift.Gauss

@[expose] public section

/-!
# The representation of `Hc` through `Ξ`
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open BoundedDegree.Local.Core.Price
open BoundedDegree.Local.Boundary (GC)
open Finset Complex MeasureTheory Filter Matrix
open scoped Real Topology Classical

noncomputable section

variable {N : ℕ}

/-! ## The constants -/

def cD (Δ : ℕ) : ℝ := KZones.PS Δ / (2 * π) * Real.exp (R0 Δ) * 2
def cR (Δ : ℕ) : ℝ := R0 Δ + cD Δ * R0 Δ * (2 * π)
def cW (Δ : ℕ) : ℝ := cD Δ * cR Δ ^ 2 * (2 * π) + 1
def cK (Δ : ℕ) : ℝ := 1 / (8 * (cW Δ + cR Δ ^ 2 + 1))
def cM (Δ : ℕ) : ℝ := cD Δ * (2 * π) * (Real.exp 1 * 2)

lemma PS0 (Δ : ℕ) : 0 ≤ KZones.PS Δ := le_trans zero_le_one (KZones.one_le_PS Δ)
lemma cD0 (Δ : ℕ) : 0 ≤ cD Δ := by have := PS0 Δ; unfold cD; positivity
lemma cR0 (Δ : ℕ) : 0 ≤ cR Δ := by have := cD0 Δ; have := R0_nonneg Δ; unfold cR; positivity
lemma cW1 (Δ : ℕ) : 1 ≤ cW Δ := by
  have := cD0 Δ
  have : 0 ≤ cD Δ * cR Δ ^ 2 * (2 * π) := by positivity
  unfold cW; linarith
lemma cK0 (Δ : ℕ) : 0 < cK Δ := by
  have := cW1 Δ
  unfold cK
  have := sq_nonneg (cR Δ)
  exact div_pos one_pos (by linarith)
lemma cM0 (Δ : ℕ) : 0 ≤ cM Δ := by have := cD0 Δ; unfold cM; positivity

lemma gauss_moments_ : ∫ z, (z:ℂ) ∂γ = 0 ∧ ∫ z, (z:ℂ) ^ 2 ∂γ = 1 := by
  have m1 : ∫ z, z ∂γ = 0 := ProbabilityTheory.integral_id_gaussianReal
  have m2 : ∫ z, z ^ 2 ∂γ = 1 := by
    have v := ProbabilityTheory.variance_of_integral_eq_zero (X := fun z : ℝ => z) (μ := γ)
      measurable_id.aemeasurable m1
    rw [← v, ProbabilityTheory.variance_fun_id_gaussianReal]
    simp
  constructor
  · rw [integral_complex_ofReal, m1, Complex.ofReal_zero]
  · simp only [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, m2, Complex.ofReal_one]

/-! ## The centred sites -/

section
variable (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (d : Fin N → ℝ → ℂ)

def et (v : Fin N) (φ : ℝ) : ℂ := obs S j a v φ - mV S j a x d v
def Vv (v : Fin N) : ℂ := ∫ φ, site S j a x d v φ * et S j a x d v φ ^ 2 ∂arc
def sg (v : Fin N) : ℂ := Vv S j a x d v ^ (((2:ℕ) : ℂ)⁻¹)
def rh (v : Fin N) (s : ℝ × ℝ) : ℂ := site S j a x d v s.1
def ze (v : Fin N) (s : ℝ × ℝ) : ℂ := et S j a x d v s.1 + I * sg S j a x d v * s.2

def Fm (t : ℂ) : Fam2 N where
  ρ := rh S j a x d
  ζ := ze S j a x d
  G := GC G S
  R := fun e s => Rf (GC G S) j a t e (fun v => (s v).1)

/-- The integrand of `Hc` at `h = 0`. -/
def Wt (t : ℂ) (φ : Fin N → ℝ) : ℂ :=
  (∏ v, site S j a x d v (φ v))
    * cexp (t / 2 * (∑ u, ∑ v, (BC G S j u v : ℂ) * et S j a x d u (φ u) * et S j a x d v (φ v)))
    * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ)

lemma Hc_eq (t : ℂ) (h : Fin N → ℂ) : Hc G S j a x d t h
    = ∫ φ, Wt G S j a x d t φ * cexp (∑ v, h v * et S j a x d v (φ v)) ∂(Measure.pi fun _ => arc) := by
  unfold Hc Wt et
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only
  rw [Complex.exp_add]
  ring

end

/-! ## Properties of the sites -/

section
variable {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a Δ : ℕ} (b : Price.Base Δ G S j a)
  {x : ℝ} (x1 : |x| ≤ 1) (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2)
  {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)
include b x1 hx hd

lemma cont_site (v : Fin N) : Continuous (site S j a x d v) := by
  unfold site
  exact ((b.dcont hd v).mul (continuous_const.mul (b.ocont v)).cexp).div_const _

lemma cont_et (v : Fin N) : Continuous (et S j a x d v) := by
  unfold et; exact (b.ocont v).sub continuous_const

lemma site_le (v : Fin N) (φ : ℝ) : ‖site S j a x d v φ‖ ≤ cD Δ := by
  have h1 := b.psi_ge x1 hx hd v
  have h2 := b.dnorm hd v φ
  have h3 : ‖cexp (x * obs S j a v φ)‖ ≤ Real.exp (R0 Δ) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) x1).trans (b.ole v φ)
  have P0 := PS0 Δ
  unfold site cD
  rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
  refine (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ KZones.PS Δ / (2 * π) * Real.exp (R0 Δ) * 2 by positivity)
  refine le_trans (le_of_eq (by ring)) this

lemma site_one (v : Fin N) : ∫ φ, site S j a x d v φ ∂arc = 1 := by
  unfold site
  rw [integral_div]
  exact div_self (b.psi_ne x1 hx hd v)

lemma mV_le (v : Fin N) : ‖mV S j a x d v‖ ≤ cD Δ * R0 Δ * (2 * π) := by
  refine b.bnd x1 _ _ fun φ => ?_
  rw [norm_mul]
  exact mul_le_mul (site_le b x1 hx hd v φ) (b.ole v φ) (norm_nonneg _) (cD0 Δ)

lemma et_le (v : Fin N) (φ : ℝ) : ‖et S j a x d v φ‖ ≤ cR Δ :=
  (norm_sub_le _ _).trans (add_le_add (b.ole v φ) (mV_le b x1 hx hd v))

lemma Vv_le (v : Fin N) : ‖Vv S j a x d v‖ ≤ cW Δ := by
  have h : ‖Vv S j a x d v‖ ≤ cD Δ * cR Δ ^ 2 * (2 * π) := by
    refine b.bnd x1 _ _ fun φ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (site_le b x1 hx hd v φ)
      (pow_le_pow_left₀ (norm_nonneg _) (et_le b x1 hx hd v φ) 2) (sq_nonneg _) (cD0 Δ)
  exact h.trans (le_add_of_nonneg_right zero_le_one)

omit b x1 hx hd in
lemma sg_sq (v : Fin N) : sg S j a x d v ^ 2 = Vv S j a x d v :=
  Complex.cpow_nat_inv_pow _ two_ne_zero

lemma sg_le (v : Fin N) : ‖sg S j a x d v‖ ^ 2 ≤ cW Δ := by
  rw [← norm_pow, sg_sq]
  exact Vv_le b x1 hx hd v

lemma site_eta (v : Fin N) : ∫ φ, site S j a x d v φ * et S j a x d v φ ∂arc = 0 := by
  have cs := cont_site b x1 hx hd v
  have e : ∀ φ, site S j a x d v φ * et S j a x d v φ
      = site S j a x d v φ * obs S j a v φ - site S j a x d v φ * mV S j a x d v := fun φ => by
    unfold et; ring
  simp only [e]
  rw [integral_sub (b.int (fun φ => site S j a x d v φ * obs S j a v φ) (cs.mul (b.ocont v)))
    (b.int (fun φ => site S j a x d v φ * mV S j a x d v) (cs.mul continuous_const)),
    integral_mul_const, site_one b x1 hx hd, one_mul]
  exact sub_self _

lemma cont_ze (v : Fin N) : Continuous (ze S j a x d v) := by
  unfold ze
  exact ((cont_et b x1 hx hd v).comp continuous_fst).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))

omit b x1 hx hd in
lemma int_snd (f g : ℝ → ℂ) (hf : Integrable f arc) (hg : Integrable g γ) :
    ∫ s, f s.1 * g s.2 ∂mu = (∫ φ, f φ ∂arc) * ∫ z, g z ∂γ := by
  haveI : SFinite arc := by unfold arc; infer_instance
  exact integral_prod_mul f g

lemma base_site (v : Fin N) : Shift.Base (rh S j a x d v) (ze S j a x d v) (cK Δ) (cM Δ) := by
  haveI : IsFiniteMeasure arc := by unfold arc; infer_instance
  have κ0 := cK0 Δ
  have W1 := cW1 Δ
  have R00 := cR0 Δ
  have D00 := cD0 Δ
  have cr : Continuous (rh S j a x d v) := (cont_site b x1 hx hd v).comp continuous_fst
  have cz := cont_ze b x1 hx hd v
  have k1 : 2 * cK Δ * cR Δ ^ 2 ≤ 1 := by
    unfold cK
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by have := sq_nonneg (cR Δ); linarith)]
    have := sq_nonneg (cR Δ)
    linarith
  have k2 : 2 * cK Δ * cW Δ ≤ 1 / 4 := by
    unfold cK
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by have := sq_nonneg (cR Δ); linarith)]
    have := sq_nonneg (cR Δ)
    linarith
  have pt : ∀ s : ℝ × ℝ, ‖rh S j a x d v s‖ * Real.exp (cK Δ * ‖ze S j a x d v s‖ ^ 2)
      ≤ (cD Δ * Real.exp 1) * Real.exp ((1 / 4) * s.2 ^ 2) := by
    intro s
    have n : ‖ze S j a x d v s‖ ^ 2 ≤ 2 * cR Δ ^ 2 + 2 * cW Δ * s.2 ^ 2 := by
      have h1 : ‖ze S j a x d v s‖ ≤ cR Δ + ‖sg S j a x d v‖ * |s.2| := by
        unfold ze
        refine (norm_add_le _ _).trans (add_le_add (et_le b x1 hx hd v _) (le_of_eq ?_))
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖sg S j a x d v‖ * |s.2|) ^ 2 ≤ cW Δ * s.2 ^ 2 := by
        rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right (sg_le b x1 hx hd v) (sq_nonneg _)
      nlinarith [sq_nonneg (cR Δ - ‖sg S j a x d v‖ * |s.2|)]
    have e : cK Δ * ‖ze S j a x d v s‖ ^ 2 ≤ 1 + (1 / 4) * s.2 ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left n κ0.le
      have h2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg s.2)
      linear_combination h1 + k1 + h2
    have := Real.exp_le_exp.2 e
    rw [Real.exp_add] at this
    refine (mul_le_mul (site_le b x1 hx hd v s.1) this (Real.exp_pos _).le D00).trans
      (le_of_eq (by ring))
  have ig := (int_exp_sq (c := 1 / 4) le_rfl)
  have idom : Integrable (fun s : ℝ × ℝ => (cD Δ * Real.exp 1) * Real.exp ((1 / 4) * s.2 ^ 2)) mu :=
    (ig.1.comp_snd arc).const_mul _
  have i1 : Integrable (fun s => ‖rh S j a x d v s‖ * Real.exp (cK Δ * ‖ze S j a x d v s‖ ^ 2)) mu := by
    refine idom.mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact (cr.norm.mul (Real.continuous_exp.comp
        (continuous_const.mul (cz.norm.pow 2)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact pt s
  refine { cρ := cr, cζ := cz, int := i1, le := ?_, one := ?_, κ0 := κ0 }
  · refine (integral_mono i1 idom pt).trans ?_
    rw [integral_const_mul]
    have e : ∫ s, Real.exp ((1 / 4) * s.2 ^ 2) ∂mu = (2 * π) * ∫ y, Real.exp ((1 / 4) * y ^ 2) ∂γ := by
      unfold mu
      rw [integral_fun_snd (fun y => Real.exp ((1 / 4) * y ^ 2)), KZones.arc_univ, smul_eq_mul]
    rw [e]
    unfold cM
    have := mul_le_mul_of_nonneg_left ig.2
      (show 0 ≤ cD Δ * Real.exp 1 * (2 * π) by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  · have i := int_snd (site S j a x d v) (fun _ => 1) (b.int _ (cont_site b x1 hx hd v))
      (integrable_const _)
    simp only [mul_one, integral_const, probReal_univ, one_smul] at i
    exact i.trans (site_one b x1 hx hd v)

/-- The first two moments vanish. -/
lemma mom12 (v : Fin N) : Fs (rh S j a x d v) (ze S j a x d v) 1 0 = 0
    ∧ Fs (rh S j a x d v) (ze S j a x d v) 2 0 = 0 := by
  haveI : IsFiniteMeasure arc := by unfold arc; infer_instance
  have cs := cont_site b x1 hx hd v
  have ce := cont_et b x1 hx hd v
  obtain ⟨g1, g2⟩ := gauss_moments_
  obtain ⟨z1, z2⟩ := int_z
  set σ := sg S j a x d v with hσ
  set f0 := site S j a x d v with hf0
  set f1 := fun φ => site S j a x d v φ * et S j a x d v φ with hf1
  set f2 := fun φ => site S j a x d v φ * et S j a x d v φ ^ 2 with hf2
  have i0 : Integrable f0 arc := b.int _ cs
  have i1 : Integrable f1 arc := b.int _ (cs.mul ce)
  have i2 : Integrable f2 arc := b.int _ (cs.mul (ce.pow 2))
  have v0 : ∫ φ, f0 φ ∂arc = 1 := site_one b x1 hx hd v
  have v1 : ∫ φ, f1 φ ∂arc = 0 := site_eta b x1 hx hd v
  have v2 : ∫ φ, f2 φ ∂arc = σ ^ 2 := by rw [hσ, sg_sq]; rfl
  have one : Integrable (fun _ : ℝ => (1:ℂ)) γ := integrable_const _
  have o1 : ∫ _ : ℝ, (1:ℂ) ∂γ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have P : ∀ (f g : ℝ → ℂ), Integrable f arc → Integrable g γ →
      Integrable (fun s : ℝ × ℝ => f s.1 * g s.2) mu := fun f g hf hg => hf.mul_prod hg
  unfold Fs
  constructor
  · have e : ∀ s : ℝ × ℝ, rh S j a x d v s * (ze S j a x d v s ^ 1 * cexp (ze S j a x d v s * 0))
        = f1 s.1 * 1 + (I * σ) * (f0 s.1 * (s.2 : ℂ)) := fun s => by
      simp only [rh, ze, hf0, hf1, hσ, mul_zero, Complex.exp_zero, pow_one]; ring
    simp only [e]
    rw [integral_add (P f1 _ i1 one) ((P f0 _ i0 z1).const_mul _), integral_const_mul,
      int_snd f1 _ i1 one, int_snd f0 _ i0 z1, v1, v0, g1]
    ring
  · have e : ∀ s : ℝ × ℝ, rh S j a x d v s * (ze S j a x d v s ^ 2 * cexp (ze S j a x d v s * 0))
        = f2 s.1 * 1 + (2 * I * σ) * (f1 s.1 * (s.2 : ℂ)) + (-(σ ^ 2)) * (f0 s.1 * (s.2 : ℂ) ^ 2) :=
      fun s => by
        simp only [rh, ze, hf0, hf1, hf2, hσ, mul_zero, Complex.exp_zero]
        linear_combination (site S j a x d v s.1 * sg S j a x d v ^ 2 * (s.2:ℂ) ^ 2) * Complex.I_sq
    simp only [e]
    have p1 := P f2 _ i2 one
    have p2 := (P f1 _ i1 z1).const_mul (2 * I * σ)
    have p3 := (P f0 _ i0 z2).const_mul (-(σ ^ 2))
    rw [integral_add, integral_add p1 p2, integral_const_mul, integral_const_mul,
      int_snd f2 _ i2 one, int_snd f1 _ i1 z1, int_snd f0 _ i0 z2, v2, v1, v0, g2, o1]
    · ring
    · exact p1.add p2
    · exact p3

end

end

end BoundedDegree.Local.Core.Shift
