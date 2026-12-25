module

public import BoundedDegree.Local.Core.Price.Log.Small
public import BoundedDegree.Local.Core.Price.Log.Site

@[expose] public section

/-!
# Gaussian representation and base bounds, one site measure per vertex
-/

namespace BoundedDegree.Local.Core.PLog

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local Filter Matrix
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds mem_E' P1 C1 K0 C2 C3 kap P1_pos C1_ge K0_ge C2_nonneg C3_pos kap_pos FF FF_eq FF_int norm_FF_le prod_Bv_le Bv Bv_nonneg Mf Mf_le Mf_meas represent base_le single_le Dt small_wz
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} {Δ : ℕ}

lemma Site.cont_zet (h : Site Δ) : Continuous fun s : ℝ × ℝ => h.zet s.1 s.2 := by
  have := h.cη.comp (continuous_fst (X := ℝ) (Y := ℝ))
  unfold Site.zet
  exact this.add (by fun_prop)

lemma Site.int_dom (h : Site Δ) :
    Integrable (fun s : ℝ × ℝ => ‖h.ρ s.1‖ * Real.exp (kap Δ * ‖h.zet s.1 s.2‖ ^ 2)) (arc.prod γ) := by
  have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
  have K00 : 0 ≤ K0 Δ := le_trans zero_le_one (K0_ge Δ)
  have cz := h.cont_zet
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have i8 := (int_exp_sq (c := 1 / 4) le_rfl).1
  have g := (integrable_const (P1 Δ / (2 * π) * Real.exp (kap Δ * (2 * C1 Δ ^ 2))) (μ := arc)).mul_prod i8
  refine g.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun s => ?_)
  · exact (h.cρ.comp continuous_fst).norm.mul
      (Real.continuous_exp.comp (continuous_const.mul (cz.norm.pow 2)))
  rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
  refine mul_le_mul (h.ρle _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (div_nonneg (P1_pos Δ).le (by positivity))
  have z := h.zet_le s.1 s.2
  have z2 := pow_le_pow_left₀ (norm_nonneg _) z 2
  have z3 : ‖h.zet s.1 s.2‖ ^ 2 ≤ 2 * C1 Δ ^ 2 + 2 * K0 Δ ^ 2 * s.2 ^ 2 := by
    nlinarith [sq_nonneg (C1 Δ - K0 Δ * |s.2|), sq_abs s.2]
  have k0 := (kap_pos Δ).le
  have k8 : kap Δ * (2 * K0 Δ ^ 2) ≤ 1 / 4 := by
    unfold kap
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (K0 Δ)]
  have := mul_le_mul_of_nonneg_left z3 k0
  have := mul_le_mul_of_nonneg_right k8 (sq_nonneg s.2)
  nlinarith

lemma Site.one_prod (h : Site Δ) : ∫ s : ℝ × ℝ, h.ρ s.1 ∂(arc.prod γ) = 1 := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have e := integral_fun_fst (μ := arc) (ν := γ) h.ρ
  rw [e, h.one]
  simp

lemma Site.meas_ff (h : Site Δ) (n : ℕ) : StronglyMeasurable fun w => h.ff n w := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  refine StronglyMeasurable.integral_prod_right (f := fun w φ => h.ρ φ * h.kk n w φ) ?_
  have c1 : StronglyMeasurable fun p : ℂ × ℝ => h.kk n p.1 p.2 := by
    refine StronglyMeasurable.integral_prod_right (f := fun (p : ℂ × ℝ) z =>
      h.zet p.2 z ^ n * cexp (h.zet p.2 z * p.1)) (Continuous.stronglyMeasurable ?_)
    have := h.cη
    unfold Site.zet Function.uncurry
    fun_prop
  exact (h.cρ.comp continuous_snd).stronglyMeasurable.mul c1


variable (σ : Fin N → Site Δ)

/-- The joint integrand after the Gaussian representation. -/
def FF (σ : Fin N → Site Δ) (X : Finset (Fin N)) (n : Fin N → ℕ) (δ : ℝ) (Q : Fin N → Fin N → ℂ)
    (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) : ℂ :=
  (∏ v, (σ v).hv (n v) (wr X δ Q y v) (s v)) * M s

lemma FF_eq (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ) (Q : Fin N → Fin N → ℂ)
    (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) :
    FF σ X n δ Q M y s = (∏ v, (σ v).ρ (s v).1) * (∏ v ∈ X, (σ v).zet (s v).1 (s v).2 ^ n v)
      * cexp (∑ v, (σ v).zet (s v).1 (s v).2 * wr X δ Q y v) * M s := by
  have e : ∏ v ∈ X, (σ v).zet (s v).1 (s v).2 ^ n v = ∏ v, (σ v).zet (s v).1 (s v).2 ^ n v :=
    prod_subset (subset_univ X) fun v _ hv' => by rw [n0 v hv', pow_zero]
  rw [e, Complex.exp_sum]
  simp only [FF, Site.hv, prod_mul_distrib]
  ring

set_option maxHeartbeats 2000000 in
lemma FF_int (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) {δ : ℝ}
    (δ0 : 0 < δ) (δk : 9 * δ ≤ 2 * kap Δ) {Q : Fin N → Fin N → ℂ} (hQ : Op δ Q)
    (M : (Fin N → ℝ × ℝ) → ℂ) (mM : Measurable M) {C : ℝ} (hC : ∀ s, ‖M s‖ ≤ C) :
    Integrable (Function.uncurry fun s y => FF σ X n δ Q M y s)
      ((Measure.pi fun _ : Fin N => arc.prod γ).prod (πy N)) := by
  have kp := kap_pos Δ
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  set dom : (Fin N → ℝ × ℝ) → ℝ := fun s =>
    ∏ v, ‖(σ v).ρ (s v).1‖ * Real.exp (kap Δ * ‖(σ v).zet (s v).1 (s v).2‖ ^ 2) with hdom
  have idom : Integrable dom (Measure.pi fun _ => arc.prod γ) := by
    have : IsFiniteMeasure arc := by unfold arc; infer_instance
    have key := Integrable.fintype_prod (ι := Fin N) (μ := fun _ => arc.prod γ)
      (f := fun v (s : ℝ × ℝ) => ‖(σ v).ρ s.1‖ * Real.exp (kap Δ * ‖(σ v).zet s.1 s.2‖ ^ 2))
      (fun v => (σ v).int_dom)
    exact key
  set Cn : ℝ := ∏ v ∈ X, ((n v).factorial * Real.exp (1 / (2 * kap Δ)) : ℝ) with hCn
  have Cn0 : 0 ≤ Cn := prod_nonneg fun _ _ => by positivity
  refine ((idom.const_mul (Cn * C)).mul_prod (int_exp_sq_pi X).1).mono' ?_ (Eventually.of_forall ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have mp : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) => p.1 v :=
      fun v => (measurable_pi_apply v).comp measurable_fst
    have mz : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        (σ v).zet (p.1 v).1 (p.1 v).2 := fun v =>
      Measurable.comp (g := fun s : ℝ × ℝ => (σ v).zet s.1 s.2) (σ v).cont_zet.measurable (mp v)
    have mr : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        (σ v).ρ (p.1 v).1 := fun v =>
      Measurable.comp (g := (σ v).ρ) (σ v).cρ.measurable (measurable_fst.comp (mp v))
    have mw : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        wr X δ Q p.2 v := fun v =>
      Measurable.comp (g := fun y => wr X δ Q y v) (continuous_wr X δ Q v).measurable measurable_snd
    have mM' : Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) => M p.1 :=
      Measurable.comp (g := M) mM measurable_fst
    exact Measurable.mul (Finset.measurable_prod _ fun v _ =>
      (mr v).mul (((mz v).pow_const (n v)).mul
        (Complex.measurable_exp.comp ((mz v).mul (mw v))))) mM'
  · rintro ⟨s, y⟩
    simp only [Function.uncurry]
    rw [FF_eq σ X n n0]
    set z : Fin N → ℂ := fun v => (σ v).zet (s v).1 (s v).2 with hz
    set w : Fin N → ℂ := fun v => wr X δ Q y v with hw
    set S2 := ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4 with hS2
    have h1 : ‖∏ v ∈ X, z v ^ n v‖ ≤ Cn * ∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2) := by
      have : ‖∏ v ∈ X, z v ^ n v‖ ≤ Cn * ∏ v ∈ X, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2) := by
        rw [norm_prod, hCn, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
        rw [norm_pow]
        exact pow_le_exp_sq kp _ _ (norm_nonneg _)
      refine this.trans (mul_le_mul_of_nonneg_left ?_ Cn0)
      rw [← Real.exp_sum, ← Real.exp_sum]
      exact Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    have h2 : ‖cexp (∑ v, z v * w v)‖ ≤ (∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2)) * Real.exp S2 := by
      rw [← Real.exp_sum, ← Real.exp_add]
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      have e1 : ‖∑ v, z v * w v‖ ≤ ∑ v, (kap Δ / 2 * ‖z v‖ ^ 2 + ‖w v‖ ^ 2 / (2 * kap Δ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
        rw [norm_mul]
        have : 0 ≤ (kap Δ * ‖z v‖ - ‖w v‖) ^ 2 / (2 * kap Δ) := by positivity
        have e : (kap Δ * ‖z v‖ - ‖w v‖) ^ 2 / (2 * kap Δ)
            = kap Δ / 2 * ‖z v‖ ^ 2 + ‖w v‖ ^ 2 / (2 * kap Δ) - ‖z v‖ * ‖w v‖ := by
          field_simp; ring
        linarith
      refine e1.trans ?_
      rw [sum_add_distrib, ← sum_div]
      refine add_le_add le_rfl ?_
      rw [div_le_iff₀ (by positivity)]
      refine (norm_wr_sq X δ0 hQ y).trans ?_
      have e2 : S2 = (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2)) / 4 := by rw [hS2, sum_div]
      have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
      rw [e2]
      have := mul_le_mul_of_nonneg_right δk s0
      nlinarith
    have e3 : (∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2)) * (∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2))
        = ∏ v, Real.exp (kap Δ * ‖z v‖ ^ 2) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun v _ => by rw [← Real.exp_add]; congr 1; ring
    have P0 : (0:ℝ) ≤ ∏ v, ‖(σ v).ρ (s v).1‖ := prod_nonneg fun _ _ => norm_nonneg _
    rw [norm_mul, norm_mul, norm_mul, norm_prod]
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 P0) h2 (norm_nonneg _) (by positivity))
      (hC s) (norm_nonneg _) (by positivity)
    refine this.trans (le_of_eq ?_)
    simp only [hdom, prod_mul_distrib]
    rw [show (∏ v, Real.exp (kap Δ * ‖(σ v).zet (s v).1 (s v).2‖ ^ 2))
      = ∏ v, Real.exp (kap Δ * ‖z v‖ ^ 2) from rfl, ← e3]
    ring

/-- The bound on `∫ FF ds`. -/
lemma norm_FF_le (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ)
    (Q : Fin N → Fin N → ℂ) (W : Finset (Fin N)) (WX : W ⊆ X) (M : (Fin N → ℝ × ℝ) → ℂ)
    (hM : ∀ s s' : Fin N → ℝ × ℝ, (∀ v ∈ W, s v = s' v) → M s = M s') {C : ℝ} (hC : ∀ s, ‖M s‖ ≤ C)
    (hi : ∀ v ∈ X, v ∉ W → 1 ≤ n v) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) (hu : 4 * C2 Δ * u ^ 2 ≤ 1)
    (y : Fin N × Fin 2 → ℝ) :
    ‖∫ s, FF σ X n δ Q M y s ∂(Measure.pi fun _ => arc.prod γ)‖
      ≤ C * ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ X, Bv Δ (n v) (wr X δ Q y v) u := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  have b := norm_split (arc.prod γ) (0, 0) (fun v => (σ v).hv (n v) (wr X δ Q y v)) W M hM hC
    fun v => ((σ v).hv_int _ _).1
  refine b.trans ?_
  have p1 : ∏ v ∈ W, ∫ s, ‖(σ v).hv (n v) (wr X δ Q y v) s‖ ∂(arc.prod γ)
      ≤ ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ W, Bv Δ (n v) (wr X δ Q y v) u := by
    rw [mul_comm, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      fun v _ => (σ v).norm_hv_le _ _ u0 u1 hu
  have p2 : ∏ v ∈ univ \ W, ‖∫ s, (σ v).hv (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖
      ≤ ∏ v ∈ X \ W, Bv Δ (n v) (wr X δ Q y v) u := by
    have e : ∏ v ∈ X \ W, ‖∫ s, (σ v).hv (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖
        = ∏ v ∈ univ \ W, ‖∫ s, (σ v).hv (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖ := by
      refine prod_subset (sdiff_subset_sdiff (subset_univ _) Subset.rfl) fun v hv1 hv2 => ?_
      have vX : v ∉ X := fun c => hv2 (mem_sdiff.2 ⟨c, (mem_sdiff.1 hv1).2⟩)
      rw [((σ v).hv_int _ _).2.1, n0 v vX, wr_out X δ Q y vX, (σ v).ff_zero, norm_one]
    rw [← e]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv' => ?_
    obtain ⟨vX, vW⟩ := mem_sdiff.1 hv'
    have n1 : n v ≠ 0 := by have := hi v vX vW; omega
    rw [((σ v).hv_int _ _).2.1]
    have := (σ v).norm_ff_le (n v) (wr X δ Q y v) u0 u1 hu
    rwa [if_neg n1, sub_zero] at this
  have q0 : ∀ T : Finset (Fin N), 0 ≤ ∏ v ∈ T, Bv Δ (n v) (wr X δ Q y v) u :=
    fun T => prod_nonneg fun _ _ => Bv_nonneg _ _ _ u0.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left p1 C0) p2 (prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg C0 (mul_nonneg (by positivity) (q0 _)))).trans (le_of_eq ?_)
  rw [← prod_sdiff WX]
  ring

/-- `Σ_X (‖w‖²/(2u²))` is dominated by the Gaussian weight. -/
lemma prod_Bv_le (X : Finset (Fin N)) (n : Fin N → ℕ) {δ : ℝ} (δ0 : 0 < δ) {Q : Fin N → Fin N → ℂ}
    (hQ : Op δ Q) {u : ℝ} (u0 : 0 < u) (δu : 9 * δ ≤ 2 * u ^ 2) (y : Fin N × Fin 2 → ℝ) :
    ∏ v ∈ X, Bv Δ (n v) (wr X δ Q y v) u
      ≤ (∏ v ∈ X, C3 Δ * (n v).factorial * u ^ (3 - n v))
          * Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
  unfold Bv
  rw [prod_mul_distrib]
  have C30 := (C3_pos Δ).le
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => by positivity)
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [← sum_div, ← sum_div, div_le_iff₀ (by positivity)]
  have h1 := (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sq_nonneg _).trans
    (norm_wr_sq X δ0 hQ y)
  have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
  have := mul_le_mul_of_nonneg_right δu s0
  nlinarith

variable {G : SimpleGraph (Fin N)} {j a : ℕ} {x : ℝ}

lemma mem_E' {S : Type*} [MeasurableSpace S] (D : Sys (Fin N) S) (A : Finset (Fin N)) (e : Sym2 (Fin N)) :
    e ∈ D.E A ↔ e ∈ D.G.edgeFinset ∧ ∀ w ∈ e, w ∈ A := by
  simp [Sys.E]

/-- The product of the edge factors of a term of the expansion. -/
def Mf (G : SimpleGraph (Fin N)) (j a : ℕ) (t : ℂ) (θ : Sym2 (Fin N) → ℝ) (H H' : Finset (Sym2 (Fin N)))
    (s : Fin N → ℝ × ℝ) : ℂ :=
  (∏ e ∈ H, Rf G j a t e fun v => (s v).1) * ∏ e ∈ H', (θ e : ℂ) * Rf G j a t e fun v => (s v).1

/-- The data of the cluster expansion at `t`. -/
def Dt (G : SimpleGraph (Fin N)) (j a : ℕ) {x : ℝ} (h : Loc0 Δ j a x) (σ : Fin N → Site Δ) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j) :
    Sys (Fin N) (ℝ × ℝ) where
  μ := arc.prod γ
  ρ v s := (σ v).ρ s.1
  s0 := (0, 0)
  ζ v s := (σ v).zet s.1 s.2
  R e y := Rf G j a t e fun v => (y v).1
  G := G
  α := 3 * (T * R0 Δ ^ 2 / j) ^ 2
  κ := kap Δ
  mρ v := ((σ v).cρ.comp continuous_fst).measurable
  mζ v := (σ v).cont_zet.measurable
  mR e := ((meas_Rf G j a h t e).comp (by fun_prop)).measurable
  hR e y := Rf_le G j a h ht hT e _
  hα := by positivity
  hκ := kap_pos Δ
  int v := (σ v).int_dom
  one v := (σ v).one_prod

section
variable (h : Loc0 Δ j a x) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j)
include h ht hT

lemma Mf_le {θ : Sym2 (Fin N) → ℝ} (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (H H' : Finset (Sym2 (Fin N)))
    (s : Fin N → ℝ × ℝ) : ‖Mf G j a t θ H H' s‖ ≤ (3 * (T * R0 Δ ^ 2 / j) ^ 2) ^ (H.card + H'.card) := by
  unfold Mf
  rw [norm_mul, norm_prod, norm_prod, pow_add, ← prod_const, ← prod_const]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => Rf_le G j a h ht hT e _)
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_) (prod_nonneg fun _ _ => norm_nonneg _)
    (prod_nonneg fun _ _ => by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ e).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hθ e).2).trans (Rf_le G j a h ht hT e _)

omit ht hT in
lemma Mf_meas (θ : Sym2 (Fin N) → ℝ) (H H' : Finset (Sym2 (Fin N))) : Measurable (Mf G j a t θ H H') := by
  have m : ∀ e, Measurable fun s : Fin N → ℝ × ℝ => Rf G j a t e fun v => (s v).1 := fun e =>
    ((meas_Rf G j a h t e).comp (by fun_prop)).measurable
  unfold Mf
  fun_prop

/-- `T` after the Gaussian representation. -/
lemma represent {δ : ℝ} (δ0 : 0 < δ) (δk : δ ≤ kap Δ / 8) (X : Finset (Fin N)) (n : Fin N → ℕ)
    (n0 : ∀ v ∉ X, n v = 0) (Q : Fin N → Fin N → ℂ) (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q)
    (θ : Sym2 (Fin N) → ℝ) (H : Finset (Sym2 (Fin N))) :
    (Dt G j a h σ t T ht hT).T X n Q θ H
      = ∑ H' ∈ ((Dt G j a h σ t T ht hT).E X).powerset,
          ∫ y, (∫ s, FF σ X n δ Q (Mf G j a t θ H H') y s ∂(Measure.pi fun _ => arc.prod γ)) ∂(πy N) := by
  set D := Dt G j a h σ t T ht hT with hD
  have kp := kap_pos Δ
  have δk' : 9 * δ ≤ 2 * kap Δ := by linarith
  have bM : ∀ H' s, ‖Mf G j a t θ H H' s‖ ≤ (∑ e ∈ H, ‖(1:ℂ)‖ * 0) + ‖(1:ℂ)‖ *
      ((3 * (T * R0 Δ ^ 2 / j) ^ 2) ^ H.card
        * (∏ e ∈ H', (|θ e| * (3 * (T * R0 Δ ^ 2 / j) ^ 2)))) := by
    intro H' s
    simp only [mul_zero, sum_const_zero, zero_add, norm_one, one_mul]
    unfold Mf
    rw [norm_mul, norm_prod, norm_prod, ← prod_const]
    refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => Rf_le G j a h ht hT e _)
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_) (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_nonneg fun _ _ => by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Rf_le G j a h ht hT e _) (abs_nonneg _)
  have iF : ∀ H', Integrable (Function.uncurry fun s y => FF σ X n δ Q (Mf G j a t θ H H') y s)
      ((Measure.pi fun _ : Fin N => arc.prod γ).prod (πy N)) := fun H' =>
    FF_int σ X n n0 δ0 δk' hQ _ (Mf_meas h θ H H') (bM H')
  have pt : ∀ s : Fin N → ℝ × ℝ, D.f X n Q θ H s
      = ∑ H' ∈ (D.E X).powerset, ∫ y, FF σ X n δ Q (Mf G j a t θ H H') y s ∂(πy N) := by
    intro s
    set z : Fin N → ℂ := fun v => (σ v).zet (s v).1 (s v).2 with hz
    set c : ℂ := (∏ v, (σ v).ρ (s v).1) * ∏ v ∈ X, z v ^ n v with hc
    have e1 : ∀ H' y, FF σ X n δ Q (Mf G j a t θ H H') y s
        = c * Mf G j a t θ H H' s * cexp (∑ v, z v * wr X δ Q y v) := by
      intro H' y
      rw [FF_eq σ X n n0]
      simp only [hc, hz]
      ring
    simp only [e1, integral_const_mul, realise X δ0 sym z]
    have e2 : D.f X n Q θ H s = c * cexp ((1 / 2) * ∑ u ∈ X, ∑ v ∈ X, Q u v * z u * z v)
        * (∏ e ∈ H, Rf G j a t e fun v => (s v).1)
        * ∏ e ∈ D.E X, (1 + (θ e : ℂ) * Rf G j a t e fun v => (s v).1) := by
      rfl
    rw [e2, prod_one_add, mul_sum]
    refine sum_congr rfl fun H' _ => ?_
    unfold Mf
    ring
  have iy : ∀ H', Integrable (fun s => ∫ y, FF σ X n δ Q (Mf G j a t θ H H') y s ∂(πy N))
      (Measure.pi fun _ => arc.prod γ) := fun H' => (iF H').integral_prod_left
  unfold Sys.T
  show ∫ s, D.f X n Q θ H s ∂(Measure.pi fun _ => arc.prod γ) = _
  rw [integral_congr_ae (Eventually.of_forall pt), integral_finsetSum _ fun H' _ => iy H']
  exact sum_congr rfl fun H' _ => integral_integral_swap (iF H')

/-- The base bound of the majorant. -/
lemma base_le {δ u : ℝ} (δ0 : 0 < δ) (δk : δ ≤ kap Δ / 8) (u0 : 0 < u) (u1 : u ≤ 1)
    (hu : 4 * C2 Δ * u ^ 2 ≤ 1) (δu : 9 * δ ≤ 2 * u ^ 2) (hreg : ∀ v, G.degree v ≤ j)
    (hβ : j * (3 * (T * R0 Δ ^ 2 / j) ^ 2 * (u ^ 6)⁻¹) ≤ 1)
    (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (Q : Fin N → Fin N → ℂ)
    (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q) (θ : Sym2 (Fin N) → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (H : Finset (Sym2 (Fin N))) (hH : ∀ e ∈ H, ∀ w ∈ e, w ∈ X) (hi : Inv X n H) :
    ‖(Dt G j a h σ t T ht hT).T X n Q θ H‖
      ≤ (3 * (T * R0 Δ ^ 2 / j) ^ 2 * (u ^ 6)⁻¹) ^ H.card
        * ∏ v ∈ X, (4 * Real.exp 1 * C3 Δ) * (n v).factorial * u ^ (3 - n v) := by
  set α := 3 * (T * R0 Δ ^ 2 / j) ^ 2 with hα
  set β := α * (u ^ 6)⁻¹ with hβdef
  have α0 : 0 ≤ α := by positivity
  have β0 : 0 ≤ β := by positivity
  have C30 := (C3_pos Δ).le
  set P := ∏ v ∈ X, C3 Δ * (n v).factorial * u ^ (3 - n v) with hP
  have P0 : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  rw [represent σ h ht hT δ0 δk X n n0 Q sym hQ θ H]
  set D := Dt G j a h σ t T ht hT with hD
  have term : ∀ H' ∈ (D.E X).powerset,
      ‖∫ y, (∫ s, FF σ X n δ Q (Mf G j a t θ H H') y s ∂(Measure.pi fun _ => arc.prod γ)) ∂(πy N)‖
        ≤ β ^ H.card * β ^ H'.card * (P * 4 ^ X.card) := by
    intro H' hH'
    rw [mem_powerset] at hH'
    set W : Finset (Fin N) := univ.filter fun v => ∃ e ∈ H ∪ H', v ∈ e with hW
    have inX : ∀ e ∈ H ∪ H', ∀ w ∈ e, w ∈ X := by
      intro e he w hw
      rcases mem_union.1 he with he | he
      · exact hH e he w hw
      · exact ((mem_E' D X e).1 (hH' he)).2 w hw
    have WX : W ⊆ X := by
      intro v hv'
      obtain ⟨e, he, m⟩ := (mem_filter.1 hv').2
      exact inX e he v m
    have Wc : W.card ≤ 2 * (H.card + H'.card) := by
      have sub : W ⊆ (H ∪ H').biUnion fun e => univ.filter fun v => v ∈ e := by
        intro v hv'
        obtain ⟨e, he, m⟩ := (mem_filter.1 hv').2
        exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, m⟩⟩
      have two : ∀ e : Sym2 (Fin N), (univ.filter fun v => v ∈ e).card ≤ 2 := by
        intro e
        induction e using Sym2.ind with
        | _ p q =>
          refine (card_le_card (t := {p, q}) fun v hv' => ?_).trans card_le_two
          have := Sym2.mem_iff.1 (mem_filter.1 hv').2
          simpa using this
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_sum fun e _ => two e).trans ?_
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_union_le _ _)
    have dep : ∀ s s' : Fin N → ℝ × ℝ, (∀ v ∈ W, s v = s' v) → Mf G j a t θ H H' s = Mf G j a t θ H H' s' := by
      intro s s' hs
      have r : ∀ e ∈ H ∪ H', Rf G j a t e (fun v => (s v).1) = Rf G j a t e (fun v => (s' v).1) := by
        intro e he
        refine Rf_dep G j a t e _ _ fun v m => ?_
        rw [hs v (mem_filter.2 ⟨mem_univ _, e, he, m⟩)]
      have p1 : ∏ e ∈ H, Rf G j a t e (fun v => (s v).1) = ∏ e ∈ H, Rf G j a t e (fun v => (s' v).1) :=
        prod_congr rfl fun e he => r e (mem_union_left _ he)
      have p2 : ∏ e ∈ H', (θ e : ℂ) * Rf G j a t e (fun v => (s v).1)
          = ∏ e ∈ H', (θ e : ℂ) * Rf G j a t e (fun v => (s' v).1) :=
        prod_congr rfl fun e he => by rw [r e (mem_union_right _ he)]
      unfold Mf
      rw [p1, p2]
    have hi' : ∀ v ∈ X, v ∉ W → 1 ≤ n v := by
      intro v vX vW
      rcases hi v vX with c | ⟨e, he, m⟩
      · exact c
      · exact absurd (mem_filter.2 ⟨mem_univ _, e, mem_union_left _ he, m⟩) vW
    have uW : α ^ (H.card + H'.card) * ((u ^ 3)⁻¹) ^ W.card ≤ β ^ H.card * β ^ H'.card := by
      have h1 : (1:ℝ) ≤ (u ^ 3)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ u0.le u1)
      have h2 : ((u ^ 3)⁻¹) ^ W.card ≤ ((u ^ 6)⁻¹) ^ (H.card + H'.card) := by
        refine (pow_le_pow_right₀ h1 Wc).trans (le_of_eq ?_)
        rw [pow_mul]
        congr 1
        rw [inv_pow, ← pow_mul]
      refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg α0 _)).trans (le_of_eq ?_)
      rw [← mul_pow, ← hβdef, pow_add]
    have inner : ∀ y, ‖∫ s, FF σ X n δ Q (Mf G j a t θ H H') y s ∂(Measure.pi fun _ => arc.prod γ)‖
        ≤ β ^ H.card * β ^ H'.card * P
          * Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
      intro y
      refine (norm_FF_le σ X n n0 δ Q W WX _ dep
        (Mf_le h ht hT hθ H H') hi' u0 u1 hu y).trans ?_
      have q := prod_Bv_le (Δ := Δ) X n δ0 hQ u0 δu y
      refine (mul_le_mul uW q (prod_nonneg fun _ _ => Bv_nonneg _ _ _ u0.le)
        (by positivity)).trans (le_of_eq ?_)
      rw [hP]; ring
    obtain ⟨ie, be⟩ := int_exp_sq_pi X
    refine (norm_integral_le_of_norm_le (ie.const_mul (β ^ H.card * β ^ H'.card * P))
      (Eventually.of_forall inner)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left be (by positivity)).trans (le_of_eq (by ring))
  refine (norm_sum_le _ _).trans ((sum_le_sum term).trans ?_)
  have su : ∑ H' ∈ (D.E X).powerset, β ^ H'.card = (1 + β) ^ (D.E X).card := by
    rw [add_comm, ← sum_pow_mul_eq_add_pow β 1 (D.E X)]
    exact sum_congr rfl fun _ _ => by rw [one_pow, mul_one]
  have cardE : (D.E X).card ≤ j * X.card := by
    have sub : D.E X ⊆ X.biUnion fun v => G.incidenceFinset v := by
      intro e he
      obtain ⟨he1, he2⟩ := (mem_E' D X e).1 he
      induction e using Sym2.ind with
      | _ p q =>
        refine mem_biUnion.2 ⟨p, he2 p (Sym2.mem_mk_left _ _), ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨SimpleGraph.mem_edgeFinset.1 he1, Sym2.mem_mk_left _ _⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    simp only [SimpleGraph.card_incidenceFinset_eq_degree]
    refine (sum_le_sum fun v _ => hreg v).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
  have ex : (1 + β) ^ (D.E X).card ≤ Real.exp 1 ^ X.card := by
    have h1 : 1 + β ≤ Real.exp β := by rw [add_comm]; exact Real.add_one_le_exp β
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have c : ((D.E X).card : ℝ) ≤ j * X.card := by exact_mod_cast cardE
    have := mul_le_mul_of_nonneg_right c β0
    have := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (α := ℝ) X.card)
    nlinarith
  have e1 : ∑ H' ∈ (D.E X).powerset, β ^ H.card * β ^ H'.card * (P * 4 ^ X.card)
      = β ^ H.card * (P * 4 ^ X.card) * (1 + β) ^ (D.E X).card := by
    rw [← su, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have e2 : ∏ v ∈ X, (4 * Real.exp 1 * C3 Δ) * (n v).factorial * u ^ (3 - n v)
      = P * 4 ^ X.card * Real.exp 1 ^ X.card := by
    rw [hP, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [e1, e2]
  refine (mul_le_mul_of_nonneg_left ex (mul_nonneg (pow_nonneg β0 _) (by positivity))).trans
    (le_of_eq (by ring))

/-- The one-point cluster. -/
lemma single_le {δ u : ℝ} (δ0 : 0 < δ) (δk : δ ≤ kap Δ / 8) (u0 : 0 < u) (u1 : u ≤ 1)
    (hu : 4 * C2 Δ * u ^ 2 ≤ 1) (δu : 9 * δ ≤ 2 * u ^ 2) (Q : Fin N → Fin N → ℂ)
    (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q) (x0 : Fin N) :
    ‖(Dt G j a h σ t T ht hT).T {x0} 0 Q 1 ∅ - 1‖ ≤ 4 * C3 Δ * u ^ 3 := by
  rw [represent σ h ht hT δ0 δk {x0} 0 (fun _ _ => rfl) Q sym hQ 1 ∅]
  set D := Dt G j a h σ t T ht hT with hD
  have E0 : D.E {x0} = ∅ := by
    refine eq_empty_of_forall_notMem fun e he' => ?_
    obtain ⟨he, c⟩ := (mem_E' D {x0} e).1 he'
    induction e using Sym2.ind with
    | _ p q =>
      have h1 := mem_singleton.1 (c p (Sym2.mem_mk_left _ _))
      have h2 := mem_singleton.1 (c q (Sym2.mem_mk_right _ _))
      rw [SimpleGraph.mem_edgeFinset] at he
      exact he.ne (h1.trans h2.symm)
  rw [E0, powerset_empty, sum_singleton]
  have M1 : Mf G j a t 1 ∅ ∅ = fun _ => 1 := by
    funext s; simp [Mf]
  have inner : ∀ y, ∫ s, FF σ {x0} 0 δ Q (Mf G j a t 1 ∅ ∅) y s ∂(Measure.pi fun _ => arc.prod γ)
      = (σ x0).ff 0 (wr {x0} δ Q y x0) := by
    intro y
    simp only [FF, M1, mul_one, Pi.zero_apply]
    rw [integral_fintype_prod_eq_prod (fun v => (σ v).hv 0 (wr {x0} δ Q y v)) (μ := fun _ => arc.prod γ)]
    simp only [((σ _).hv_int _ _).2.1]
    refine prod_eq_single x0 (fun v _ hv' => ?_) (fun c => absurd (mem_univ _) c)
    rw [wr_out {x0} δ Q y (by simpa using hv'), (σ v).ff_zero]
  simp only [inner]
  have bd : ∀ y, ‖(σ x0).ff 0 (wr {x0} δ Q y x0) - 1‖
      ≤ C3 Δ * u ^ 3 * Real.exp (∑ u ∈ {x0}, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
    intro y
    have h1 := (σ x0).norm_ff_le 0 (wr {x0} δ Q y x0) u0 u1 hu
    rw [if_pos rfl] at h1
    have h2 := prod_Bv_le (Δ := Δ) {x0} 0 δ0 hQ u0 δu y
    simp only [prod_singleton, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at h2
    exact h1.trans h2
  obtain ⟨ie, be⟩ := int_exp_sq_pi ({x0} : Finset (Fin N))
  have iff : Integrable (fun y => (σ x0).ff 0 (wr {x0} δ Q y x0)) (πy N) := by
    have m : AEStronglyMeasurable (fun y => (σ x0).ff 0 (wr {x0} δ Q y x0) - 1) (πy N) := by
      have cw := continuous_wr {x0} δ Q x0
      have : StronglyMeasurable fun w => (σ x0).ff 0 w := (σ x0).meas_ff 0
      exact ((this.comp_measurable cw.measurable).sub stronglyMeasurable_const).aestronglyMeasurable
    have i1 := (ie.const_mul (C3 Δ * u ^ 3)).mono' m (Eventually.of_forall bd)
    have := i1.add (integrable_const (1:ℂ))
    exact this.congr (Eventually.of_forall fun y => by simp)
  have e : (∫ y, (σ x0).ff 0 (wr {x0} δ Q y x0) ∂(πy N)) - 1
      = ∫ y, ((σ x0).ff 0 (wr {x0} δ Q y x0) - 1) ∂(πy N) := by
    rw [integral_sub iff (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  refine (norm_integral_le_of_norm_le (ie.const_mul _) (Eventually.of_forall bd)).trans ?_
  rw [integral_const_mul]
  rw [card_singleton, pow_one] at be
  have C30 := (C3_pos Δ).le
  refine (mul_le_mul_of_nonneg_left be (by positivity)).trans (le_of_eq (by ring))


end

end

end BoundedDegree.Local.Core.PLog
