module

public import BoundedDegree.Local.Core.Polymers.Small
public import BoundedDegree.Local.Core.Price.Shift.Site

@[expose] public section

/-!
# Polymer expansion with a variable depending on the site
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds Sys.T
open BoundedDegree.Local.Core.Poly
open Finset Complex MeasureTheory Filter
open scoped Real Topology Classical

noncomputable section

variable {N : ℕ}

/-- The data: a site family, a graph, edge factors. -/
structure Fam2 (N : ℕ) where
  ρ : Fin N → ℝ × ℝ → ℂ
  ζ : Fin N → ℝ × ℝ → ℂ
  G : SimpleGraph (Fin N)
  R : Sym2 (Fin N) → (Fin N → ℝ × ℝ) → ℂ

structure EdgeCond (G : SimpleGraph (Fin N)) (R : Sym2 (Fin N) → (Fin N → ℝ × ℝ) → ℂ) (α : ℝ) (j : ℕ) : Prop where
  α0 : 0 ≤ α
  meas : ∀ e, Measurable (R e)
  bd : ∀ e s, ‖R e s‖ ≤ α
  dep : ∀ e s s', (∀ v ∈ e, s v = s' v) → R e s = R e s'
  deg : ∀ v, G.degree v ≤ j

/-- The integrand. -/
def fT (F : Fam2 N) (X : Finset (Fin N)) (n : Fin N → ℕ) (Q : Fin N → Fin N → ℂ) (θ : Sym2 (Fin N) → ℝ)
    (H : Finset (Sym2 (Fin N))) (s : Fin N → ℝ × ℝ) : ℂ :=
  (∏ v, F.ρ v (s v)) * (∏ v ∈ X, F.ζ v (s v) ^ n v)
    * cexp ((1 / 2) * ∑ u ∈ X, ∑ v ∈ X, Q u v * F.ζ u (s u) * F.ζ v (s v))
    * (∏ e ∈ H, F.R e s)
    * ∏ e ∈ F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ X), (1 + (θ e : ℂ) * F.R e s)

def Tz (F : Fam2 N) (X : Finset (Fin N)) (n : Fin N → ℕ) (Q : Fin N → Fin N → ℂ) (θ : Sym2 (Fin N) → ℝ)
    (H : Finset (Sym2 (Fin N))) : ℂ :=
  ∫ s, fT F X n Q θ H s ∂(Measure.pi fun _ => mu)

/-- The partition function on `A`. -/
def Zf (F : Fam2 N) (Q : Fin N → Fin N → ℂ) (A : Finset (Fin N)) : ℂ := Tz F A 0 Q 1 ∅

/-! ## The system on `Fin N × ℝ × ℝ` -/

abbrev muN (N : ℕ) : Measure (Fin N × (ℝ × ℝ)) := (Measure.count : Measure (Fin N)).prod mu

lemma int_count (v : Fin N) {g : ℝ × ℝ → ℂ} (hg : Integrable g mu) :
    Integrable (fun p : Fin N × (ℝ × ℝ) => if p.1 = v then g p.2 else 0) (muN N) ∧
      ∫ p, (if p.1 = v then g p.2 else 0) ∂(muN N) = ∫ s, g s ∂mu := by
  have i : Integrable (fun p : Fin N × (ℝ × ℝ) => if p.1 = v then g p.2 else 0) (muN N) := by
    refine ((hg.comp_snd (Measure.count : Measure (Fin N))).indicator
      (s := {p | p.1 = v}) (measurable_fst (measurableSet_singleton v))).congr (Eventually.of_forall fun p => ?_)
    simp [Set.indicator_apply]
  refine ⟨i, ?_⟩
  rw [integral_prod _ i, integral_fintype Integrable.of_finite]
  rw [sum_eq_single v]
  · simp [Measure.real, Measure.count_singleton]
  · intro w _ hw
    simp [hw]
  · simp

lemma int_countR (v : Fin N) {g : ℝ × ℝ → ℝ} (hg : Integrable g mu) :
    Integrable (fun p : Fin N × (ℝ × ℝ) => if p.1 = v then g p.2 else 0) (muN N) := by
  refine ((hg.comp_snd (Measure.count : Measure (Fin N))).indicator
    (s := {p | p.1 = v}) (measurable_fst (measurableSet_singleton v))).congr (Eventually.of_forall fun p => ?_)
  simp [Set.indicator_apply]

section
variable (F : Fam2 N) {κ M K u α : ℝ} {j : ℕ} (hg : ∀ v, Good (F.ρ v) (F.ζ v) κ M K u)
  (he : EdgeCond F.G F.R α j) (κ0 : 0 < κ) (i0 : Fin N)

def rhoN (v : Fin N) (p : Fin N × (ℝ × ℝ)) : ℂ := if p.1 = v then F.ρ v p.2 else 0

def zN (p : Fin N × (ℝ × ℝ)) : ℂ := F.ζ p.1 p.2

def Dsys : Core.Poly.Sys (Fin N) (Fin N × (ℝ × ℝ)) where
  μ := muN N
  ρ := rhoN F
  s0 := (i0, (0, 0))
  ζ := zN F
  R e y := F.R e fun v => (y v).2
  G := F.G
  α := α
  κ := κ
  mρ v := by
    unfold rhoN
    exact Measurable.ite (measurable_fst (measurableSet_singleton v))
      ((hg v).cρ.measurable.comp measurable_snd) measurable_const
  mζ := by
    unfold zN
    exact measurable_from_prod_countable_right fun v => (hg v).cζ.measurable
  mR e := (he.meas e).comp (by fun_prop)
  hR e y := he.bd e _
  hα := he.α0
  hκ := κ0
  int v := by
    refine (int_countR v (hg v).int).congr (Eventually.of_forall fun p => ?_)
    simp only [rhoN, zN]
    split_ifs with h
    · rw [h]
    · simp
  one v := by
    have i : Integrable (F.ρ v) mu := by
      refine ((hg v).toBase.integrable 0 0).congr (Eventually.of_forall fun s => ?_)
      simp
    rw [show (∫ s, rhoN F v s ∂(muN N)) = ∫ s, F.ρ v s ∂mu from (int_count v i).2]
    exact (hg v).one

/-- The system computes `Tz`. -/
lemma Dsys_T {δ : ℝ} (δ0 : 0 ≤ δ) (δk : δ ≤ κ) (X : Finset (Fin N)) (n : Fin N → ℕ)
    (Q : Fin N → Fin N → ℂ) (hQ : Op δ Q) (θ : Sym2 (Fin N) → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (H : Finset (Sym2 (Fin N))) :
    (Dsys F hg he κ0 i0).T X n Q θ H = Tz F X n Q θ H := by
  set D := Dsys F hg he κ0 i0 with hD
  have integ := D.integrable_f δ0 δk X n H hQ hθ
  have mp := (measurePreserving_arrowProdEquivProdArrow (Fin N) (ℝ × ℝ) (Fin N)
    (fun _ => Measure.count) (fun _ => mu)).symm
  have i2 : Integrable (fun p : (Fin N → Fin N) × (Fin N → ℝ × ℝ) =>
      D.f X n Q θ H (fun v => (p.1 v, p.2 v)))
      ((Measure.pi fun _ => Measure.count).prod (Measure.pi fun _ => mu)) :=
    mp.integrable_comp_of_integrable integ
  have e1 : ∫ y, D.f X n Q θ H y ∂(Measure.pi fun _ => D.μ)
      = ∫ p : (Fin N → Fin N) × (Fin N → ℝ × ℝ), D.f X n Q θ H (fun v => (p.1 v, p.2 v))
        ∂((Measure.pi fun _ => Measure.count).prod (Measure.pi fun _ => mu)) :=
    (mp.integral_comp' (D.f X n Q θ H)).symm
  unfold Core.Poly.Sys.T
  rw [e1, integral_prod _ i2, integral_fintype Integrable.of_finite, sum_eq_single (fun v => v)]
  · have one : (Measure.pi fun _ : Fin N => (Measure.count : Measure (Fin N))).real {fun v => v} = 1 := by
      rw [Measure.real, ← Set.univ_pi_singleton, Measure.pi_pi]
      simp
    rw [one, one_smul]
    unfold Tz
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have r : ∀ v, D.ρ v (v, s v) = F.ρ v (s v) := fun v => by
      show rhoN F v (v, s v) = _
      simp [rhoN]
    have E : D.E X = F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ X) := by
      unfold Core.Poly.Sys.E
      congr!
    simp only [Core.Poly.Sys.f, fT, r, E]
    rfl
  · intro w _ hw
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hw
    have z : ∀ s : Fin N → ℝ × ℝ, D.f X n Q θ H (fun v => (w v, s v)) = 0 := by
      intro s
      have : ∏ v, D.ρ v (w v, s v) = 0 := by
        refine prod_eq_zero (mem_univ v) ?_
        show rhoN F v (w v, s v) = 0
        simp [rhoN, hv]
      unfold Core.Poly.Sys.f
      rw [this]
      simp
    simp only [z, integral_zero, smul_zero]
  · simp

end

/-! ## The base bound -/

/-- The constant of the site bounds. -/
def Cs (κ M K : ℝ) : ℝ := K + M * Real.exp (1 / (2 * κ)) + 1

structure Cond (F : Fam2 N) (κ M K u α : ℝ) (j : ℕ) : Prop where
  good : ∀ v, Good (F.ρ v) (F.ζ v) κ M K u
  edge : EdgeCond F.G F.R α j
  κ0 : 0 < κ
  K0 : 0 ≤ K
  M0 : 0 ≤ M
  u0 : 0 < u
  u1 : u ≤ 1
  uk : u ^ 2 ≤ κ
  β : j * (α * (u ^ 6)⁻¹) ≤ 1

section
variable {F : Fam2 N} {κ M K u α : ℝ} {j : ℕ} (c : Cond F κ M K u α j)
include c

lemma Cs_pos (i0 : Fin N) : 1 ≤ Cs κ M K := by
  have := (c.good i0).toBase.M0
  have := c.K0
  have : 0 ≤ M * Real.exp (1 / (2 * κ)) := by positivity
  unfold Cs; linarith

def hvs (F : Fam2 N) (v : Fin N) (n : ℕ) (w : ℂ) (s : ℝ × ℝ) : ℂ :=
  F.ρ v s * (F.ζ v s ^ n * cexp (F.ζ v s * w))

lemma hvs_int (v : Fin N) (n : ℕ) (w : ℂ) : Integrable (hvs F v n w) mu :=
  (c.good v).toBase.integrable n w

lemma norm_fs (v : Fin N) (n : ℕ) (w : ℂ) :
    ‖(∫ s, hvs F v n w s ∂mu) - (if n = 0 then 1 else 0)‖
      ≤ Cs κ M K * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) := by
  have h := (c.good v).b n w
  unfold Fs at h
  refine h.trans ?_
  have u0 := c.u0.le
  have : K ≤ Cs κ M K := by
    have := (c.good v).toBase.M0
    have : 0 ≤ M * Real.exp (1 / (2 * κ)) := by positivity
    unfold Cs; linarith
  gcongr

lemma norm_hvs_le (v : Fin N) (n : ℕ) (w : ℂ) :
    ∫ s, ‖hvs F v n w s‖ ∂mu
      ≤ Cs κ M K * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) * (u ^ 3)⁻¹ := by
  refine ((c.good v).toBase.int_norm_le n w).trans ?_
  have u0 := c.u0
  have C1 : M * Real.exp (1 / (2 * κ)) ≤ Cs κ M K := by
    have := c.K0
    unfold Cs; linarith
  have C0 : 0 ≤ Cs κ M K := le_trans zero_le_one (Cs_pos c v)
  have p : 1 ≤ u ^ (3 - n) * (u ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_of_le_one u0.le c.u1 (Nat.sub_le _ _)
  have ex : Real.exp (‖w‖ ^ 2 / (2 * κ)) ≤ Real.exp (‖w‖ ^ 2 / u ^ 2) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
    have := c.uk
    have := c.κ0
    linarith
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left C1 (Nat.cast_nonneg (α := ℝ) n.factorial)) ex
    (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) C0)
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left p (show 0 ≤ Cs κ M K * n.factorial * Real.exp (‖w‖ ^ 2 / u ^ 2) by
    positivity)
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

lemma F00 (v : Fin N) : ∫ s, hvs F v 0 0 s ∂mu = 1 := (c.good v).toBase.F00

end

def FF (F : Fam2 N) (X : Finset (Fin N)) (n : Fin N → ℕ) (δ : ℝ)
    (Q : Fin N → Fin N → ℂ) (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) : ℂ :=
  (∏ v, hvs F v (n v) (wr X δ Q y v) (s v)) * M s

lemma FF_eq (F : Fam2 N) (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ)
    (Q : Fin N → Fin N → ℂ) (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) :
    FF F X n δ Q M y s = (∏ v, F.ρ v (s v)) * (∏ v ∈ X, F.ζ v (s v) ^ n v)
        * cexp (∑ v, F.ζ v (s v) * wr X δ Q y v) * M s := by
  have e : ∏ v ∈ X, F.ζ v (s v) ^ n v = ∏ v, F.ζ v (s v) ^ n v :=
    prod_subset (subset_univ X) fun v _ hv' => by rw [n0 v hv', pow_zero]
  rw [e, Complex.exp_sum]
  simp only [FF, hvs, prod_mul_distrib]
  ring

def Mf (F : Fam2 N) (θ : Sym2 (Fin N) → ℝ) (H H' : Finset (Sym2 (Fin N))) (s : Fin N → ℝ × ℝ) : ℂ :=
  (∏ e ∈ H, F.R e s) * ∏ e ∈ H', (θ e : ℂ) * F.R e s

section
variable {F : Fam2 N} {κ M K u α : ℝ} {j : ℕ} (c : Cond F κ M K u α j)
include c

lemma Mf_le {θ : Sym2 (Fin N) → ℝ} (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (H H' : Finset (Sym2 (Fin N)))
    (s : Fin N → ℝ × ℝ) : ‖Mf F θ H H' s‖ ≤ α ^ (H.card + H'.card) := by
  unfold Mf
  rw [norm_mul, norm_prod, norm_prod, pow_add, ← prod_const, ← prod_const]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => c.edge.bd e s)
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_) (prod_nonneg fun _ _ => norm_nonneg _)
    (prod_nonneg fun _ _ => c.edge.α0)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ e).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hθ e).2).trans (c.edge.bd e s)

lemma Mf_meas (θ : Sym2 (Fin N) → ℝ) (H H' : Finset (Sym2 (Fin N))) : Measurable (Mf F θ H H') := by
  have m := c.edge.meas
  unfold Mf
  fun_prop

lemma FF_int (X : Finset (Fin N)) (n : Fin N → ℕ) {δ : ℝ} (δ0 : 0 < δ) (δu : 9 * δ ≤ u ^ 2)
    {Q : Fin N → Fin N → ℂ} (hQ : Op δ Q) (M' : (Fin N → ℝ × ℝ) → ℂ) (mM : Measurable M') {C : ℝ}
    (n0 : ∀ v ∉ X, n v = 0) (hC : ∀ s, ‖M' s‖ ≤ C) :
    Integrable (Function.uncurry fun s y => FF F X n δ Q M' y s)
      ((Measure.pi fun _ : Fin N => mu).prod (πy N)) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  have u0 := c.u0
  have meas : Measurable (Function.uncurry fun s y => FF F X n δ Q M' y s) := by
    have mz : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) => F.ζ v (p.1 v) :=
      fun v => (c.good v).cζ.measurable.comp ((measurable_pi_apply v).comp measurable_fst)
    have mr : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) => F.ρ v (p.1 v) :=
      fun v => (c.good v).cρ.measurable.comp ((measurable_pi_apply v).comp measurable_fst)
    have mw : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        wr X δ Q p.2 v := fun v => (continuous_wr X δ Q v).measurable.comp measurable_snd
    have mM' : Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) => M' p.1 := mM.comp measurable_fst
    unfold Function.uncurry FF hvs
    fun_prop
  refine (integrable_prod_iff' meas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · have i := Integrable.fintype_prod (μ := fun _ : Fin N => mu)
      (f := fun v s => hvs F v (n v) (wr X δ Q y v) s) fun v => hvs_int c _ _ _
    refine (i.norm.mul_const C).mono' (meas.comp measurable_prodMk_right).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    simp only [Function.uncurry, FF, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)
  · set Cn : ℝ := ∏ v : Fin N, (Cs κ M K * (n v).factorial * u ^ (3 - n v)) * (u ^ 3)⁻¹ with hCn
    have C30 : 0 ≤ Cs κ M K := by
      have := c.K0
      have M0 : 0 ≤ M := c.M0
      unfold Cs
      positivity
    refine ((int_exp_sq_pi X).1.const_mul (C * Cn)).mono'
      (meas.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry]
    have i := Integrable.fintype_prod (μ := fun _ : Fin N => mu)
      (f := fun v s => ‖hvs F v (n v) (wr X δ Q y v) s‖) fun v => (hvs_int c _ _ _).norm
    have le : ∫ s, ‖FF F X n δ Q M' y s‖ ∂(Measure.pi fun _ => mu)
        ≤ ∫ s, C * ∏ v, ‖hvs F v (n v) (wr X δ Q y v) (s v)‖ ∂(Measure.pi fun _ => mu) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i.const_mul C)
        (Eventually.of_forall fun s => ?_)
      simp only [FF, norm_mul, norm_prod]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC s) (prod_nonneg fun _ _ => norm_nonneg _)
    refine le.trans ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun v s => ‖hvs F v (n v) (wr X δ Q y v) s‖) (μ := fun _ => mu), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    refine (prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      fun v _ => norm_hvs_le c v (n v) (wr X δ Q y v)).trans ?_
    have e : ∏ v, (Cs κ M K * (n v).factorial * u ^ (3 - n v) * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2)
          * (u ^ 3)⁻¹)
        = Cn * ∏ v ∈ X, Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2) := by
      have o : ∏ v ∈ X, Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2)
          = ∏ v, Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2) :=
        prod_subset (subset_univ X) fun v _ hv' => by rw [wr_out X δ Q y hv']; simp
      rw [o, hCn, ← prod_mul_distrib]
      exact prod_congr rfl fun _ _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => by positivity)
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [← sum_div, ← sum_div, div_le_iff₀ (by positivity)]
    have h1 := (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sq_nonneg _).trans
      (norm_wr_sq X δ0 hQ y)
    have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
    have := mul_le_mul_of_nonneg_right δu s0
    nlinarith

lemma norm_FF_le (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ)
    (Q : Fin N → Fin N → ℂ) (W : Finset (Fin N)) (WX : W ⊆ X) (M' : (Fin N → ℝ × ℝ) → ℂ)
    (hM : ∀ s s' : Fin N → ℝ × ℝ, (∀ v ∈ W, s v = s' v) → M' s = M' s') {C : ℝ} (hC : ∀ s, ‖M' s‖ ≤ C)
    (hi : ∀ v ∈ X, v ∉ W → 1 ≤ n v) (y : Fin N × Fin 2 → ℝ) (i0 : Fin N) :
    ‖∫ s, FF F X n δ Q M' y s ∂(Measure.pi fun _ => mu)‖
      ≤ C * ((u ^ 3)⁻¹) ^ W.card
        * ∏ v ∈ X, (Cs κ M K * (n v).factorial * u ^ (3 - n v)
            * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2)) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  have u0 := c.u0
  have Cs0 : 0 ≤ Cs κ M K := le_trans zero_le_one (Cs_pos c i0)
  have b := norm_split mu (0, 0) (fun v => hvs F v (n v) (wr X δ Q y v)) W M' hM hC
    fun v => hvs_int c _ _ _
  refine b.trans ?_
  set B : Fin N → ℝ := fun v =>
    Cs κ M K * (n v).factorial * u ^ (3 - n v) * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2) with hB
  have B0 : ∀ v, 0 ≤ B v := fun v => by positivity
  have p1 : ∏ v ∈ W, ∫ s, ‖hvs F v (n v) (wr X δ Q y v) s‖ ∂mu
      ≤ ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ W, B v := by
    rw [mul_comm, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      fun v _ => norm_hvs_le c v _ _
  have p2 : ∏ v ∈ univ \ W, ‖∫ s, hvs F v (n v) (wr X δ Q y v) s ∂mu‖ ≤ ∏ v ∈ X \ W, B v := by
    have e : ∏ v ∈ X \ W, ‖∫ s, hvs F v (n v) (wr X δ Q y v) s ∂mu‖
        = ∏ v ∈ univ \ W, ‖∫ s, hvs F v (n v) (wr X δ Q y v) s ∂mu‖ := by
      refine prod_subset (sdiff_subset_sdiff (subset_univ _) Subset.rfl) fun v hv1 hv2 => ?_
      have vX : v ∉ X := fun cc => hv2 (mem_sdiff.2 ⟨cc, (mem_sdiff.1 hv1).2⟩)
      rw [n0 v vX, wr_out X δ Q y vX, F00 c, norm_one]
    rw [← e]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv' => ?_
    obtain ⟨vX, vW⟩ := mem_sdiff.1 hv'
    have n1 : n v ≠ 0 := by have := hi v vX vW; omega
    have := norm_fs c v (n v) (wr X δ Q y v)
    rwa [if_neg n1, sub_zero] at this
  have q0 : ∀ T : Finset (Fin N), 0 ≤ ∏ v ∈ T, B v := fun T => prod_nonneg fun v _ => B0 v
  refine (mul_le_mul (mul_le_mul_of_nonneg_left p1 C0) p2 (prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg C0 (mul_nonneg (by positivity) (q0 _)))).trans (le_of_eq ?_)
  change _ = C * ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ X, B v
  rw [← prod_sdiff WX]
  ring

/-- `Tz` after the Gaussian representation. -/
lemma represent {δ : ℝ} (δ0 : 0 < δ) (δu : 9 * δ ≤ u ^ 2) (X : Finset (Fin N)) (n : Fin N → ℕ)
    (n0 : ∀ v ∉ X, n v = 0) (Q : Fin N → Fin N → ℂ) (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q)
    (θ : Sym2 (Fin N) → ℝ) (H : Finset (Sym2 (Fin N))) :
    Tz F X n Q θ H
      = ∑ H' ∈ (F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ X)).powerset,
          ∫ y, (∫ s, FF F X n δ Q (Mf F θ H H') y s ∂(Measure.pi fun _ => mu)) ∂(πy N) := by
  set E := F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ X) with hE
  have iF : ∀ H', Integrable (Function.uncurry fun s y => FF F X n δ Q (Mf F θ H H') y s)
      ((Measure.pi fun _ : Fin N => mu).prod (πy N)) := by
    intro H'
    have bM : ∀ s, ‖Mf F θ H H' s‖ ≤ α ^ H.card * ∏ e ∈ H', (|θ e| * α) := by
      intro s
      unfold Mf
      rw [norm_mul, norm_prod, norm_prod, ← prod_const]
      refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => c.edge.bd e s)
        (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_) (prod_nonneg fun _ _ => norm_nonneg _)
        (prod_nonneg fun _ _ => c.edge.α0)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (c.edge.bd e s) (abs_nonneg _)
    exact FF_int c X n δ0 δu hQ _ (Mf_meas c θ H H') n0 bM
  have pt : ∀ s : Fin N → ℝ × ℝ, fT F X n Q θ H s
      = ∑ H' ∈ E.powerset, ∫ y, FF F X n δ Q (Mf F θ H H') y s ∂(πy N) := by
    intro s
    set z : Fin N → ℂ := fun v => F.ζ v (s v) with hz
    set cc : ℂ := (∏ v, F.ρ v (s v)) * ∏ v ∈ X, z v ^ n v with hcc
    have e1 : ∀ H' y, FF F X n δ Q (Mf F θ H H') y s
        = cc * Mf F θ H H' s * cexp (∑ v, z v * wr X δ Q y v) := by
      intro H' y
      rw [FF_eq F X n n0]
      simp only [hcc, hz]
      ring
    simp only [e1, integral_const_mul, realise X δ0 sym z]
    have e2 : fT F X n Q θ H s = cc * cexp ((1 / 2) * ∑ u ∈ X, ∑ v ∈ X, Q u v * z u * z v)
        * (∏ e ∈ H, F.R e s) * ∏ e ∈ E, (1 + (θ e : ℂ) * F.R e s) := rfl
    rw [e2, prod_one_add, mul_sum]
    refine sum_congr rfl fun H' _ => ?_
    unfold Mf
    ring
  have iy : ∀ H', Integrable (fun s => ∫ y, FF F X n δ Q (Mf F θ H H') y s ∂(πy N))
      (Measure.pi fun _ => mu) := fun H' => (iF H').integral_prod_left
  unfold Tz
  rw [integral_congr_ae (Eventually.of_forall pt), integral_finsetSum _ fun H' _ => iy H']
  exact sum_congr rfl fun H' _ => integral_integral_swap (iF H')

end

end

end BoundedDegree.Local.Core.Shift
