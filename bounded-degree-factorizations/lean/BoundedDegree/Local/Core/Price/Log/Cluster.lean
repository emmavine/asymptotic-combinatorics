module

public import BoundedDegree.Local.Polymers.Cluster
public import Mathlib

@[expose] public section

/-!
# Interpolation cluster expansion for a complex pair interaction `exp (½ ζᵀQζ) ∏ (1 + R_e)`
-/

namespace BoundedDegree.Local.Core.PLog

open BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys

open Finset Complex MeasureTheory
open scoped Real Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Type*} [MeasurableSpace S]

/-- The data: site measure, density, site variable, edge factors, graph. -/
structure Sys (V S : Type*) [Fintype V] [MeasurableSpace S] where
  μ : Measure S
  [fin : IsFiniteMeasure μ]
  ρ : V → S → ℂ
  s0 : S
  ζ : V → S → ℂ
  R : Sym2 V → (V → S) → ℂ
  G : SimpleGraph V
  α : ℝ
  κ : ℝ
  mρ : ∀ v, Measurable (ρ v)
  mζ : ∀ v, Measurable (ζ v)
  mR : ∀ e, Measurable (R e)
  hR : ∀ e x, ‖R e x‖ ≤ α
  hα : 0 ≤ α
  hκ : 0 < κ
  int : ∀ v, Integrable (fun s => ‖ρ v s‖ * Real.exp (κ * ‖ζ v s‖ ^ 2)) μ
  one : ∀ v, ∫ s, ρ v s ∂μ = 1

attribute [instance] Sys.fin

variable (D : Sys V S)

/-- The edges of `G` inside `A`. -/
def Sys.E (A : Finset V) : Finset (Sym2 V) := D.G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ A

/-- The integrand. -/
def Sys.f (A : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V)) (x : V → S) : ℂ :=
  (∏ v, D.ρ v (x v)) * (∏ v ∈ A, D.ζ v (x v) ^ n v)
    * cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, Q u v * D.ζ u (x u) * D.ζ v (x v))
    * (∏ e ∈ H, D.R e x) * ∏ e ∈ D.E A, (1 + (θ e : ℂ) * D.R e x)

def Sys.T (A : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V)) : ℂ :=
  ∫ x, D.f A n Q θ H x ∂(Measure.pi fun _ => D.μ)

/-! ## Domination -/

/-- The dominating function. -/
def Sys.dom (x : V → S) : ℝ := ∏ v, ‖D.ρ v (x v)‖ * Real.exp (D.κ * ‖D.ζ v (x v)‖ ^ 2)

lemma Sys.dom_int : Integrable D.dom (Measure.pi fun _ => D.μ) :=
  Integrable.fintype_prod (μ := fun _ => D.μ) (f := fun v s => ‖D.ρ v s‖ * Real.exp (D.κ * ‖D.ζ v s‖ ^ 2))
    fun v => D.int v

def Sys.Cst (A : Finset V) (n : V → ℕ) (H : Finset (Sym2 V)) : ℝ :=
  (∏ v ∈ A, ((n v).factorial * Real.exp (1 / (2 * D.κ)) : ℝ)) * D.α ^ H.card * (1 + D.α) ^ (D.E A).card

lemma Sys.norm_f_le' {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (A : Finset V) (n : V → ℕ) (H : Finset (Sym2 V))
    (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (hQ : Op δ Q) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (x : V → S) :
    ‖D.f A n Q θ H x‖ ≤ D.Cst A n H * D.dom x := by
  unfold Sys.Cst
  have h1 : ‖∏ v ∈ A, D.ζ v (x v) ^ n v‖ ≤ (∏ v ∈ A, ((n v).factorial * Real.exp (1 / (2 * D.κ)) : ℝ))
      * ∏ v ∈ A, Real.exp (D.κ / 2 * ‖D.ζ v (x v)‖ ^ 2) := by
    rw [norm_prod, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    rw [norm_pow]
    exact pow_le_exp_sq D.hκ _ _ (norm_nonneg _)
  have h2 : ‖cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, Q u v * D.ζ u (x u) * D.ζ v (x v))‖
      ≤ ∏ v ∈ A, Real.exp (D.κ / 2 * ‖D.ζ v (x v)‖ ^ 2) := by
    rw [← Real.exp_sum, ← mul_sum]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    have := quad_le hδ hQ A fun v => D.ζ v (x v)
    have h5 := mul_le_mul_of_nonneg_right hδκ
      (sum_nonneg (s := A) fun v _ => sq_nonneg ‖D.ζ v (x v)‖)
    norm_num
    linarith
  have h3 : ∏ v ∈ A, Real.exp (D.κ / 2 * ‖D.ζ v (x v)‖ ^ 2) * Real.exp (D.κ / 2 * ‖D.ζ v (x v)‖ ^ 2)
      ≤ ∏ v, Real.exp (D.κ * ‖D.ζ v (x v)‖ ^ 2) := by
    have e : ∀ v, Real.exp (D.κ / 2 * ‖D.ζ v (x v)‖ ^ 2) * Real.exp (D.κ / 2 * ‖D.ζ v (x v)‖ ^ 2)
        = Real.exp (D.κ * ‖D.ζ v (x v)‖ ^ 2) := fun v => by rw [← Real.exp_add]; congr 1; ring
    simp only [e, ← Real.exp_sum]
    refine Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => ?_)
    have := D.hκ
    positivity
  have h4 : ‖∏ e ∈ H, D.R e x‖ ≤ D.α ^ H.card := by
    rw [norm_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => D.hR e x
  have h5 : ‖∏ e ∈ D.E A, (1 + (θ e : ℂ) * D.R e x)‖ ≤ (1 + D.α) ^ (D.E A).card := by
    rw [norm_prod, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ e).1]
    have := mul_le_mul (hθ e).2 (D.hR e x) (norm_nonneg _) zero_le_one
    linarith
  have hα := D.hα
  unfold Sys.f Sys.dom
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_prod, prod_mul_distrib]
  have key : ‖∏ v ∈ A, D.ζ v (x v) ^ n v‖
        * ‖cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, Q u v * D.ζ u (x u) * D.ζ v (x v))‖
      ≤ (∏ v ∈ A, ((n v).factorial * Real.exp (1 / (2 * D.κ)) : ℝ))
          * ∏ v, Real.exp (D.κ * ‖D.ζ v (x v)‖ ^ 2) := by
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc, ← prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have P0 : (0 : ℝ) ≤ ∏ v, ‖D.ρ v (x v)‖ := prod_nonneg fun _ _ => norm_nonneg _
  have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left key P0) h4 (norm_nonneg _) (by positivity))
    h5 (norm_nonneg _) (by positivity)
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
  simp only [prod_mul_distrib]
  ring

lemma Sys.norm_f_le {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (A : Finset V) (n : V → ℕ) (H : Finset (Sym2 V)) :
    ∃ C : ℝ, ∀ Q θ, Op δ Q → (∀ e, 0 ≤ θ e ∧ θ e ≤ 1) → ∀ x, ‖D.f A n Q θ H x‖ ≤ C * D.dom x :=
  ⟨_, D.norm_f_le' hδ hδκ A n H⟩

lemma Sys.meas_f (A : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V)) :
    Measurable (D.f A n Q θ H) := by
  have mz : ∀ v : V, Measurable fun x : V → S => D.ζ v (x v) := fun v => (D.mζ _).comp (measurable_pi_apply v)
  have mr : ∀ v : V, Measurable fun x : V → S => D.ρ v (x v) := fun v => (D.mρ v).comp (measurable_pi_apply v)
  have mR := D.mR
  unfold Sys.f
  fun_prop

lemma Sys.integrable_f {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (A : Finset V) (n : V → ℕ)
    (H : Finset (Sym2 V)) {Q θ} (hQ : Op δ Q) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) :
    Integrable (D.f A n Q θ H) (Measure.pi fun _ => D.μ) := by
  obtain ⟨C, hC⟩ := D.norm_f_le hδ hδκ A n H
  exact (D.dom_int.const_mul C).mono' (D.meas_f ..).aestronglyMeasurable
    (Filter.Eventually.of_forall (hC Q θ hQ hθ))

lemma Sys.continuous_T {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (A : Finset V) (n : V → ℕ)
    (H : Finset (Sym2 V)) {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (Q : P → V → V → ℂ) (θ : P → Sym2 V → ℝ) (cQ : ∀ u v, Continuous fun p => Q p u v)
    (cθ : ∀ e, Continuous fun p => θ p e) (hQ : ∀ p, Op δ (Q p)) (hθ : ∀ p e, 0 ≤ θ p e ∧ θ p e ≤ 1) :
    Continuous fun p => D.T A n (Q p) (θ p) H := by
  obtain ⟨C, hC⟩ := D.norm_f_le hδ hδκ A n H
  refine continuous_of_dominated (fun p => (D.meas_f ..).aestronglyMeasurable)
    (fun p => Filter.Eventually.of_forall (hC _ _ (hQ p) (hθ p))) (D.dom_int.const_mul C)
    (Filter.Eventually.of_forall fun x => ?_)
  unfold Sys.f
  fun_prop

/-! ## Interpolation -/

/-! ## The clusters -/

/-- One growth step. -/
def Sys.K (D : Sys V S) (B : Finset V) (X : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ)
    (H : Finset (Sym2 V)) : ℂ :=
  if B ⊆ X then D.T X n Q θ H else
    ∑ u ∈ X, ∑ v ∈ (B \ X).attach,
      ∫ s in (0:ℝ)..1,
        (Q u v.1 * Sys.K D B (insert v.1 X) (bump n u v.1) (cut X (cl s) Q) (cutE X (cl s) θ) H
          + if D.G.Adj u v.1 then
              (θ s(u, v.1) : ℂ) * Sys.K D B (insert v.1 X) n (cut X (cl s) Q)
                (Function.update (cutE X (cl s) θ) s(u, v.1) 0) (insert s(u, v.1) H)
            else 0)
termination_by (B \ X).card
decreasing_by
  all_goals
    have hv := v.2
    refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun h => ?_⟩
    exact (mem_sdiff.1 (h hv)).2 (mem_insert_self _ _)

/-- The integrand of a growth step. -/
def Sys.step (B X : Finset V) (n : V → ℕ) (Q : V → V → ℂ) (θ : Sym2 V → ℝ) (H : Finset (Sym2 V))
    (u v : V) (s : ℝ) : ℂ :=
  Q u v * D.K B (insert v X) (bump n u v) (cut X (cl s) Q) (cutE X (cl s) θ) H
    + if D.G.Adj u v then
        (θ s(u, v) : ℂ) * D.K B (insert v X) n (cut X (cl s) Q)
          (Function.update (cutE X (cl s) θ) s(u, v) 0) (insert s(u, v) H)
      else 0

lemma Sys.K_base {B X : Finset V} (h : B ⊆ X) (n Q θ H) : D.K B X n Q θ H = D.T X n Q θ H := by
  rw [Sys.K, if_pos h]

lemma Sys.K_step {B X : Finset V} (h : ¬B ⊆ X) (n Q θ H) :
    D.K B X n Q θ H = ∑ u ∈ X, ∑ v ∈ B \ X, ∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s := by
  rw [Sys.K, if_neg h]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_attach (B \ X) (fun v => ∫ s in (0:ℝ)..1, D.step B X n Q θ H u v s)]
  rfl

lemma Sys.continuous_K {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (B : Finset V) :
    ∀ (k : ℕ) (X : Finset V), (B \ X).card = k → ∀ (n : V → ℕ) (H : Finset (Sym2 V))
      (P : Type) [TopologicalSpace P] [FirstCountableTopology P] (Q : P → V → V → ℂ) (θ : P → Sym2 V → ℝ),
      (∀ u v, Continuous fun p => Q p u v) → (∀ e, Continuous fun p => θ p e) → (∀ p, Op δ (Q p)) →
      (∀ p e, 0 ≤ θ p e ∧ θ p e ≤ 1) → Continuous fun p => D.K B X n (Q p) (θ p) H := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X hk n H P _ _ Q θ cQ cθ hQ hθ
    by_cases h : B ⊆ X
    · simp only [D.K_base h]
      exact D.continuous_T hδ hδκ X n H Q θ cQ cθ hQ hθ
    · simp only [D.K_step h]
      refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v hv => ?_
      have hlt : (B \ insert v X).card < k := by
        rw [← hk]
        refine card_lt_card ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun h => ?_⟩
        exact (mem_sdiff.1 (h hv)).2 (mem_insert_self _ _)
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      have c1 : ∀ u' v', Continuous fun p : P × ℝ => cut X (cl p.2) (Q p.1) u' v' := fun u' v' =>
        continuous_cut X (continuous_cl.comp continuous_snd) (Q := fun p : P × ℝ => Q p.1)
          (fun a b => (cQ a b).comp continuous_fst) u' v'
      have c2 : ∀ e, Continuous fun p : P × ℝ => cutE X (cl p.2) (θ p.1) e := fun e =>
        continuous_cutE X (continuous_cl.comp continuous_snd) (θ := fun p : P × ℝ => θ p.1)
          (fun a => (cθ a).comp continuous_fst) e
      have o1 : ∀ p : P × ℝ, Op δ (cut X (cl p.2) (Q p.1)) := fun p =>
        (hQ p.1).cut X (cl_nonneg _) (cl_le _)
      have o2 : ∀ (p : P × ℝ) e, 0 ≤ cutE X (cl p.2) (θ p.1) e ∧ cutE X (cl p.2) (θ p.1) e ≤ 1 :=
        fun p e => cutE_mem (cl_nonneg _) (cl_le _) (hθ p.1) e
      have c3 : ∀ e0 e, Continuous fun p : P × ℝ => Function.update (cutE X (cl p.2) (θ p.1)) e0 0 e := by
        intro e0 e
        rcases eq_or_ne e e0 with rfl | hne
        · simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne hne]; exact c2 e
      unfold Sys.step Function.uncurry
      refine (((cQ u v).comp continuous_fst).mul
        (ih _ hlt _ rfl _ _ (P × ℝ) _ _ c1 c2 o1 o2)).add ?_
      split_ifs
      · exact (Complex.continuous_ofReal.comp ((cθ _).comp continuous_fst)).mul
          (ih _ hlt _ rfl _ _ (P × ℝ) _ _ c1 (c3 _) o1 fun p e => update_mem (o2 p) _ e)
      · exact continuous_const

lemma Sys.continuous_step {δ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ ≤ D.κ) (B X : Finset V) (n : V → ℕ)
    {Q : V → V → ℂ} {θ : Sym2 V → ℝ} (H : Finset (Sym2 V)) (hQ : Op δ Q)
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (u v : V) : Continuous (D.step B X n Q θ H u v) := by
  have c1 : ∀ u' v', Continuous fun p : ℝ => cut X (cl p) Q u' v' := fun u' v' =>
    continuous_cut X continuous_cl (Q := fun _ : ℝ => Q) (fun a b => continuous_const) u' v'
  have c2 : ∀ e, Continuous fun p : ℝ => cutE X (cl p) θ e := fun e =>
    continuous_cutE X continuous_cl (θ := fun _ : ℝ => θ) (fun a => continuous_const) e
  have o1 : ∀ p : ℝ, Op δ (cut X (cl p) Q) := fun p => hQ.cut X (cl_nonneg _) (cl_le _)
  have o2 : ∀ (p : ℝ) e, 0 ≤ cutE X (cl p) θ e ∧ cutE X (cl p) θ e ≤ 1 :=
    fun p e => cutE_mem (cl_nonneg _) (cl_le _) hθ e
  have c3 : ∀ e0 e, Continuous fun p : ℝ => Function.update (cutE X (cl p) θ) e0 0 e := by
    intro e0 e
    rcases eq_or_ne e e0 with rfl | hne
    · simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne hne]; exact c2 e
  unfold Sys.step
  refine (continuous_const.mul
    (D.continuous_K hδ hδκ B _ _ rfl _ _ ℝ _ _ c1 c2 o1 o2)).add ?_
  split_ifs
  · exact continuous_const.mul
      (D.continuous_K hδ hδκ B _ _ rfl _ _ ℝ _ _ c1 (c3 _) o1 fun p e => update_mem (o2 p) _ e)
  · exact continuous_const

end

end BoundedDegree.Local.Core.PLog
