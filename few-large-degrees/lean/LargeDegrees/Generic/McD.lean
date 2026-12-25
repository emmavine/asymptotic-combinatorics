module

public import Mathlib

@[expose] public section

/-!
# Bounded differences on a product of Borel sets

`μ = ⨂ μ i` is a product of probability measures, `μ i` is carried by `S i`, and `G` changes by at most `c i` when the
coordinate `i` changes *inside the product of the `S i`*. Then `G - ∫ G` is sub-Gaussian: the exponential moment is at
most `exp (t² ∑ c i² / 8)`, and the variance is at most `∑ c i² / 4`. The last part treats complex functions and
restrictions of a product measure to a product set.
-/

namespace LargeDegrees.Generic

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

/-- Inside the product of the `S i`, changing the coordinate `i` changes `G` by at most `c i`. -/
def BoundedDiffOn {ι : Type*} {α : ι → Type*} {E : Type*} [NormedAddCommGroup E] (S : ∀ i, Set (α i))
    (G : (∀ i, α i) → E) (c : ι → ℝ) : Prop :=
  ∀ (i : ι) (x y : ∀ i, α i), (∀ j, x j ∈ S j) → (∀ j, y j ∈ S j) → (∀ j, j ≠ i → x j = y j) → ‖G x - G y‖ ≤ c i

namespace McD

/-- Changing the coordinate `i` changes `f` by at most `c i`. -/
def BD {ι : Type*} {α : ι → Type*} {E : Type*} [NormedAddCommGroup E] (f : (∀ i, α i) → E) (c : ι → ℝ) : Prop :=
  ∀ (i : ι) (x y : ∀ i, α i), (∀ j, j ≠ i → x j = y j) → ‖f x - f y‖ ≤ c i

lemma BD.norm_sub_le {ι : Type*} [Fintype ι] {α : ι → Type*} {E : Type*} [NormedAddCommGroup E]
    {f : (∀ i, α i) → E} {c : ι → ℝ} (h : BD f c) (x y : ∀ i, α i) : ‖f x - f y‖ ≤ ∑ i, c i := by
  classical
  have key : ∀ s : Finset ι, ‖f x - f (s.piecewise y x)‖ ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have h1 : ‖f (s.piecewise y x) - f ((insert a s).piecewise y x)‖ ≤ c a := by
        refine h a _ _ fun j hj => ?_
        simp [Finset.piecewise, hj]
      rw [Finset.sum_insert ha]
      have := norm_sub_le_norm_sub_add_norm_sub (f x) (f (s.piecewise y x)) (f ((insert a s).piecewise y x))
      linarith
  simpa using key Finset.univ

lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (h : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by simpa using h x)

lemma sq_le_exp_add_exp_neg (y : ℝ) : y ^ 2 ≤ exp y + exp (-y) - 2 := by
  have key : ∀ z : ℝ, 0 ≤ z → z ^ 2 ≤ exp z + exp (-z) - 2 := by
    intro z hz
    have h1 : z / 2 ≤ Real.sinh (z / 2) := Real.self_le_sinh_iff.2 (by linarith)
    rw [Real.sinh_eq] at h1
    have h2 : exp z = exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : exp (-z) = exp (-(z / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : exp (z / 2) * exp (-(z / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [h2, h3]
    nlinarith
  rcases le_total 0 y with h | h
  · exact key y h
  · have := key (-y) (by linarith)
    rw [neg_neg, neg_sq] at this
    linarith

/-- The exponential moment, for differences bounded everywhere, with indices in `Fin N`. -/
lemma mgf_fin {N : ℕ} : ∀ {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, α i) → ℝ),
    Measurable f → ∀ c : Fin N → ℝ, (∀ i, 0 ≤ c i) → BD f c → ∀ t : ℝ,
      ∫ x, exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤ exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  induction N with
  | zero =>
    intro α _ μ _ f hf c _ _ t
    have hconst : ∀ x, f x = f isEmptyElim := fun x => congrArg f (Subsingleton.elim _ _)
    simp [hconst]
  | succ N ih =>
    intro α _ μ _ f hf c hc hbd t
    set e := MeasurableEquiv.piFinSuccAbove α 0 with he
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm e
    set ν := Measure.pi fun j : Fin N => μ (Fin.succAbove 0 j)
    have hFm : Measurable fun p => f (e.symm p) := hf.comp e.symm.measurable
    have hne : Nonempty (∀ i, α i) := by
      have : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
      infer_instance
    obtain ⟨x₀⟩ := hne
    set C := |f x₀| + ∑ i, c i with hC
    have hfC : ∀ x, |f x| ≤ C := by
      intro x
      have h1 := hbd.norm_sub_le x x₀
      have h2 := abs_sub_abs_le_abs_sub (f x) (f x₀)
      rw [Real.norm_eq_abs] at h1
      linarith
    set g : (∀ j : Fin N, α (Fin.succAbove 0 j)) → ℝ := fun r => ∫ a, f (e.symm (a, r)) ∂μ 0
    have hgm : Measurable g :=
      (hFm.stronglyMeasurable.integral_prod_left' (μ := μ 0)).measurable
    have hint : ∀ r, Integrable (fun a => f (e.symm (a, r))) (μ 0) := fun r =>
      integrable_of_abs_le (hFm.comp measurable_prodMk_right) C fun a => hfC _
    have hgC : ∀ r, |g r| ≤ C := by
      intro r
      have := norm_integral_le_of_norm_le_const (μ := μ 0) (C := C)
        (ae_of_all _ fun a => show ‖f (e.symm (a, r))‖ ≤ C by simpa using hfC _)
      simpa [g] using this
    have hgbd : BD g (fun i => c (Fin.succAbove 0 i)) := by
      intro i r r' h
      have hpt : ∀ a, ‖f (e.symm (a, r)) - f (e.symm (a, r'))‖ ≤ c (Fin.succAbove 0 i) := by
        intro a
        refine hbd (Fin.succAbove 0 i) _ _ fun j hj => ?_
        rcases Fin.eq_self_or_eq_succAbove 0 j with rfl | ⟨k, rfl⟩
        · change Fin.insertNth 0 a r 0 = Fin.insertNth 0 a r' 0
          simp
        · have hk : k ≠ i := fun hk => hj (by rw [hk])
          change Fin.insertNth 0 a r ((0 : Fin (N+1)).succAbove k)
            = Fin.insertNth 0 a r' ((0 : Fin (N+1)).succAbove k)
          simpa only [Fin.insertNth_apply_succAbove] using h k hk
      have := norm_integral_le_of_norm_le_const (μ := μ 0) (ae_of_all _ hpt)
      rw [integral_sub (hint r) (hint r')] at this
      simpa [g] using this
    set m := ∫ y, f y ∂Measure.pi μ with hm
    have hmg : m = ∫ r, g r ∂ν := by
      rw [hm, ← hmp.integral_comp' f]
      exact integral_prod_symm _ (integrable_of_abs_le hFm C fun p => hfC _)
    have hexpC : ∀ x, |exp (t * (f x - m))| ≤ exp (|t| * (C + |m|)) := by
      intro x
      rw [abs_exp, exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hfC x])) (abs_nonneg _)
    have hinner : ∀ r, ∫ a, exp (t * (f (e.symm (a, r)) - m)) ∂μ 0
        ≤ exp (c 0 ^ 2 * t ^ 2 / 8) * exp (t * (g r - m)) := by
      intro r
      set h := fun a => f (e.symm (a, r)) with hh
      have hhm : Measurable h := hFm.comp measurable_prodMk_right
      have hbelow : BddBelow (Set.range h) :=
        ⟨-C, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (hfC _)).1⟩
      have : Nonempty (α 0) := nonempty_of_isProbabilityMeasure (μ 0)
      have hmem : ∀ a, h a ∈ Set.Icc (⨅ b, h b) ((⨅ b, h b) + c 0) := by
        intro a
        refine ⟨ciInf_le hbelow a, ?_⟩
        have : h a - c 0 ≤ ⨅ b, h b := by
          refine le_ciInf fun b => ?_
          have : ‖h a - h b‖ ≤ c 0 := by
            refine hbd 0 _ _ fun j hj => ?_
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            change Fin.insertNth 0 a r ((0 : Fin (N+1)).succAbove k)
              = Fin.insertNth 0 b r ((0 : Fin (N+1)).succAbove k)
            simp only [Fin.insertNth_apply_succAbove]
          linarith [(abs_le.1 this).2]
        linarith
      have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ 0) hhm.aemeasurable (ae_of_all _ hmem)
      have hmgf := hsg.mgf_le t
      have hcoe : (((‖(⨅ b, h b) + c 0 - ⨅ b, h b‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (c 0 / 2) ^ 2 := by
        push_cast
        rw [add_sub_cancel_left, Real.norm_of_nonneg (hc 0)]
      rw [hcoe] at hmgf
      have hsplit : ∀ a, exp (t * (h a - m))
          = exp (t * (g r - m)) * exp (t * (h a - ∫ b, h b ∂μ 0)) := by
        intro a
        rw [← exp_add]
        congr 1
        show t * (h a - m) = t * (g r - m) + t * (h a - g r)
        ring
      change ∫ a, exp (t * (h a - m)) ∂μ 0 ≤ _
      simp_rw [hsplit]
      rw [integral_const_mul, mul_comm (exp (c 0 ^ 2 * t ^ 2 / 8))]
      refine mul_le_mul_of_nonneg_left (hmgf.trans_eq ?_) (exp_pos _).le
      congr 1
      ring
    have hih := ih (fun j => μ (Fin.succAbove 0 j)) g hgm _ (fun i => hc _) hgbd t
    rw [← hmg] at hih
    have hprodint : Integrable (fun p => exp (t * (f (e.symm p) - m))) ((μ 0).prod ν) :=
      integrable_of_abs_le (by fun_prop) _ fun p => hexpC _
    have hgint : Integrable (fun r => exp (t * (g r - m))) ν := by
      refine integrable_of_abs_le (by fun_prop) (exp (|t| * (C + |m|))) fun r => ?_
      rw [abs_exp, exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hgC r])) (abs_nonneg _)
    calc ∫ x, exp (t * (f x - m)) ∂Measure.pi μ
        = ∫ p, exp (t * (f (e.symm p) - m)) ∂(μ 0).prod ν :=
          (hmp.integral_comp' fun x => exp (t * (f x - m))).symm
      _ = ∫ r, ∫ a, exp (t * (f (e.symm (a, r)) - m)) ∂μ 0 ∂ν := integral_prod_symm _ hprodint
      _ ≤ ∫ r, exp (c 0 ^ 2 * t ^ 2 / 8) * exp (t * (g r - m)) ∂ν :=
          integral_mono hprodint.integral_prod_right (hgint.const_mul _) hinner
      _ = exp (c 0 ^ 2 * t ^ 2 / 8) * ∫ r, exp (t * (g r - m)) ∂ν := integral_const_mul _ _
      _ ≤ exp (c 0 ^ 2 * t ^ 2 / 8) * exp (t ^ 2 * (∑ i, c (Fin.succAbove 0 i) ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left hih (exp_pos _).le
      _ = exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
          rw [← exp_add, Fin.sum_univ_succAbove _ 0]; congr 1; ring

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- The same for any finite set of indices. -/
lemma mgf_fintype (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, α i) → ℝ)
    (hf : Measurable f) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hbd : BD f c) (t : ℝ) :
    ∫ x, exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤ exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  have h := mgf_fin (fun i => μ (e i)) (fun x => f (MeasurableEquiv.piCongrLeft α e x))
    (hf.comp (MeasurableEquiv.measurable _)) (fun i => c (e i)) (fun i => hc _) (by
      intro i x y hxy
      refine hbd (e i) _ _ fun j hj => ?_
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      exact hxy k fun hk => hj (by rw [hk])) t
  rw [hmp.integral_comp' f, hmp.integral_comp' (fun x => exp (t * (f x - ∫ y, f y ∂Measure.pi μ))),
    e.sum_comp (fun i => c i ^ 2)] at h
  exact h

/-! ### Reduction to differences bounded everywhere -/

section Retract

variable (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {S : ∀ i, Set (α i)}

lemma ae_mem (hμ : ∀ i, ∀ᵐ a ∂μ i, a ∈ S i) : ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ∈ S i :=
  ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (hμ i)

/-- A function with bounded differences on the product of the `S i` agrees there with a measurable function whose
differences are bounded everywhere. -/
lemma exists_extension {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (hS : ∀ i, MeasurableSet (S i))
    (hμ : ∀ i, ∀ᵐ a ∂μ i, a ∈ S i) {G : (∀ i, α i) → E} (hG : Measurable G) {c : ι → ℝ}
    (h : BoundedDiffOn S G c) :
    ∃ f : (∀ i, α i) → E, Measurable f ∧ BD f c ∧ (∀ i, 0 ≤ c i) ∧ (∀ x, (∀ i, x i ∈ S i) → f x = G x) ∧
      G =ᵐ[Measure.pi μ] f := by
  classical
  have hne : ∀ i, ∃ a, a ∈ S i := fun i => (hμ i).exists
  choose a₀ ha₀ using hne
  set r : (∀ i, α i) → ∀ i, α i := fun x i => if x i ∈ S i then x i else a₀ i with hr
  have hrS : ∀ x i, r x i ∈ S i := fun x i => by
    simp only [hr]; split_ifs with h1
    · exact h1
    · exact ha₀ i
  have hrm : Measurable r := by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun a : α i => if a ∈ S i then a else a₀ i :=
      Measurable.ite (hS i) measurable_id measurable_const
    exact h1.comp (measurable_pi_apply i)
  have hrid : ∀ x, (∀ i, x i ∈ S i) → r x = x := fun x hx => funext fun i => if_pos (hx i)
  refine ⟨fun x => G (r x), hG.comp hrm, ?_, ?_, fun x hx => congrArg G (hrid x hx), ?_⟩
  · intro i x y hxy
    refine h i _ _ (hrS x) (hrS y) fun j hj => ?_
    simp only [hr, hxy j hj]
  · intro i
    have := h i a₀ a₀ ha₀ ha₀ fun _ _ => rfl
    simpa using this
  · filter_upwards [ae_mem μ hμ] with x hx
    rw [hrid x hx]

end Retract

end McD

open McD

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

section Main

variable (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {S : ∀ i, Set (α i)}
  (hS : ∀ i, MeasurableSet (S i)) (hμ : ∀ i, ∀ᵐ a ∂μ i, a ∈ S i)

include hS hμ

/-- A function with bounded differences on the product set is almost surely bounded, hence integrable. -/
theorem BoundedDiffOn.exists_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {G : (∀ i, α i) → E} (hG : Measurable G) {c : ι → ℝ} (h : BoundedDiffOn S G c) :
    ∃ C : ℝ, ∀ᵐ x ∂Measure.pi μ, ‖G x‖ ≤ C := by
  obtain ⟨f, _, hbd, _, _, hae⟩ := exists_extension μ hS hμ hG h
  have : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨x₀⟩ : Nonempty (∀ i, α i) := inferInstance
  refine ⟨‖f x₀‖ + ∑ i, c i, ?_⟩
  filter_upwards [hae] with x hx
  rw [hx]
  have h1 := hbd.norm_sub_le x x₀
  have h2 := norm_le_norm_add_norm_sub' (f x) (f x₀)
  linarith

/-- **McDiarmid, exponential moment.** -/
theorem mcdiarmid_mgf {G : (∀ i, α i) → ℝ} (hG : Measurable G) {c : ι → ℝ} (h : BoundedDiffOn S G c) (t : ℝ) :
    ∫ x, exp (t * (G x - ∫ y, G y ∂Measure.pi μ)) ∂Measure.pi μ ≤ exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  obtain ⟨f, hf, hbd, hc, _, hae⟩ := exists_extension μ hS hμ hG h
  refine le_trans (le_of_eq ?_) (mgf_fintype μ f hf c hc hbd t)
  rw [integral_congr_ae hae]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-- **McDiarmid, integrability.** -/
theorem mcdiarmid_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {G : (∀ i, α i) → E} (hG : Measurable G) {c : ι → ℝ} (h : BoundedDiffOn S G c) :
    Integrable G (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := h.exists_bound μ hS hμ hG
  exact Integrable.of_bound hG.aestronglyMeasurable C hC

theorem mcdiarmid_integrable_exp {G : (∀ i, α i) → ℝ} (hG : Measurable G) {c : ι → ℝ} (h : BoundedDiffOn S G c)
    (t m : ℝ) : Integrable (fun x => exp (t * (G x - m))) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := h.exists_bound μ hS hμ hG
  refine Integrable.of_bound (by fun_prop) (exp (|t| * (C + |m|))) ?_
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, abs_exp, exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by rw [Real.norm_eq_abs] at hx; linarith)) (abs_nonneg _)

/-- **McDiarmid, variance.** -/
theorem mcdiarmid_variance {G : (∀ i, α i) → ℝ} (hG : Measurable G) {c : ι → ℝ} (h : BoundedDiffOn S G c) :
    ∫ x, (G x - ∫ y, G y ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤ (∑ i, c i ^ 2) / 4 := by
  set m := ∫ y, G y ∂Measure.pi μ with hm
  set A := ∑ i, c i ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  set X := ∫ x, (G x - m) ^ 2 ∂Measure.pi μ with hX
  -- for every small `t`
  have key : ∀ t : ℝ, 0 < t → t ^ 2 * A / 8 ≤ 1 → X ≤ A / 4 + t ^ 2 * (A ^ 2 / 32) := by
    intro t ht hs
    have hI1 := mcdiarmid_integrable_exp μ hS hμ hG h t m
    have hI2 := mcdiarmid_integrable_exp μ hS hμ hG h (-t) m
    have h1 := mcdiarmid_mgf μ hS hμ hG h t
    have h2 := mcdiarmid_mgf μ hS hμ hG h (-t)
    rw [← hm] at h1 h2
    have hpt : ∀ x, t ^ 2 * (G x - m) ^ 2 ≤ exp (t * (G x - m)) + exp (-t * (G x - m)) - 2 := by
      intro x
      have hc := sq_le_exp_add_exp_neg (t * (G x - m))
      rw [neg_mul]
      linarith [mul_pow t (G x - m) 2]
    have hle : t ^ 2 * X ≤ 2 * exp (t ^ 2 * A / 8) - 2 := by
      rw [hX, ← integral_const_mul]
      calc ∫ x, t ^ 2 * (G x - m) ^ 2 ∂Measure.pi μ
          ≤ ∫ x, (exp (t * (G x - m)) + exp (-t * (G x - m)) - 2) ∂Measure.pi μ :=
            integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
              ((hI1.add hI2).sub (integrable_const _)) (ae_of_all _ hpt)
        _ = (∫ x, exp (t * (G x - m)) ∂Measure.pi μ) + (∫ x, exp (-t * (G x - m)) ∂Measure.pi μ) - 2 := by
            rw [integral_sub (f := fun x => exp (t * (G x - m)) + exp (-t * (G x - m))) (hI1.add hI2)
              (integrable_const _), integral_add hI1 hI2]
            simp
        _ ≤ _ := by rw [neg_sq] at h2; linarith
    have hu0 : 0 ≤ t ^ 2 * A / 8 := by positivity
    have hexp : exp (t ^ 2 * A / 8) ≤ 1 + t ^ 2 * A / 8 + (t ^ 2 * A / 8) ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := t ^ 2 * A / 8) (by rwa [abs_of_nonneg hu0])
      linarith [(abs_le.1 this).2]
    have ht2 : 0 < t ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ ht2
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set D := A / 8 + A ^ 2 / 32 / ε + 1 with hD
  have hD0 : 0 < D := by positivity
  have hsq : (Real.sqrt D⁻¹) ^ 2 = D⁻¹ := Real.sq_sqrt (inv_pos.2 hD0).le
  refine (key (Real.sqrt D⁻¹) (Real.sqrt_pos.2 (inv_pos.2 hD0)) ?_).trans ?_
  · rw [hsq, mul_div_assoc, inv_mul_le_iff₀ hD0, mul_one, hD]
    have : 0 ≤ A ^ 2 / 32 / ε := by positivity
    linarith
  · rw [hsq]
    have : D⁻¹ * (A ^ 2 / 32) ≤ ε := by
      rw [inv_mul_le_iff₀ hD0]
      have h1 : A ^ 2 / 32 = A ^ 2 / 32 / ε * ε := by field_simp
      have h2 : A ^ 2 / 32 / ε ≤ D := by rw [hD]; linarith [div_nonneg hA0 (by norm_num : (0:ℝ) ≤ 8)]
      calc A ^ 2 / 32 = A ^ 2 / 32 / ε * ε := h1
        _ ≤ D * ε := mul_le_mul_of_nonneg_right h2 hε.le
    linarith

end Main

/-! ### Complex functions -/

section Cplx

lemma BoundedDiffOn.re {S : ∀ i, Set (α i)} {V : (∀ i, α i) → ℂ} {c : ι → ℝ} (h : BoundedDiffOn S V c) :
    BoundedDiffOn S (fun x => (V x).re) c := fun i x y hx hy hxy => by
  rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (h i x y hx hy hxy)

lemma BoundedDiffOn.im {S : ∀ i, Set (α i)} {V : (∀ i, α i) → ℂ} {c : ι → ℝ} (h : BoundedDiffOn S V c) :
    BoundedDiffOn S (fun x => (V x).im) c := fun i x y hx hy hxy => by
  rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (h i x y hx hy hxy)

lemma McD.norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * (1 + exp z.re) := by
  have hconv : Convex ℝ {w : ℂ | w.re ≤ max 0 z.re} := convex_halfSpace_re_le _
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.exp) (f' := Complex.exp)
    (C := 1 + exp z.re) (x := 0) (y := z) (fun w _ => (Complex.hasDerivAt_exp w).hasDerivWithinAt)
    (fun w hw => by
      rw [Complex.norm_exp]
      refine (exp_le_exp.2 hw).trans ?_
      rcases max_cases 0 z.re with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · rw [exp_zero]; linarith [exp_pos z.re]
      · linarith) (by simp) (by simp)
  rw [Complex.exp_zero, sub_zero] at h
  linarith

variable (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {S : ∀ i, Set (α i)}
  (hS : ∀ i, MeasurableSet (S i)) (hμ : ∀ i, ∀ᵐ a ∂μ i, a ∈ S i)

include hS hμ

theorem mcdiarmid_variance_complex {V : (∀ i, α i) → ℂ} (hV : Measurable V) {c : ι → ℝ} (h : BoundedDiffOn S V c) :
    ∫ x, ‖V x - ∫ y, V y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤ (∑ i, c i ^ 2) / 2 := by
  have hint := mcdiarmid_integrable μ hS hμ hV h
  set m := ∫ y, V y ∂Measure.pi μ with hm
  have hre : m.re = ∫ y, (V y).re ∂Measure.pi μ := (integral_re hint).symm
  have him : m.im = ∫ y, (V y).im ∂Measure.pi μ := (integral_im hint).symm
  have h1 := mcdiarmid_variance μ hS hμ (Complex.measurable_re.comp hV) h.re
  have h2 := mcdiarmid_variance μ hS hμ (Complex.measurable_im.comp hV) h.im
  simp only [Function.comp_apply] at h1 h2
  rw [← hre] at h1
  rw [← him] at h2
  obtain ⟨C, hC⟩ := h.exists_bound μ hS hμ hV
  have hsq : ∀ (f : (∀ i, α i) → ℝ) (a : ℝ), Measurable f → (∀ x, |f x| ≤ ‖V x‖) →
      Integrable (fun x => (f x - a) ^ 2) (Measure.pi μ) := by
    intro f a hf hle
    refine Integrable.of_bound (by fun_prop) ((C + |a|) ^ 2) ?_
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hle x])) 2
  have i1 := hsq (fun x => (V x).re) m.re (Complex.measurable_re.comp hV) fun x => Complex.abs_re_le_norm _
  have i2 := hsq (fun x => (V x).im) m.im (Complex.measurable_im.comp hV) fun x => Complex.abs_im_le_norm _
  calc ∫ x, ‖V x - m‖ ^ 2 ∂Measure.pi μ
      = ∫ x, (((V x).re - m.re) ^ 2 + ((V x).im - m.im) ^ 2) ∂Measure.pi μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
    _ = _ := integral_add i1 i2
    _ ≤ _ := by linarith

/-- The fluctuation of `exp V`: against a factor `u` of modulus at most `1`, `exp (V - ∫ V)` may be replaced by `1`. -/
theorem norm_integral_mul_cexp_sub_one_le {V u : (∀ i, α i) → ℂ} (hV : Measurable V) (hu : ∀ x, ‖u x‖ ≤ 1)
    {c : ι → ℝ} (h : BoundedDiffOn S V c) (hA : ∑ i, c i ^ 2 ≤ 1) :
    ‖∫ x, u x * (Complex.exp (V x - ∫ y, V y ∂Measure.pi μ) - 1) ∂Measure.pi μ‖ ≤ 2 * √(∑ i, c i ^ 2) := by
  have hint := mcdiarmid_integrable μ hS hμ hV h
  set m := ∫ y, V y ∂Measure.pi μ with hm
  have hre : m.re = ∫ y, (V y).re ∂Measure.pi μ := (integral_re hint).symm
  set A := ∑ i, c i ^ 2 with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 := mcdiarmid_variance_complex μ hS hμ hV h
  have h2 := mcdiarmid_mgf μ hS hμ (Complex.measurable_re.comp hV) h.re 2
  have i2 := mcdiarmid_integrable_exp μ hS hμ (Complex.measurable_re.comp hV) h.re 2 m.re
  simp only [Function.comp_apply] at h2 i2
  rw [← hre] at h2
  rw [← hm] at h1
  have h3 : exp (2 ^ 2 * A / 8) ≤ 7 / 4 := by
    have h4 : (2 : ℝ) ^ 2 * A / 8 ≤ 1 / 2 := by linarith
    have h5 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2) (by rw [abs_of_pos] <;> norm_num)
    have h6 := (abs_le.1 h5).2
    have h7 := exp_le_exp.2 h4
    refine h7.trans ?_
    norm_num at h6 ⊢
    linarith
  have h2' := h2.trans h3
  obtain ⟨C, hC⟩ := h.exists_bound μ hS hμ hV
  have i1 : Integrable (fun x => ‖V x - m‖ ^ 2) (Measure.pi μ) := by
    refine Integrable.of_bound (by fun_prop) ((C + ‖m‖) ^ 2) ?_
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  -- for every `k > 0`
  have key : ∀ k : ℝ, 0 < k →
      ‖∫ x, u x * (Complex.exp (V x - m) - 1) ∂Measure.pi μ‖ ≤ k * A / 4 + (11 / 4) / k := by
    intro k hk
    have hpt : ∀ x, ‖u x * (Complex.exp (V x - m) - 1)‖
        ≤ k / 2 * ‖V x - m‖ ^ 2 + 1 / k * (1 + exp (2 * ((V x).re - m.re))) := by
      intro x
      rw [norm_mul]
      have e1 := McD.norm_cexp_sub_one_le (V x - m)
      have e2 : ‖u x‖ * ‖Complex.exp (V x - m) - 1‖ ≤ 1 * (‖V x - m‖ * (1 + exp (V x - m).re)) :=
        mul_le_mul (hu x) e1 (norm_nonneg _) zero_le_one
      refine e2.trans ?_
      have e3 : exp (2 * ((V x).re - m.re)) = exp (V x - m).re ^ 2 := by
        rw [← Real.exp_nat_mul, Complex.sub_re]; norm_num
      rw [e3, one_mul]
      set a := ‖V x - m‖
      set b := exp (V x - m).re
      have e4 : k / 2 * a ^ 2 + 1 / k * (1 + b ^ 2) - a * (1 + b)
          = (k * a - (1 + b)) ^ 2 / (2 * k) + (1 - b) ^ 2 / (2 * k) := by field_simp; ring
      have e5 : 0 ≤ (k * a - (1 + b)) ^ 2 / (2 * k) + (1 - b) ^ 2 / (2 * k) := by positivity
      linarith
    have i3 : Integrable (fun x => 1 / k * (1 + exp (2 * ((V x).re - m.re)))) (Measure.pi μ) :=
      ((integrable_const (1 : ℝ)).add i2).const_mul _
    refine (norm_integral_le_of_norm_le ((i1.const_mul (k / 2)).add i3) (ae_of_all _ hpt)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (i1.const_mul _) i3, integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) i2]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    have e6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ k / 2)
    have e7 := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 1 / k)
    have e8 : (11 / 4) / k = 1 / k * 1 + 1 / k * (7 / 4) := by ring
    rw [e8]
    linarith
  rcases hA0.eq_or_lt with hz | hpos
  · rw [← hz, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key ((11 / 4) / ε) (by positivity)
    rw [← hz, mul_zero, zero_div, zero_add] at this
    rw [zero_add]
    refine this.trans (le_of_eq ?_)
    field_simp
  · have hs : 0 < √A := Real.sqrt_pos.2 hpos
    have hs2 : √A * √A = A := Real.mul_self_sqrt hA0
    refine (key (3 / √A) (by positivity)).trans ?_
    have e1 : 3 / √A * A / 4 = 3 / 4 * √A := by
      nth_rw 2 [← hs2]; field_simp
    have e2 : 11 / 4 / (3 / √A) = 11 / 12 * √A := by field_simp; norm_num
    rw [e1, e2]
    linarith

end Cplx

/-! ### Conditioning a product measure on a product set -/

section Cond

variable (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)] {S : ∀ i, Set (α i)}

/-- A product measure conditioned on a product set is the product of the conditioned measures. -/
theorem cond_pi (hS : ∀ i, MeasurableSet (S i)) :
    (Measure.pi ρ)[|Set.univ.pi S] = Measure.pi fun i => (ρ i)[|S i] := by
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [cond_apply (MeasurableSet.univ_pi hS), ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  simp_rw [cond_apply (hS _)]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inr (measure_ne_top _ _)

lemma integral_cond_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Measure Ω)
    (C : Set Ω) (F : Ω → E) : ∫ x, F x ∂P[|C] = (P.real C)⁻¹ • ∫ x in C, F x ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real]

/-- Steps (B1) and (B2): on a product set `C`, `exp V` may be replaced by `exp m`, `m` the mean of `V` over `C`. -/
theorem norm_setIntegral_mul_cexp_sub_le (hS : ∀ i, MeasurableSet (S i)) (hρ : ∀ i, ρ i (S i) ≠ 0)
    {V u : (∀ i, α i) → ℂ} (hV : Measurable V) (hum : Measurable u) (hu : ∀ x, ‖u x‖ ≤ 1)
    {c : ι → ℝ} (h : BoundedDiffOn S V c) (hA : ∑ i, c i ^ 2 ≤ 1) {m : ℂ}
    (hm : m = ((Measure.pi ρ).real (Set.univ.pi S))⁻¹ • ∫ x in Set.univ.pi S, V x ∂Measure.pi ρ) :
    ‖(∫ x in Set.univ.pi S, u x * Complex.exp (V x) ∂Measure.pi ρ)
        - Complex.exp m * ∫ x in Set.univ.pi S, u x ∂Measure.pi ρ‖
      ≤ (Measure.pi ρ).real (Set.univ.pi S) * (‖Complex.exp m‖ * (2 * √(∑ i, c i ^ 2))) := by
  have hpr : ∀ i, IsProbabilityMeasure ((ρ i)[|S i]) := fun i => cond_isProbabilityMeasure (hρ i)
  have hmem : ∀ i, ∀ᵐ a ∂(ρ i)[|S i], a ∈ S i := fun i => ae_cond_mem (hS i)
  set C := Set.univ.pi S with hC
  set p := (Measure.pi ρ).real C with hp
  have hp0 : p ≠ 0 := by
    rw [hp, Measure.real, hC, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_ne_zero_iff]
    exact fun i _ => ENNReal.toReal_ne_zero.2 ⟨hρ i, measure_ne_top _ _⟩
  have hppos : 0 < p := lt_of_le_of_ne measureReal_nonneg hp0.symm
  have hset : ∀ F : (∀ i, α i) → ℂ, ∫ x in C, F x ∂Measure.pi ρ
      = p • ∫ x, F x ∂Measure.pi fun i => (ρ i)[|S i] := by
    intro F
    rw [← cond_pi ρ hS, integral_cond_eq, smul_smul, mul_inv_cancel₀ hp0, one_smul]
  have hm' : m = ∫ x, V x ∂Measure.pi fun i => (ρ i)[|S i] := by
    rw [hm, hset, smul_smul, inv_mul_cancel₀ hp0, one_smul]
  have key := norm_integral_mul_cexp_sub_one_le (fun i => (ρ i)[|S i]) hS hmem hV hu h hA
  rw [← hm'] at key
  obtain ⟨B, hB⟩ := h.exists_bound (fun i => (ρ i)[|S i]) hS hmem hV
  have iu : Integrable u (Measure.pi fun i => (ρ i)[|S i]) :=
    Integrable.of_bound hum.aestronglyMeasurable 1 (ae_of_all _ hu)
  have iuV : Integrable (fun x => u x * Complex.exp (V x)) (Measure.pi fun i => (ρ i)[|S i]) := by
    refine Integrable.of_bound (by fun_prop) (1 * exp B) ?_
    filter_upwards [hB] with x hx
    rw [norm_mul, Complex.norm_exp]
    exact mul_le_mul (hu x) (exp_le_exp.2 ((Complex.re_le_norm _).trans hx)) (exp_pos _).le zero_le_one
  have e1 : (∫ x, u x * Complex.exp (V x) ∂Measure.pi fun i => (ρ i)[|S i])
      - Complex.exp m * ∫ x, u x ∂Measure.pi (fun i => (ρ i)[|S i])
      = Complex.exp m * ∫ x, u x * (Complex.exp (V x - m) - 1) ∂Measure.pi fun i => (ρ i)[|S i] := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub iuV (iu.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [Complex.exp_sub]
    field_simp [Complex.exp_ne_zero m]
  rw [hset, hset, mul_smul_comm, ← smul_sub, e1, norm_smul, norm_mul, Real.norm_of_nonneg hppos.le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (norm_nonneg _)) hppos.le

end Cond

/-- The case of independent standard normal variables on the cube `|g a| ≤ M`. -/
theorem gaussian_box_cexp_sub_le {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) {V u : (ι → ℝ) → ℂ}
    (hV : Measurable V) (hum : Measurable u) (hu : ∀ x, ‖u x‖ ≤ 1) {c : ι → ℝ}
    (h : ∀ (a : ι) (g g' : ι → ℝ), (∀ b, |g b| ≤ M) → (∀ b, |g' b| ≤ M) → (∀ b, b ≠ a → g b = g' b) →
      ‖V g - V g'‖ ≤ c a) (hA : ∑ a, c a ^ 2 ≤ 1) {m : ℂ}
    (hm : m = ((Measure.pi fun _ : ι => gaussianReal 0 1).real {g | ∀ a, |g a| ≤ M})⁻¹ •
      ∫ g in {g | ∀ a, |g a| ≤ M}, V g ∂Measure.pi fun _ : ι => gaussianReal 0 1) :
    ‖(∫ g in {g | ∀ a, |g a| ≤ M}, u g * Complex.exp (V g) ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        - Complex.exp m * ∫ g in {g | ∀ a, |g a| ≤ M}, u g ∂Measure.pi fun _ : ι => gaussianReal 0 1‖
      ≤ (Measure.pi fun _ : ι => gaussianReal 0 1).real {g | ∀ a, |g a| ≤ M} *
        (‖Complex.exp m‖ * (2 * √(∑ a, c a ^ 2))) := by
  have hC : {g : ι → ℝ | ∀ a, |g a| ≤ M} = Set.univ.pi fun _ => Set.Icc (-M) M := by
    ext g; simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have hpos : gaussianReal 0 1 (Set.Icc (-M) M) ≠ 0 := by
    intro h0
    have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
    linarith
  rw [hC] at hm ⊢
  exact norm_setIntegral_mul_cexp_sub_le (fun _ : ι => gaussianReal 0 1) (S := fun _ => Set.Icc (-M) M)
    (fun _ => measurableSet_Icc) (fun _ => hpos) hV hum hu
    (fun a g g' hg hg' hgg => h a g g' (fun b => abs_le.2 (hg b)) (fun b => abs_le.2 (hg' b)) hgg) hA hm

end LargeDegrees.Generic
