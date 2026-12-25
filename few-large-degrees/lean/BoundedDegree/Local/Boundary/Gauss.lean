module

public import BoundedDegree.Local.Polymers.Gaussian

@[expose] public section

/-!
# Lemma IX.2: the matching sum with monomers `1 - (row sum)`

`Z = Σ_π ∏_{fixed} (1 - Σ_k M_ik) ∏_{pairs} M_ik` over involutions `π`. With `M = R Rᵀ` and `f = R g`
(`g` standard Gaussian), `e^{-1ᵀM1/2} E ∏_{i ∈ T}(1+f_i) ∏_all e^{-f_i}` satisfies the same recursion as
the matching sum on `T` (one integration by parts, no shift of the Gaussian variable).
-/

namespace BoundedDegree.Local.Boundary

open Finset Complex MeasureTheory ProbabilityTheory Real
open BoundedDegree.Local.Polymers
open scoped Classical ComplexConjugate

noncomputable section

local notation "γ" => BoundedDegree.Local.Polymers.γ

variable {n : ℕ}

/-! ## The matching sum -/

def Inv (T : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun pe => (∀ i, pe (pe i) = i) ∧ ∀ i ∉ T, pe i = i

def wg (M : Fin n → Fin n → ℝ) (ϖ : Fin n → ℝ) (i k : Fin n) : ℝ := if k = i then ϖ i else √(M i k)

def Zm (M : Fin n → Fin n → ℝ) (ϖ : Fin n → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ pe ∈ Inv T, ∏ i ∈ T, wg M ϖ i (pe i)

lemma mem_Inv {T : Finset (Fin n)} {pe : Equiv.Perm (Fin n)} :
    pe ∈ Inv T ↔ (∀ i, pe (pe i) = i) ∧ ∀ i ∉ T, pe i = i := by simp [Inv]

lemma Zm_empty (M : Fin n → Fin n → ℝ) (ϖ : Fin n → ℝ) : Zm M ϖ ∅ = 1 := by
  have e : Inv (∅ : Finset (Fin n)) = {1} := by
    ext pe
    simp only [mem_Inv, notMem_empty, not_false_eq_true, forall_const, mem_singleton]
    constructor
    · exact fun h => Equiv.ext fun i => by simp [h.2 i]
    · rintro rfl; simp
  simp [Zm, e]

lemma Inv_image {T : Finset (Fin n)} {pe : Equiv.Perm (Fin n)} (h : pe ∈ Inv T) {i : Fin n} (hi : i ∈ T) :
    pe i ∈ T := by
  rw [mem_Inv] at h
  by_contra hc
  have h1 := h.2 _ hc
  rw [h.1] at h1
  exact hc (h1 ▸ hi)

lemma Zm_rec (M : Fin n → Fin n → ℝ) (ϖ : Fin n → ℝ) (hs : ∀ i k, M i k = M k i) (h0 : ∀ i k, 0 ≤ M i k)
    {T : Finset (Fin n)} {a : Fin n} (ha : a ∉ T) :
    Zm M ϖ (insert a T) = ϖ a * Zm M ϖ T + ∑ b ∈ T, M a b * Zm M ϖ (T.erase b) := by
  unfold Zm
  rw [← sum_fiberwise_of_maps_to (s := Inv (insert a T)) (t := insert a T) (g := fun pe => pe a)
    (fun pe h => Inv_image h (mem_insert_self a T)), sum_insert ha]
  congr 1
  · have e : (Inv (insert a T)).filter (fun pe => pe a = a) = Inv T := by
      ext pe
      simp only [mem_filter, mem_Inv, mem_insert, not_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun i hi => ?_⟩
        by_cases h : i = a
        · rw [h]; exact h3
        · exact h2 i ⟨h, hi⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun i hi => h2 i hi.2⟩, h2 a ha⟩
    rw [e, mul_sum]
    refine sum_congr rfl fun pe h => ?_
    rw [prod_insert ha, (mem_Inv.1 h).2 a ha, wg, if_pos rfl]
  · refine sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun e => ha (e ▸ hb)
    have hae : a ∉ T.erase b := fun h => ha (mem_of_mem_erase h)
    have hbe : b ∉ T.erase b := notMem_erase b T
    rw [mul_sum]
    refine sum_bij' (fun pe _ => pe * Equiv.swap a b) (fun pe _ => pe * Equiv.swap a b) ?_ ?_ ?_ ?_ ?_
    · intro pe h
      rw [mem_filter, mem_Inv] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hb' : pe b = a := by rw [← h3, h1]
      have hfix : ∀ i, i ≠ a → i ≠ b → pe i ≠ a ∧ pe i ≠ b := by
        intro i ia ib
        constructor
        · intro e; apply ib; rw [← h1 i, e, h3]
        · intro e; apply ia; rw [← h1 i, e, hb']
      rw [mem_Inv]
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        by_cases ia : i = a
        · subst ia; simp [hb', h3]
        by_cases ib : i = b
        · subst ib; simp [hb', h3]
        rw [Equiv.swap_apply_of_ne_of_ne ia ib, Equiv.swap_apply_of_ne_of_ne (hfix i ia ib).1 (hfix i ia ib).2, h1]
      · simp only [Equiv.Perm.mul_apply]
        by_cases ia : i = a
        · subst ia; simp [hb']
        by_cases ib : i = b
        · subst ib; simp [h3]
        rw [Equiv.swap_apply_of_ne_of_ne ia ib]
        refine h2 i fun hc => hi ?_
        rcases mem_insert.1 hc with h | h
        · exact absurd h ia
        · exact mem_erase.2 ⟨ib, h⟩
    · intro pe h
      rw [mem_Inv] at h
      obtain ⟨h1, h2⟩ := h
      have fa : pe a = a := h2 a hae
      have fb : pe b = b := h2 b hbe
      have hfix : ∀ i, i ≠ a → i ≠ b → pe i ≠ a ∧ pe i ≠ b := by
        intro i ia ib
        constructor
        · intro e; apply ia; rw [← h1 i, e, fa]
        · intro e; apply ib; rw [← h1 i, e, fb]
      rw [mem_filter, mem_Inv]
      refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, by simp [fb]⟩
      · simp only [Equiv.Perm.mul_apply]
        by_cases ia : i = a
        · subst ia; simp [fa, fb]
        by_cases ib : i = b
        · subst ib; simp [fa, fb]
        rw [Equiv.swap_apply_of_ne_of_ne ia ib, Equiv.swap_apply_of_ne_of_ne (hfix i ia ib).1 (hfix i ia ib).2, h1]
      · rw [mem_insert, not_or] at hi
        have ib : i ≠ b := fun e => hi.2 (e ▸ hb)
        simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hi.1 ib]
        exact h2 i fun h => hi.2 (mem_of_mem_erase h)
    · intro pe _
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro pe _
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro pe h
      rw [mem_filter, mem_Inv] at h
      obtain ⟨⟨h1, -⟩, h3⟩ := h
      have hb' : pe b = a := by rw [← h3, h1]
      rw [prod_insert ha, ← mul_prod_erase T _ hb]
      have e1 : wg M ϖ a (pe a) = √(M a b) := by rw [h3, wg, if_neg hab.symm]
      have e2 : wg M ϖ b (pe b) = √(M a b) := by rw [hb', wg, if_neg hab, hs]
      rw [e1, e2, ← mul_assoc, Real.mul_self_sqrt (h0 _ _)]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have ib := (mem_erase.1 hi).1
      have ia : i ≠ a := fun e => hae (e ▸ hi)
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ia ib]

/-! ## Gaussian integration by parts -/

def Grow (f : ℝ → ℂ) : Prop := Continuous f ∧ ∃ A B : ℝ, ∀ t, ‖f t‖ ≤ A * Real.exp (B * |t|)

lemma int_exp_abs (B : ℝ) : Integrable (fun t => Real.exp (B * |t|)) γ := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) B
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-B)
  refine (h1.add h2).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [Pi.add_apply]
  rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [h, show B * -t = -B * t by ring]; exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma Grow.integrable {f : ℝ → ℂ} (h : Grow f) : Integrable f γ := by
  obtain ⟨c, A, B, hb⟩ := h
  exact ((int_exp_abs B).const_mul A).mono' c.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma grow_bound_nonneg {f : ℝ → ℂ} {A B : ℝ} (h : ∀ t, ‖f t‖ ≤ A * Real.exp (B * |t|)) : 0 ≤ A := by
  have h0 := (norm_nonneg _).trans (h 0)
  simpa using h0

lemma Grow.mul {f g : ℝ → ℂ} (hf : Grow f) (hg : Grow g) : Grow (fun t => f t * g t) := by
  obtain ⟨c, A, B, hb⟩ := hf
  obtain ⟨c', A', B', hb'⟩ := hg
  refine ⟨c.mul c', A * A', B + B', fun t => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  calc ‖f t‖ * ‖g t‖ ≤ (A * Real.exp (B * |t|)) * (A' * Real.exp (B' * |t|)) :=
        mul_le_mul (hb t) (hb' t) (norm_nonneg _) ((norm_nonneg _).trans (hb t))
    _ = _ := by ring

lemma Grow.add {f g : ℝ → ℂ} (hf : Grow f) (hg : Grow g) : Grow (fun t => f t + g t) := by
  obtain ⟨c, A, B, hb⟩ := hf
  obtain ⟨c', A', B', hb'⟩ := hg
  have h0 := grow_bound_nonneg hb
  have h0' := grow_bound_nonneg hb'
  refine ⟨c.add c', A + A', max B B', fun t => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  refine add_le_add ((hb t).trans ?_) ((hb' t).trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) h0
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))) h0'

lemma grow_const (c : ℂ) : Grow (fun _ => c) := ⟨continuous_const, ‖c‖, 0, fun t => by simp⟩

lemma grow_id : Grow (fun t => (t : ℂ)) := by
  refine ⟨continuous_ofReal, 1, 1, fun t => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

lemma grow_cexp (c d : ℂ) : Grow (fun t : ℝ => cexp (c + d * t)) := by
  refine ⟨by fun_prop, Real.exp c.re, ‖d‖, fun t => ?_⟩
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.add_re]
  have : (d * t).re ≤ ‖d‖ * |t| := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith

lemma grow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, Grow (f i)) :
    Grow (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction with
  | empty => simpa using grow_const 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma grow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, Grow (f i)) :
    Grow (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction with
  | empty => simpa using grow_const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma ibp (f f' : ℝ → ℂ) (hd : ∀ t, HasDerivAt f (f' t) t) (hf : Grow f) (hf' : Grow f') :
    ∫ t, (t : ℂ) * f t ∂γ = ∫ t, f' t ∂γ := by
  have conv : ∀ h : ℝ → ℂ, Integrable h γ → Integrable (fun y : ℝ => cexp (-(y : ℂ) ^ 2 / 2) * h y) := by
    intro h hh
    rw [BoundedDegree.Local.Polymers.γ, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hh
    refine (hh.const_mul ((√(2 * π) : ℝ) : ℂ)).congr (Filter.Eventually.of_forall fun y => ?_)
    have s0 : (√(2 * π) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
      exact_mod_cast this.ne'
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal, Complex.real_smul, NNReal.coe_one, mul_one, sub_zero]
    push_cast
    field_simp
  have htf : Grow (fun t => (t : ℂ) * f t) := grow_id.mul hf
  have i1 := conv _ hf.integrable
  have i2 := conv _ hf'.integrable
  have i3 := conv _ htf.integrable
  have der : ∀ y : ℝ, HasDerivAt (fun y : ℝ => cexp (-(y : ℂ) ^ 2 / 2) * f y)
      (cexp (-(y : ℂ) ^ 2 / 2) * f' y - cexp (-(y : ℂ) ^ 2 / 2) * ((y : ℂ) * f y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 / 2) (-(y : ℂ)) y := by
      have h := (((hasDerivAt_id (y : ℂ)).pow 2).neg.div_const 2).comp_ofReal
      simp only [id, Pi.neg_apply, Pi.pow_apply] at h
      refine h.congr_deriv ?_
      norm_num; ring
    exact (h1.cexp.mul (hd y)).congr_deriv (by ring)
  have z := integral_eq_zero_of_hasDerivAt_of_integrable der (i2.sub i3) i1
  rw [integral_sub i2 i3, sub_eq_zero] at z
  rw [integral_γ_density, integral_γ_density, z]

/-! ## The Gaussian side -/

abbrev μg (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => γ

def ff (R : Fin n → Fin n → ℂ) (g : Fin n → ℝ) (i : Fin n) : ℂ := ∑ k, R i k * g k

def Fg (R : Fin n → Fin n → ℂ) (T : Finset (Fin n)) (g : Fin n → ℝ) : ℂ :=
  (∏ i ∈ T, (1 + ff R g i)) * cexp (-∑ i, ff R g i)

def PG (m : ℕ) (F : (Fin m → ℝ) → ℂ) : Prop :=
  Continuous F ∧ ∃ A B : ℝ, 0 ≤ A ∧ ∀ g, ‖F g‖ ≤ A * ∏ k, Real.exp (B * |g k|)

lemma PG.integrable {m : ℕ} {F : (Fin m → ℝ) → ℂ} (h : PG m F) : Integrable F (μg m) := by
  obtain ⟨c, A, B, -, hb⟩ := h
  refine ((Integrable.fintype_prod (f := fun _ : Fin m => fun t => Real.exp (B * |t|))
    fun _ => int_exp_abs B).const_mul A).mono' c.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma norm_ff_le (R : Fin n → Fin n → ℂ) (g : Fin n → ℝ) (i : Fin n) :
    ‖ff R g i‖ ≤ (∑ k, ‖R i k‖) * ∑ k, |g k| := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun k => ‖R i k‖) (fun _ _ => norm_nonneg _)
    (mem_univ k)) (abs_nonneg _)

lemma Fg_PG (R : Fin n → Fin n → ℂ) (T : Finset (Fin n)) : PG n (Fg R T) := by
  refine ⟨by unfold Fg ff; fun_prop, 1, ∑ i ∈ T, ∑ k, ‖R i k‖ + ∑ i, ∑ k, ‖R i k‖, zero_le_one, fun g => ?_⟩
  rw [one_mul, ← Real.exp_sum, ← mul_sum, add_mul, Real.exp_add, Fg, norm_mul, norm_prod, sum_mul, Real.exp_sum]
  have G0 : 0 ≤ ∑ k, |g k| := sum_nonneg fun _ _ => abs_nonneg _
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_) ?_ (norm_nonneg _)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one, add_comm]
    exact le_trans (by linarith [norm_ff_le R g i]) (Real.add_one_le_exp _)
  · rw [Complex.norm_exp, Real.exp_le_exp, sum_mul]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_ff_le R g i)

/-- Integration by parts in one coordinate. -/
lemma ibp_F {m : ℕ} (R : Fin (m + 1) → Fin (m + 1) → ℂ) (T : Finset (Fin (m + 1))) (k : Fin (m + 1)) :
    ∫ g, (g k : ℂ) * Fg R T g ∂(μg (m + 1))
      = ∑ b ∈ T, R b k * ∫ g, Fg R (T.erase b) g ∂(μg (m + 1))
        - (∑ i, R i k) * ∫ g, Fg R T g ∂(μg (m + 1)) := by
  have split : ∀ F : (Fin (m + 1) → ℝ) → ℂ, Integrable F (μg (m + 1)) →
      ∫ g, F g ∂(μg (m + 1)) = ∫ y, ∫ t, F (Fin.insertNth k t y) ∂γ ∂(μg m)
        ∧ Integrable (fun y => ∫ t, F (Fin.insertNth k t y) ∂γ) (μg m) := by
    intro F hF
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) k).symm _
    have h1 := mp.integral_comp' F
    have h2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
    refine ⟨?_, h2.integral_prod_right⟩
    rw [show μg (m + 1) = Measure.pi (fun _ : Fin (m + 1) => γ) from rfl, ← h1]
    exact integral_prod_symm _ h2
  have hg : PG (m + 1) (fun g => (g k : ℂ) * Fg R T g) := by
    obtain ⟨c, A, B, A0, hb⟩ := Fg_PG R T
    refine ⟨(continuous_ofReal.comp (continuous_apply k)).mul c, A, B + 1, A0, fun g => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |g k| ≤ ∏ i, Real.exp (|g i|) := by
      rw [← Real.exp_sum]
      refine le_trans ?_ (Real.add_one_le_exp _)
      have := single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (mem_univ k)
      linarith
    calc |g k| * ‖Fg R T g‖ ≤ (∏ i, Real.exp (|g i|)) * (A * ∏ i, Real.exp (B * |g i|)) :=
          mul_le_mul h1 (hb g) (norm_nonneg _) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = A * ∏ i, Real.exp ((B + 1) * |g i|) := by
          rw [mul_left_comm, ← prod_mul_distrib]
          congr 1
          refine prod_congr rfl fun i _ => ?_
          rw [← Real.exp_add]; congr 1; ring
  obtain ⟨e0, i0⟩ := split _ hg.integrable
  obtain ⟨eT, iT⟩ := split _ (Fg_PG R T).integrable
  have eb := fun b => split _ (Fg_PG R (T.erase b)).integrable
  rw [e0, eT]
  simp only [fun b => (eb b).1]
  have key : ∀ y : Fin m → ℝ, ∫ t, ((Fin.insertNth k t y : Fin (m + 1) → ℝ) k : ℂ) * Fg R T (Fin.insertNth k t y) ∂γ
      = ∑ b ∈ T, R b k * ∫ t, Fg R (T.erase b) (Fin.insertNth k t y) ∂γ
        - (∑ i, R i k) * ∫ t, Fg R T (Fin.insertNth k t y) ∂γ := by
    intro y
    set c : Fin (m + 1) → ℂ := fun i => ∑ l : Fin m, R i (k.succAbove l) * y l with hc
    have ef : ∀ (t : ℝ) i, ff R (Fin.insertNth k t y) i = c i + R i k * t := by
      intro t i
      rw [ff, Fin.sum_univ_succAbove _ k, add_comm]
      simp [hc]
    have eF : ∀ (S : Finset (Fin (m + 1))) (t : ℝ), Fg R S (Fin.insertNth k t y)
        = (∏ i ∈ S, (1 + (c i + R i k * t))) * cexp (-(∑ i, c i) + -(∑ i, R i k) * t) := by
      intro S t
      simp only [Fg, ef, sum_add_distrib, ← sum_mul]
      congr 2; ring
    have gl : ∀ i, Grow (fun t : ℝ => 1 + (c i + R i k * t)) := fun i =>
      (grow_const _).add ((grow_const _).add ((grow_const _).mul grow_id))
    have gF : ∀ S, Grow (fun t : ℝ => Fg R S (Fin.insertNth k t y)) := by
      intro S
      simp only [eF]
      exact (grow_prod _ _ fun i _ => gl i).mul (grow_cexp _ _)
    set F' : ℝ → ℂ := fun t => ∑ b ∈ T, R b k * Fg R (T.erase b) (Fin.insertNth k t y)
      - (∑ i, R i k) * Fg R T (Fin.insertNth k t y) with hF'
    have gs : Grow (fun t => ∑ b ∈ T, R b k * Fg R (T.erase b) (Fin.insertNth k t y)) :=
      grow_sum _ _ fun b _ => (grow_const _).mul (gF _)
    have gm : Grow (fun t => (-(∑ i, R i k)) * Fg R T (Fin.insertNth k t y)) := (grow_const _).mul (gF _)
    have gF' : Grow F' := by
      have e : F' = fun t => ∑ b ∈ T, R b k * Fg R (T.erase b) (Fin.insertNth k t y)
          + (-(∑ i, R i k)) * Fg R T (Fin.insertNth k t y) := by
        funext t; simp only [hF', neg_mul, sub_eq_add_neg]
      rw [e]
      exact gs.add gm
    have der : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Fg R T (Fin.insertNth k t y)) (F' t) t := by
      intro t
      simp only [hF', eF]
      have hl : ∀ i ∈ T, HasDerivAt (fun t : ℝ => 1 + (c i + R i k * t)) (R i k) t := by
        intro i _
        have h := (((hasDerivAt_id (t : ℂ)).const_mul (R i k)).const_add (c i)).const_add 1
        rw [mul_one] at h
        exact h.comp_ofReal
      have hp := HasDerivAt.fun_finsetProd hl
      have he : HasDerivAt (fun t : ℝ => cexp (-(∑ i, c i) + -(∑ i, R i k) * t))
          (cexp (-(∑ i, c i) + -(∑ i, R i k) * t) * -(∑ i, R i k)) t := by
        have h := ((hasDerivAt_id (t : ℂ)).const_mul (-(∑ i, R i k))).const_add (-(∑ i, c i))
        rw [mul_one] at h
        exact h.comp_ofReal.cexp
      refine (hp.mul he).congr_deriv ?_
      have e : ∑ b ∈ T, R b k * ((∏ i ∈ T.erase b, (1 + (c i + R i k * t)))
            * cexp (-(∑ i, c i) + -(∑ i, R i k) * t))
          = (∑ b ∈ T, (∏ i ∈ T.erase b, (1 + (c i + R i k * t))) • R b k)
            * cexp (-(∑ i, c i) + -(∑ i, R i k) * t) := by
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [smul_eq_mul]; ring
      rw [e]; ring
    have h := ibp _ F' der (gF T) gF'
    simp only [Fin.insertNth_apply_same]
    rw [h]
    simp only [hF']
    rw [integral_sub gs.integrable ((grow_const _).mul (gF T)).integrable,
      integral_finsetSum _ (fun b _ => ((grow_const (R b k)).mul (gF (T.erase b))).integrable),
      integral_const_mul]
    simp only [integral_const_mul]
  simp only [key]
  rw [integral_sub (integrable_finsetSum _ fun b _ => (eb b).2.const_mul _) (iT.const_mul _),
    integral_finsetSum _ (fun b _ => (eb b).2.const_mul _)]
  simp only [integral_const_mul]

def Wg (R : Fin n → Fin n → ℂ) (T : Finset (Fin n)) : ℂ := ∫ g, Fg R T g ∂(μg n)

lemma Wg_empty (R : Fin n → Fin n → ℂ) (M : Fin n → Fin n → ℝ) (hR : ∀ i l, ∑ k, R i k * R l k = M i l) :
    Wg R ∅ = cexp ((∑ i, ∑ l, M i l : ℝ) / 2) := by
  set s : Fin n → ℂ := fun k => ∑ i, R i k with hs
  have e : ∀ g : Fin n → ℝ, Fg R ∅ g = ∏ k, cexp (-(s k) * g k) := by
    intro g
    rw [Fg, prod_empty, one_mul, ← Complex.exp_sum]
    congr 1
    simp only [ff, hs, neg_mul, sum_neg_distrib, sum_mul]
    rw [sum_comm]
  unfold Wg
  simp only [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun k (t : ℝ) => cexp (-(s k) * t))]
  simp only [int_exp]
  rw [← Complex.exp_sum]
  congr 1
  rw [← sum_div]
  congr 1
  push_cast
  simp only [sq, neg_mul_neg, hs, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => hR i l

lemma Wg_rec (R : Fin n → Fin n → ℂ) (M : Fin n → Fin n → ℝ) (hR : ∀ i l, ∑ k, R i k * R l k = M i l)
    {T : Finset (Fin n)} {a : Fin n} (ha : a ∉ T) :
    Wg R (insert a T) = (1 - ∑ l, M a l : ℝ) * Wg R T + ∑ b ∈ T, (M a b : ℂ) * Wg R (T.erase b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.2; omega⟩
  have hi : ∀ k, Integrable (fun g : Fin (m + 1) → ℝ => (g k : ℂ) * Fg R T g) (μg (m + 1)) := by
    intro k
    have e : (fun g : Fin (m + 1) → ℝ => (g k : ℂ) * Fg R T g)
        = fun g => (g k : ℂ) * (∏ i ∈ T, (1 + ff R g i)) * cexp (-∑ i, ff R g i) := by
      funext g; rw [Fg, mul_assoc]
    obtain ⟨c, A, B, A0, hb⟩ := Fg_PG R T
    refine PG.integrable ⟨(continuous_ofReal.comp (continuous_apply k)).mul c, A, B + 1, A0, fun g => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |g k| ≤ ∏ i, Real.exp (|g i|) := by
      rw [← Real.exp_sum]
      refine le_trans ?_ (Real.add_one_le_exp _)
      have := single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (mem_univ k)
      linarith
    calc |g k| * ‖Fg R T g‖ ≤ (∏ i, Real.exp (|g i|)) * (A * ∏ i, Real.exp (B * |g i|)) :=
          mul_le_mul h1 (hb g) (norm_nonneg _) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = A * ∏ i, Real.exp ((B + 1) * |g i|) := by
          rw [mul_left_comm, ← prod_mul_distrib]
          congr 1
          refine prod_congr rfl fun i _ => ?_
          rw [← Real.exp_add]; congr 1; ring
  have e : ∀ g : Fin (m + 1) → ℝ, Fg R (insert a T) g = Fg R T g + ∑ k, R a k * ((g k : ℂ) * Fg R T g) := by
    intro g
    have h : ∑ k, R a k * ((g k : ℂ) * Fg R T g) = ff R g a * Fg R T g := by
      rw [ff, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [h, Fg, prod_insert ha, Fg]; ring
  unfold Wg
  simp only [e]
  rw [integral_add (Fg_PG R T).integrable (integrable_finsetSum _ fun k _ => (hi k).const_mul _),
    integral_finsetSum _ (fun k _ => (hi k).const_mul _)]
  simp only [integral_const_mul, ibp_F]
  set I : Finset (Fin (m + 1)) → ℂ := fun S => ∫ g, Fg R S g ∂(μg (m + 1)) with hI
  change I T + ∑ k, R a k * (∑ b ∈ T, R b k * I (T.erase b) - (∑ i, R i k) * I T)
    = (1 - ∑ l, M a l : ℝ) * I T + ∑ b ∈ T, (M a b : ℂ) * I (T.erase b)
  have h1 : ∑ k, R a k * ∑ b ∈ T, R b k * I (T.erase b) = ∑ b ∈ T, (M a b : ℂ) * I (T.erase b) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← hR a b, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have h2 : ∑ k, R a k * ((∑ i, R i k) * I T) = ((∑ l, M a l : ℝ) : ℂ) * I T := by
    push_cast
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← hR a i, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, h2]
  push_cast; ring

lemma Zm_eq_Wg (R : Fin n → Fin n → ℂ) (M : Fin n → Fin n → ℝ) (hR : ∀ i l, ∑ k, R i k * R l k = M i l)
    (hs : ∀ i k, M i k = M k i) (h0 : ∀ i k, 0 ≤ M i k) (T : Finset (Fin n)) :
    (Zm M (fun i => 1 - ∑ l, M i l) T : ℂ) = cexp (-((∑ i, ∑ l, M i l : ℝ) / 2)) * Wg R T := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [Zm_empty, Wg_empty R M hR, ← Complex.exp_add]
      simp
    · have ha' : a ∉ T.erase a := notMem_erase a T
      have hlt : T.erase a ⊂ T := erase_ssubset ha
      rw [← insert_erase ha, Zm_rec M _ hs h0 ha', Wg_rec R M hR ha']
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, ih _ hlt, mul_add, mul_sum]
      congr 1
      · push_cast; ring
      · refine sum_congr rfl fun b _ => ?_
        rw [Complex.ofReal_mul, ih _ (lt_of_le_of_lt (erase_subset _ _) hlt)]
        push_cast; ring

/-! ## The bound -/

lemma site_bound {g : ℝ} (g0 : 0 < g) (g1 : g < 1 / 2) (z : ℂ) :
    ‖(1 + z) * cexp (-z)‖ ≤ Real.exp ((1 - g) * ‖z‖ ^ 2 / 2 + 32 * g) := by
  have h1 : ‖(1 + z) * cexp (-z)‖ = ‖1 + z‖ * Real.exp (-z.re) := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
  have z0 := norm_nonneg z
  rcases le_or_gt ‖z‖ 8 with h | h
  · have h2 : ‖1 + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
      have e : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
        ring
      have h3 : ‖1 + z‖ ^ 2 ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) ^ 2 := by
        rw [e, sq (Real.exp _), ← Real.exp_add]
        refine le_trans ?_ (Real.add_one_le_exp _)
        linarith
      exact (abs_le_of_sq_le_sq' h3 (Real.exp_pos _).le).2
    rw [h1]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : g * ‖z‖ ^ 2 ≤ g * 64 := mul_le_mul_of_nonneg_left (by nlinarith) g0.le
    nlinarith
  · have h2 : ‖1 + z‖ ≤ Real.exp ‖z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, add_comm]
      exact Real.add_one_le_exp _
    have h3 : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [h1]
    refine (mul_le_mul h2 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : g * ‖z‖ ^ 2 ≤ (1 / 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right g1.le (sq_nonneg _)
    nlinarith

lemma int_sq {c : ℝ} (c1 : c < 1) :
    ∫ y, Real.exp (c / 2 * y ^ 2) ∂γ = Real.exp (-Real.log (1 - c) / 2) := by
  have h := int_quad (-(c : ℂ)) 0 1 (by
    have e : (1 : ℂ) + -(c : ℂ) * 1 ^ 2 = ((1 - c : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re]; linarith)
  have e : ∀ y : ℝ, cexp (-(c : ℂ) / 2 * (0 + I * 1 * y) ^ 2) = ((Real.exp (c / 2 * y ^ 2) : ℝ) : ℂ) := by
    intro y
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(c : ℂ) / 2 * (y : ℂ) ^ 2) * Complex.I_sq
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  have h2 : (1 : ℂ) + -(c : ℂ) * 1 ^ 2 = ((1 - c : ℝ) : ℂ) := by push_cast; ring
  rw [h2, ← Complex.ofReal_log (by linarith)] at h
  have h3 : cexp (-(c : ℂ) * 0 ^ 2 / (2 * ((1 - c : ℝ) : ℂ))) = 1 := by simp
  rw [h3, mul_one] at h
  exact_mod_cast h

/-- **Lemma IX.2.** -/
theorem match_bound (M : Fin n → Fin n → ℝ) (hs : ∀ i k, M i k = M k i) (h0 : ∀ i k, 0 ≤ M i k)
    (hrow : ∀ i, ∑ k, M i k ≤ 1) {t g : ℝ} (ht : ∑ i, ∑ k, M i k ^ 2 ≤ t) (g0 : 0 < g) (g1 : g < 1 / 2) :
    Zm M (fun i => 1 - ∑ l, M i l) univ
      ≤ Real.exp (-(∑ i, ∑ l, M i l) / 2 + 32 * g * n + Real.log (1 / g) / 2 * √(n * t)) := by
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of M with hA
  have hH : A.IsHermitian := by
    ext i k
    simp [hA, hs k i]
  set b := hH.eigenvectorBasis with hb
  set ν := hH.eigenvalues with hν
  have eig : ∀ k i, ∑ l, M i l * b k l = ν k * b k i := by
    intro k i
    have h := congrFun (hH.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct, hA, hb, hν] using h
  have ob : ∀ k k', ∑ u, b k u * b k' u = if k = k' then 1 else 0 := ortho b
  have ob' : ∀ i l, ∑ k, b k i * b k l = if i = l then (1 : ℝ) else 0 := by
    intro i l
    have h := b.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul,
      conj_trivial] at h
    rw [h]
    simp [PiLp.single_apply, eq_comm]
  have spec : ∀ i l, ∑ k, ν k * b k i * b k l = M i l := by
    intro i l
    have e : ∀ k, ν k * b k i * b k l = ∑ u, M i u * (b k u * b k l) := by
      intro k
      rw [← eig k i, sum_mul]
      exact sum_congr rfl fun u _ => by ring
    simp only [e]
    rw [sum_comm]
    simp only [← mul_sum, ob', mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  -- eigenvalues
  have nu1 : ∀ k, |ν k| ≤ 1 := by
    intro k
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨k, mem_univ _⟩
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |b k i|) hne
    have pos : 0 < |b k i| := by
      rcases (abs_nonneg (b k i)).lt_or_eq with h | h
      · exact h
      exfalso
      have z : ∀ u, b k u = 0 := fun u => abs_eq_zero.1 (le_antisymm (h ▸ hi u (mem_univ _)) (abs_nonneg _))
      have := ob k k
      simp [z] at this
    have h1 : |ν k| * |b k i| ≤ 1 * |b k i| := by
      rw [← abs_mul, ← eig k i, one_mul]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |M i l * b k l| ≤ ∑ l, M i l * |b k i| := by
            refine sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_of_nonneg (h0 _ _)]
            exact mul_le_mul_of_nonneg_left (hi l (mem_univ _)) (h0 _ _)
        _ = (∑ l, M i l) * |b k i| := by rw [sum_mul]
        _ ≤ 1 * |b k i| := mul_le_mul_of_nonneg_right (hrow i) pos.le
        _ = |b k i| := one_mul _
    exact le_of_mul_le_mul_right h1 pos
  have nu2 : ∑ k, ν k ^ 2 ≤ t := by
    refine le_trans (le_of_eq ?_) ht
    have e : ∀ i, ∑ l, M i l ^ 2 = ∑ k, ν k ^ 2 * b k i ^ 2 := by
      intro i
      have h : ∀ l, M i l ^ 2 = ∑ k, ∑ k', (ν k * b k i) * (ν k' * b k' i) * (b k l * b k' l) := by
        intro l
        rw [sq, ← spec i l, sum_mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
      simp only [h]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      simp only [← mul_sum, ob, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      ring
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have h1 : ∑ i, b k i ^ 2 = 1 := by simpa [sq] using ob k k
    rw [← mul_sum, h1, mul_one]
  set ι : Fin n → ℂ := fun k => if 0 ≤ ν k then 1 else I with hι
  set c : Fin n → ℂ := fun k => ι k * (√|ν k| : ℝ) with hc
  set R : Fin n → Fin n → ℂ := fun i k => (b k i : ℝ) * c k with hRd
  have c2 : ∀ k, c k ^ 2 = (ν k : ℂ) := by
    intro k
    have s : ((√|ν k| : ℝ) : ℂ) ^ 2 = ((|ν k| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
    simp only [hc, hι, mul_pow, s]
    split_ifs with h
    · rw [abs_of_nonneg h, one_pow, one_mul]
    · rw [abs_of_neg (not_le.1 h), I_sq]; push_cast; ring
  have cn : ∀ k, ‖c k‖ ^ 2 = |ν k| := by
    intro k
    rw [← norm_pow, c2, Complex.norm_real, Real.norm_eq_abs]
  have hR : ∀ i l, ∑ k, R i k * R l k = M i l := by
    intro i l
    rw [← spec i l]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    simp only [hRd, ← c2 k]
    ring
  -- the square norm
  have sumsq : ∀ y : Fin n → ℝ, ∑ i, ‖ff R y i‖ ^ 2 = ∑ k, |ν k| * y k ^ 2 := by
    intro y
    have e : ((∑ i, ‖ff R y i‖ ^ 2 : ℝ) : ℂ) = ((∑ k, |ν k| * y k ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ i, ((‖ff R y i‖ ^ 2 : ℝ) : ℂ)
          = ∑ k, ∑ k', (b k i * b k' i : ℝ) * (c k * conj (c k') * y k * y k') := by
        intro i
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ff, map_sum, sum_mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
        simp only [hRd, map_mul, Complex.conj_ofReal]
        push_cast; ring
      rw [Complex.ofReal_sum]
      simp only [h1]
      rw [sum_comm, Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      have h2 : ∀ k', ∑ i, ((b k i * b k' i : ℝ) : ℂ) * (c k * conj (c k') * y k * y k')
          = if k = k' then c k * conj (c k') * y k * y k' else 0 := by
        intro k'
        rw [← sum_mul, ← Complex.ofReal_sum, ob]
        split_ifs <;> simp
      simp only [h2, sum_ite_eq, mem_univ, if_true]
      rw [Complex.mul_conj', ← Complex.ofReal_pow, cn]
      push_cast; ring
    exact_mod_cast e
  -- the integral
  set d : Fin n → ℝ := fun k => (1 - g) * |ν k| with hd
  have d1 : ∀ k, d k < 1 := by
    intro k
    have h1 : d k ≤ 1 - g := by
      have := mul_le_mul_of_nonneg_left (nu1 k) (show 0 ≤ 1 - g by linarith)
      simpa [hd] using this
    linarith
  have ptw : ∀ y : Fin n → ℝ, ‖Fg R univ y‖ ≤ Real.exp (32 * g * n) * ∏ k, Real.exp (d k / 2 * y k ^ 2) := by
    intro y
    have e : Fg R univ y = ∏ i, (1 + ff R y i) * cexp (-(ff R y i)) := by
      rw [Fg, prod_mul_distrib, ← Complex.exp_sum, sum_neg_distrib]
    rw [e, norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => site_bound g0 g1 _).trans (le_of_eq ?_)
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [sum_add_distrib, ← sum_div, ← mul_sum, sumsq, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_comm, mul_sum, sum_div]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by simp only [hd]; ring
  have iexp : ∀ k, Integrable (fun y => Real.exp (d k / 2 * y ^ 2)) γ := by
    intro k
    refine Integrable.of_integral_ne_zero ?_
    rw [int_sq (d1 k)]
    exact (Real.exp_pos _).ne'
  have Wb : ‖Wg R univ‖ ≤ Real.exp (32 * g * n) * ∏ k, Real.exp (-Real.log (1 - d k) / 2) := by
    refine (norm_integral_le_of_norm_le ((Integrable.fintype_prod
      (f := fun k y => Real.exp (d k / 2 * y ^ 2)) iexp).const_mul _) (Filter.Eventually.of_forall ptw)).trans
      (le_of_eq ?_)
    rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun k y => Real.exp (d k / 2 * y ^ 2))]
    simp only [fun k => int_sq (d1 k)]
  have lg : ∀ k, -Real.log (1 - d k) ≤ |ν k| * Real.log (1 / g) := by
    intro k
    have h := (strictConcaveOn_log_Ioi.concaveOn).2 (x := 1) (y := g) (by norm_num) g0
      (show 0 ≤ 1 - |ν k| by linarith [nu1 k]) (abs_nonneg (ν k)) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at h
    have e : 1 - |ν k| + |ν k| * g = 1 - d k := by simp only [hd]; ring
    rw [e] at h
    rw [one_div, Real.log_inv]
    linarith
  have cs : ∑ k, |ν k| ≤ √(n * t) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => |ν k|)
    simp only [card_univ, Fintype.card_fin, sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left nu2 (Nat.cast_nonneg _))
  have Zn : Zm M (fun i => 1 - ∑ l, M i l) univ ≤ ‖(Zm M (fun i => 1 - ∑ l, M i l) univ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  refine Zn.trans ?_
  rw [Zm_eq_Wg R M hR hs h0, norm_mul]
  have e0 : ‖cexp (-((∑ i, ∑ l, M i l : ℝ) / 2))‖ = Real.exp (-(∑ i, ∑ l, M i l) / 2) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show (-(((∑ i, ∑ l, M i l : ℝ) : ℂ) / 2)) = ((-(∑ i, ∑ l, M i l) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [e0]
  refine (mul_le_mul_of_nonneg_left Wb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, add_assoc]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  rw [← sum_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have L0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ g0]; linarith)
  refine (sum_le_sum fun k _ => lg k).trans ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left cs L0

end

end BoundedDegree.Local.Boundary
