module

public import DenseHost.Blocks.FieldWick

@[expose] public section

/-!
# `FieldNear`, part 2: the field as a Gaussian integral, and the exact quadratic tilt
-/

namespace DenseHost.Blocks

open Finset Filter MeasureTheory Matrix MvPolynomial OneFactorizations OneFactorizations.Common
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Classical

noncomputable section

variable {N k M : ℕ}

lemma integrable_gauss_eval (F : MvPolynomial (Fin M) ℂ) :
    Integrable fun g : Fin M → ℝ => (∏ i, Real.exp (-(1 / 2) * g i ^ 2)) • eval (fun i => (g i : ℂ)) F := by
  induction F using MvPolynomial.induction_on' with
  | monomial n a =>
    have h := ((integrable_gmono (I := Fin M) n).ofReal (𝕜 := ℂ)).const_mul a
    refine h.congr (Eventually.of_forall fun g => ?_)
    beta_reduce
    rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, Complex.real_smul, prod_mul_distrib]
    push_cast
    have e : ∀ x : Fin M, Complex.exp (-(1 / 2) * (g x : ℂ) ^ 2) = ((Real.exp (-(1 / 2) * g x ^ 2) : ℝ) : ℂ) := by
      intro x; rw [Complex.ofReal_exp]; push_cast; ring_nf
    simp only [e]
    try ring_nf
    all_goals congr!
  | add p q hp hq =>
    refine (hp.add hq).congr (Eventually.of_forall fun g => ?_)
    beta_reduce
    rw [Pi.add_apply, map_add, smul_add]

lemma gint_eval (F : MvPolynomial (Fin M) ℂ) :
    gint (I := Fin M) (fun g => eval (fun i => (g i : ℂ)) F) = Lw Id F := by
  have s0 : (Real.sqrt (2 * Real.pi)) ^ M ≠ 0 := pow_ne_zero _ (Real.sqrt_ne_zero'.2 (by positivity))
  induction F using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [Lw_monomial, haf_Id]
    unfold gint
    have e : (fun g : Fin M → ℝ => (∏ i, Real.exp (-(1 / 2) * g i ^ 2)) •
        eval (fun i => (g i : ℂ)) (monomial n a)) =
        fun g => a * ((∏ i, (g i ^ n i * Real.exp (-(1 / 2) * g i ^ 2)) : ℝ) : ℂ) := by
      funext g
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, Complex.real_smul, prod_mul_distrib]
      try simp only [Complex.ofReal_exp]
      push_cast
      ring
    have h := integral_fintype_prod_volume_eq_prod (ι := Fin M)
      (fun i (t : ℝ) => t ^ n i * Real.exp (-(1 / 2) * t ^ 2))
    rw [e, integral_const_mul, integral_complex_ofReal, h,
      prod_congr rfl fun i _ => integral_moment (n i), prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, Complex.real_smul]
    push_cast
    have s1 : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ M ≠ 0 := by exact_mod_cast s0
    field_simp
  | add p q hp hq =>
    rw [map_add, ← hp, ← hq]
    unfold gint
    rw [← smul_add, ← integral_add (integrable_gauss_eval p) (integrable_gauss_eval q)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    beta_reduce
    rw [map_add, smul_add]

/-! ## The field as a Wick moment -/

/-- The complex permanent. -/
def perC (z : Fin k × Fin k → ℂ) : ℂ := ∑ σ : Equiv.Perm (Fin k), ∏ i, z (i, σ i)

lemma perC_add (y : Mat k) (z : Fin k × Fin k → ℂ) :
    perC (fun p => (y p : ℂ) + z p) = ∑ D : Finset (Fin k × Fin k), (cD y D : ℂ) * ∏ p ∈ D, z p := by
  unfold perC cD
  simp only [Complex.ofReal_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have h : ∀ f : Fin k × Fin k → ℂ, ∏ i, f (i, σ i) = ∏ p ∈ gr σ, f p := by
    intro f
    have e : gr σ = univ.image fun i => (i, σ i) := by
      ext ⟨i, j⟩; simp [gr]
    rw [e, prod_image fun a _ b _ hab => (Prod.ext_iff.1 hab).1]
  rw [h (fun p => (y p : ℂ) + z p), prod_congr rfl fun p _ => add_comm (y p : ℂ) (z p), prod_add]
  have r : ∀ D : Finset (Fin k × Fin k), ((if D ⊆ gr σ then ∏ p ∈ gr σ \ D, y p else 0 : ℝ) : ℂ) *
      ∏ p ∈ D, z p = if D ⊆ gr σ then (∏ p ∈ D, z p) * ∏ p ∈ gr σ \ D, (y p : ℂ) else 0 := by
    intro D
    split_ifs
    · push_cast; ring
    · simp
  rw [sum_congr rfl fun D _ => r D, sum_ite, sum_const_zero, add_zero]
  exact sum_congr (by ext D; simp) fun _ _ => rfl

/-- The covariance on the places `(vertex, component)`: independent components. -/
def Wbig (e : Fin N × (Fin k × Fin k) ≃ Fin M) (W : Fin N → Fin N → ℝ) : Fin M → Fin M → ℂ :=
  fun a b => if (e.symm a).2 = (e.symm b).2 then (W (e.symm a).1 (e.symm b).1 : ℂ) else 0

lemma Wbig_symm (e : Fin N × (Fin k × Fin k) ≃ Fin M) (W : Fin N → Fin N → ℝ) (hW : ∀ u v, W u v = W v u)
    (a b : Fin M) : Wbig e W a b = Wbig e W b a := by
  unfold Wbig
  rw [hW]
  exact if_congr eq_comm rfl rfl

lemma Lw_places (e : Fin N × (Fin k × Fin k) ≃ Fin M) (W : Fin N → Fin N → ℝ) (hW : ∀ u v, W u v = W v u)
    (D : Fin N → Finset (Fin k × Fin k)) :
    Lw (Wbig e W) (∏ v, ∏ p ∈ D v, X (e (v, p))) =
      ∏ p : Fin k × Fin k, (mhr W (univ.filter fun v => p ∈ D v) : ℂ) := by
  set U : Finset (Fin M) := univ.filter fun a => (e.symm a).2 ∈ D (e.symm a).1 with hU
  have h1 : (∏ v, ∏ p ∈ D v, X (e (v, p)) : MvPolynomial (Fin M) ℂ) = ∏ a ∈ U, X a := by
    rw [prod_sigma']
    refine prod_bij' (fun x _ => e (x.1, x.2)) (fun a _ => ⟨(e.symm a).1, (e.symm a).2⟩)
      (fun x hx => ?_) (fun a ha => ?_) (fun x _ => ?_) (fun a _ => ?_) (fun _ _ => rfl)
    · rw [mem_sigma] at hx
      simp only [hU, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact hx.2
    · rw [mem_sigma]
      exact ⟨mem_univ _, (mem_filter.1 ha).2⟩
    · simp
    · simp
  have h2 : (∏ a ∈ U, X a : MvPolynomial (Fin M) ℂ) =
      monomial (Finsupp.equivFunOnFinite.symm (ind U)) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ind, pow_ite, pow_one, pow_zero]
    rw [prod_ite_mem, univ_inter]
  rw [h1, h2, Lw_monomial, one_mul, Finsupp.coe_equivFunOnFinite_symm,
    haf_ind _ (Wbig_symm e W hW)]
  have hs := mh_split (Wbig e W) (Wbig_symm e W hW) (fun a => (e.symm a).2)
    (fun a b h => if_neg h) univ U (fun _ _ => mem_univ _)
  rw [hs]
  refine prod_congr rfl fun p _ => ?_
  set f : Fin N → Fin M := fun v => e (v, p) with hf
  have finj : Function.Injective f := fun a b h => (Prod.ext_iff.1 (e.injective h)).1
  have himg : (U.filter fun a => (e.symm a).2 = p) = (univ.filter fun v => p ∈ D v).image f := by
    ext a
    simp only [hU, mem_filter, mem_univ, true_and, mem_image, hf]
    constructor
    · rintro ⟨h, hp⟩
      refine ⟨(e.symm a).1, by rwa [hp] at h, ?_⟩
      rw [← hp, Prod.mk.eta, e.apply_symm_apply]
    · rintro ⟨v, hv, rfl⟩
      rw [e.symm_apply_apply]; exact ⟨hv, rfl⟩
  have h3 : mh (Wbig e W) ((univ.filter fun v => p ∈ D v).image f) =
      (mhr W (univ.filter fun v => p ∈ D v) : ℂ) := by
    rw [mh_relabel _ (Wbig_symm e W hW) f finj, ← mh_ofReal]
    congr 1
    funext a b
    simp only [Wbig, hf, e.symm_apply_apply, if_true]
  rw [← h3]
  exact congrArg (mh (Wbig e W)) (by convert himg)

/-- The polynomial of the permanent at one vertex. -/
def vpoly (e : Fin N × (Fin k × Fin k) ≃ Fin M) (y : Mat k) (v : Fin N) : MvPolynomial (Fin M) ℂ :=
  ∑ D : Finset (Fin k × Fin k), C (cD y D : ℂ) * ∏ p ∈ D, X (e (v, p))

lemma Phi_Lw (e : Fin N × (Fin k × Fin k) ≃ Fin M) (W : Fin N → Fin N → ℝ) (hW : ∀ u v, W u v = W v u)
    (y : Mat k) : (Phi W y : ℂ) = Lw (Wbig e W) (∏ v, vpoly e y v) := by
  have h : (∏ v, vpoly e y v) = ∑ D : Fin N → Finset (Fin k × Fin k),
      (∏ v, (cD y (D v) : ℂ)) • ∏ v, ∏ p ∈ D v, X (e (v, p)) := by
    unfold vpoly
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun D _ => ?_
    rw [prod_mul_distrib, ← map_prod, C_mul']
  rw [h, map_sum, Phi_expand, Complex.ofReal_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [map_smul, smul_eq_mul, Lw_places e W hW]
  push_cast
  ring

/-- The Gaussian variables at the vertices. -/
def zv (e : Fin N × (Fin k × Fin k) ≃ Fin M) (s : Fin N → ℂ) (Q : Fin N → Fin N → ℝ)
    (E : Fin k × Fin k → Fin k × Fin k → ℝ) (g : Fin M → ℝ) (v : Fin N) (p : Fin k × Fin k) : ℂ :=
  ∑ a, ∑ r, s a * Q v a * E p r * g (e (a, r))

theorem Phi_gint (e : Fin N × (Fin k × Fin k) ≃ Fin M) (W : Fin N → Fin N → ℝ) (hW : ∀ u v, W u v = W v u)
    (y : Mat k) (s : Fin N → ℂ) (Q : Fin N → Fin N → ℝ) (E : Fin k × Fin k → Fin k × Fin k → ℝ)
    (hQ : ∀ u v, ∑ a, s a ^ 2 * Q u a * Q v a = W u v)
    (hE : ∀ p q, ∑ r, E p r * E q r = if p = q then 1 else 0) :
    (Phi W y : ℂ) = gint (I := Fin M) (fun g => ∏ v, perC fun p => (y p : ℂ) + zv e s Q E g v p) := by
  set B : Fin M → Fin M → ℂ := fun c d =>
    s (e.symm d).1 * Q (e.symm c).1 (e.symm d).1 * E (e.symm c).2 (e.symm d).2 with hB
  have hBB : ∀ c d, Wbig e W c d = ∑ r, B c r * B d r := by
    intro c d
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have h : ∀ a r, B c (e (a, r)) * B d (e (a, r)) =
        (s a ^ 2 * Q (e.symm c).1 a * Q (e.symm d).1 a) * ((E (e.symm c).2 r * E (e.symm d).2 r : ℝ) : ℂ) := by
      intro a r
      simp only [hB, e.symm_apply_apply]
      push_cast; ring
    simp only [h, ← mul_sum, ← sum_mul, ← Complex.ofReal_sum, hQ, hE, Wbig]
    split_ifs <;> simp
  rw [Phi_Lw e W hW, Lw_sub _ B hBB, ← gint_eval]
  congr 1
  funext g
  have ev : ∀ F : MvPolynomial (Fin M) ℂ, eval (fun i => (g i : ℂ)) (sub B F) =
      eval (fun c => ∑ r, B c r * (g r : ℂ)) F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a =>
      have h : sub B (C a) = C a := (sub B).commutes a
      rw [h, eval_C, eval_C]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p n ih =>
      have hX : sub B (X n) = ∑ r, C (B n r) * X r := aeval_X _ _
      rw [map_mul, map_mul, map_mul, ih, hX, eval_X, map_sum]
      simp only [map_mul, eval_C, eval_X]
  rw [ev, map_prod]
  refine prod_congr rfl fun v _ => ?_
  have hz : ∀ p, ∑ r, B (e (v, p)) r * (g r : ℂ) = zv e s Q E g v p := by
    intro p
    rw [← e.sum_comp, Fintype.sum_prod_type]
    unfold zv
    simp only [hB, e.symm_apply_apply]
  rw [perC_add]
  unfold vpoly
  rw [map_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [map_mul, eval_C, map_prod]
  simp only [eval_X, hz]

/-! ## The quadratic tilt -/

/-- Scaling each variable in a Gaussian integral. -/
lemma gint_tilt (c : Fin M → ℝ) (hc : ∀ i, c i < 1) (h : (Fin M → ℝ) → ℂ) :
    gint (I := Fin M) (fun g => (Real.exp (∑ i, c i * g i ^ 2 / 2) : ℂ) * h g) =
      ((∏ i, (Real.sqrt (1 - c i))⁻¹ : ℝ) : ℂ) *
        gint (I := Fin M) (fun g => h fun i => g i / Real.sqrt (1 - c i)) := by
  set d : Fin M → ℝ := fun i => (Real.sqrt (1 - c i))⁻¹ with hd
  have d0 : ∀ i, 0 < d i := fun i => inv_pos.2 (Real.sqrt_pos.2 (by linarith [hc i]))
  have d2 : ∀ i, (1 - c i) * d i ^ 2 = 1 := by
    intro i
    rw [hd]
    simp only [inv_pow]
    rw [Real.sq_sqrt (by linarith [hc i]), mul_inv_cancel₀ (by linarith [hc i])]
  set f : (Fin M → ℝ) → ℂ := fun g =>
    (∏ i, Real.exp (-(1 / 2) * g i ^ 2)) • ((Real.exp (∑ i, c i * g i ^ 2 / 2) : ℂ) * h g) with hf
  have pd : ∏ i, d i ≠ 0 := prod_ne_zero_iff.2 fun i _ => (d0 i).ne'
  have cv : ∫ g : Fin M → ℝ, f g = (∏ i, d i) • ∫ g : Fin M → ℝ, f (fun i => d i * g i) := by
    set L : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.toLin' (Matrix.diagonal d) with hL
    have Lap : ∀ g, L g = fun i => d i * g i := by
      intro g; funext i; rw [hL, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    have det : LinearMap.det L = ∏ i, d i := by
      rw [hL, LinearMap.det_toLin', Matrix.det_diagonal]
    have emb : MeasurableEmbedding (fun g : Fin M → ℝ => fun i => d i * g i) := by
      have e : (fun g : Fin M → ℝ => fun i => d i * g i) =
          (MeasurableEquiv.piCongrRight fun i => (Homeomorph.mulLeft₀ (d i) (d0 i).ne').toMeasurableEquiv) := by
        funext g i; rfl
      rw [e]; exact MeasurableEquiv.measurableEmbedding _
    have hm := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := L) (by rw [det]; exact pd)
    have eL : (L : (Fin M → ℝ) → (Fin M → ℝ)) = fun g i => d i * g i := funext Lap
    rw [eL, det] at hm
    have h1 := emb.integral_map (μ := volume) f
    rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.2 (prod_pos fun i _ => d0 i))] at h1
    rw [← h1, smul_smul, mul_inv_cancel₀ pd, one_smul]
  have pt : ∀ g : Fin M → ℝ, f (fun i => d i * g i) =
      (∏ i, Real.exp (-(1 / 2) * g i ^ 2)) • h (fun i => g i / Real.sqrt (1 - c i)) := by
    intro g
    have e1 : (fun i => d i * g i) = fun i => g i / Real.sqrt (1 - c i) := by
      funext i; simp only [hd]; rw [div_eq_inv_mul]
    have e2 : (∏ i, Real.exp (-(1 / 2) * (d i * g i) ^ 2)) * Real.exp (∑ i, c i * (d i * g i) ^ 2 / 2) =
        ∏ i, Real.exp (-(1 / 2) * g i ^ 2) := by
      rw [Real.exp_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← Real.exp_add]
      congr 1
      have := d2 i
      linear_combination (-(g i ^ 2) / 2) * this
    simp only [hf]
    rw [← e1, ← e2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  unfold gint
  rw [← hf, cv, integral_congr_ae (Eventually.of_forall pt), Complex.real_smul, Complex.real_smul,
    Complex.real_smul]
  ring

end

end DenseHost.Blocks
