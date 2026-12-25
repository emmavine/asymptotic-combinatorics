module

public import LargeDegrees.Imported.Theorem

@[expose] public section

/-!
# Fourier representation of `Z_d`, the two boxes, and the Gaussian value
-/

namespace LargeDegrees.Imported

open Finset BoundedDegree BoundedDegree.Local MeasureTheory LargeDegrees.Spectral Filter
open scoped Classical Real ENNReal Matrix

noncomputable section

variable {N s d : ℕ}

/-- `φ(t) = (1 - λ + λ e^{it}) e^{-iλt}`. -/
def phi (l t : ℝ) : ℂ := (((1 - l : ℝ) : ℂ) + (l : ℂ) * circ t) * circ (-(l * t))

/-- The integrand. -/
def Fint (H : SimpleGraph (Fin N)) (l : ℝ) (θ : Fin N → ℝ) : ℂ := ∏ e ∈ H.edgeFinset, phi l (esum θ e)

lemma norm_Fint (H : SimpleGraph (Fin N)) (l : ℝ) (θ : Fin N → ℝ) : ‖Fint H l θ‖ = fmod H l θ := by
  rw [Fint, fmod, norm_prod]
  refine prod_congr rfl fun e _ => ?_
  rw [phi, norm_mul, norm_circ, mul_one, psi]

lemma continuous_Fint (H : SimpleGraph (Fin N)) (l : ℝ) : Continuous (Fint H l) := by
  refine continuous_finsetProd _ fun e _ => ?_
  have h : Continuous (phi l) := by
    unfold phi
    exact (continuous_const.add (continuous_const.mul continuous_circ)).mul
      (continuous_circ.comp (continuous_const.mul continuous_id).neg)
  exact h.comp (continuous_esum e)

lemma integrable_Fint (H : SimpleGraph (Fin N)) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    Integrable (Fint H l) (cubeM N) := by
  refine Integrable.of_bound (continuous_Fint H l).aestronglyMeasurable 1 (Eventually.of_forall fun θ => ?_)
  rw [norm_Fint]
  exact prod_le_one₀ (fun _ _ => psi_nonneg _ _) fun _ _ => psi_le_one h0 h1 _

lemma sum_esum {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (θ : Fin N → ℝ) :
    ∑ e ∈ H.edgeFinset, esum θ e = s * ∑ v, θ v := by
  have h1 := Qf_eq hH θ
  have h2 := Qf_eq hH (fun v => θ v + 1)
  have e1 : Qf H (fun v => θ v + 1) = Qf H θ + 4 * ∑ e ∈ H.edgeFinset, esum θ e + 4 * H.edgeFinset.card := by
    have : ∀ e ∈ H.edgeFinset, esum (fun v => θ v + 1) e ^ 2 = esum θ e ^ 2 + 4 * esum θ e + 4 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => simp only [esum_mk]; ring
    unfold Qf
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  have hcol : ∀ v, ∑ u, H.adjMatrix ℝ u v = s := fun v => by
    rw [← adj_row hH v]
    exact sum_congr rfl fun u _ => by simp [SimpleGraph.adjMatrix_apply, H.adj_comm]
  have e2 : quad H (fun v => θ v + 1) = quad H θ + 2 * s * ∑ v, θ v + s * N := by
    have e : ∀ u v, H.adjMatrix ℝ u v * ((θ u + 1) * (θ v + 1))
        = H.adjMatrix ℝ u v * (θ u * θ v) + θ u * H.adjMatrix ℝ u v + θ v * H.adjMatrix ℝ u v
          + H.adjMatrix ℝ u v := fun u v => by ring
    unfold quad
    simp only [e, sum_add_distrib]
    rw [sum_comm (f := fun u v => θ v * H.adjMatrix ℝ u v)]
    simp only [← mul_sum, adj_row hH, hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sum_mul]; ring
  have e3 : ∑ v, (θ v + 1) ^ 2 = ∑ v, θ v ^ 2 + 2 * ∑ v, θ v + N := by
    have : ∀ v, (θ v + 1) ^ 2 = θ v ^ 2 + 2 * θ v + 1 := fun v => by ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hE : (2 : ℝ) * H.edgeFinset.card = N * s := by exact_mod_cast two_card_edges hH
  rw [e1, e2, e3, h1] at h2
  linear_combination (1 / 4 : ℝ) * h2 - (1 / 2 : ℝ) * hE

lemma circ_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) : circ (∑ i ∈ t, f i) = ∏ i ∈ t, circ (f i) := by
  unfold circ
  rw [← Complex.exp_sum]; congr 1; push_cast; rw [sum_mul]

lemma Fint_eq {H : SimpleGraph (Fin N)} (hH : IsRegular H s) {l : ℝ} (hl1 : l < 1) (hls : l * s = d)
    (θ : Fin N → ℝ) :
    Fint H l θ = ((1 - l : ℝ) : ℂ) ^ H.edgeFinset.card * intg H d (l / (1 - l)) θ := by
  have h1 : ∀ e ∈ H.edgeFinset, phi l (esum θ e) = ((1 - l : ℝ) : ℂ)
      * (1 + ((l / (1 - l) : ℝ) : ℂ) * edgeW (fun v => circ (θ v)) e) * circ (-(l * esum θ e)) := by
    intro e he
    have hd : ¬e.IsDiag := H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
    have hw : edgeW (fun v => circ (θ v)) e = circ (esum θ e) := by
      clear he
      induction e using Sym2.ind with
      | _ a b => rw [edgeW_mk _ (by simpa using hd), esum_mk, circ_add]
    have h0 : ((1 - l : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sub_pos.2 hl1).ne'
    rw [phi, hw, Complex.ofReal_div]
    field_simp
  have h2 : ∏ e ∈ H.edgeFinset, circ (-(l * esum θ e)) = ∏ v, (circ (θ v))⁻¹ ^ d := by
    rw [← circ_sum, sum_neg_distrib, ← mul_sum, sum_esum hH]
    have e : -(l * (s * ∑ v, θ v)) = ∑ v, -((d : ℝ) * θ v) := by
      rw [← mul_assoc, hls, sum_neg_distrib, mul_sum]
    rw [e, circ_sum]
    refine prod_congr rfl fun v _ => ?_
    unfold circ
    rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring
  rw [Fint, prod_congr rfl h1, prod_mul_distrib, prod_mul_distrib, prod_const, h2, intg, mul_assoc]

/-! ### The representation -/

/-- `(0, 2π]` to `(-π, π]`. -/
def wrap (x : ℝ) : ℝ := if x ≤ π then x else x - 2 * π

lemma measurable_wrap : Measurable wrap :=
  Measurable.ite measurableSet_Iic measurable_id (measurable_id.sub_const _)

lemma circ_wrap (x : ℝ) : circ (wrap x) = circ x := by
  unfold wrap
  split_ifs
  · rfl
  · rw [sub_eq_add_neg, circ_add]
    have : circ (-(2 * π)) = 1 := by
      unfold circ
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      push_cast
      rw [Complex.exp_two_pi_mul_I, inv_one]
    rw [this, mul_one]

lemma measurePreserving_wrap : MeasurePreserving wrap arc per := by
  have hπ := Real.pi_pos
  refine ⟨measurable_wrap, Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply measurable_wrap ht]
  have h1 : Set.Ioc (-π) π = Set.Ioc (-π) 0 ∪ Set.Ioc 0 π :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hπ.le).symm
  have h2 : Set.Ioc (0 : ℝ) (2 * π) = Set.Ioc 0 π ∪ Set.Ioc π (2 * π) :=
    (Set.Ioc_union_Ioc_eq_Ioc hπ.le (by linarith)).symm
  have d1 : Disjoint (Set.Ioc (-π) (0 : ℝ)) (Set.Ioc 0 π) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have d2 : Disjoint (Set.Ioc (0 : ℝ) π) (Set.Ioc π (2 * π)) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [per, arc, h1, h2, Measure.restrict_union d1 measurableSet_Ioc, Measure.restrict_union d2 measurableSet_Ioc,
    Measure.add_apply, Measure.add_apply, Measure.restrict_apply' measurableSet_Ioc,
    Measure.restrict_apply' measurableSet_Ioc, Measure.restrict_apply' measurableSet_Ioc,
    Measure.restrict_apply' measurableSet_Ioc]
  have a : wrap ⁻¹' t ∩ Set.Ioc 0 π = t ∩ Set.Ioc 0 π := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, wrap]
    constructor <;> rintro ⟨h, h3, h4⟩
    · rw [if_pos h4] at h; exact ⟨h, h3, h4⟩
    · rw [if_pos h4]; exact ⟨h, h3, h4⟩
  have b : wrap ⁻¹' t ∩ Set.Ioc π (2 * π) = (fun x => x + -(2 * π)) ⁻¹' (t ∩ Set.Ioc (-π) 0) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, wrap, ← sub_eq_add_neg]
    constructor
    · rintro ⟨h, h3, h4⟩
      rw [if_neg (not_le.2 h3)] at h
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h3, h4⟩
      have h5 : π < x := by linarith
      rw [if_neg (not_le.2 h5)]
      exact ⟨h, h5, by linarith⟩
  rw [a, b, measure_preimage_add_right, add_comm]

lemma continuous_intg (H : SimpleGraph (Fin N)) (d : ℕ) (q : ℝ) : Measurable (intg H d q) := by
  unfold intg
  refine Measurable.mul (Finset.measurable_prod _ fun e _ => ?_) (Finset.measurable_prod _ fun v _ => ?_)
  · unfold edgeW
    refine measurable_const.add (measurable_const.mul (Finset.measurable_prod _ fun v _ => ?_))
    split_ifs
    · exact (continuous_circ.comp (continuous_apply v)).measurable
    · exact measurable_const
  · exact ((continuous_circ.comp (continuous_apply v)).measurable.inv).pow_const _

lemma integral_intg_cube (H : SimpleGraph (Fin N)) (d : ℕ) (q : ℝ) :
    ∫ θ, intg H d q θ ∂cubeM N = ∫ θ, intg H d q θ ∂torus N := by
  have hmp : MeasurePreserving (fun θ : Fin N → ℝ => fun v => wrap (θ v)) (torus N) (cubeM N) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_wrap
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (continuous_intg H d q).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [intg, circ_wrap]

lemma Fint_Turn {H : SimpleGraph (Fin N)} (hH : IsRegular H s) {l : ℝ} (hl1 : l < 1) (hls : l * s = d)
    (hpar : Even (N * d)) (θ : Fin N → ℝ) : Fint H l (Turn θ) = Fint H l θ := by
  rw [Fint_eq hH hl1 hls, Fint_eq hH hl1 hls]
  refine congrArg (fun z => ((1 - l : ℝ) : ℂ) ^ H.edgeFinset.card * z) ?_
  unfold intg
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun e he => ?_
    have hd : ¬e.IsDiag := H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
    clear he
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeW_mk _ (by simpa using hd), edgeW_mk _ (by simpa using hd)]
      simp only [Turn, circ_turn, neg_mul_neg]
  · have h : ∀ v, (circ (Turn θ v))⁻¹ ^ d = (-1) ^ d * (circ (θ v))⁻¹ ^ d := by
      intro v
      rw [Turn, circ_turn, inv_neg, neg_pow]
    rw [prod_congr rfl fun v _ => h v, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm d N, hpar.neg_one_pow, one_mul]

/-- **The representation on the cube.** -/
theorem repr_cube {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hd0 : 0 < d) (hds : d < s)
    (hpar : Even (N * d)) :
    (Zf H d : ℂ) = (((2 * π) ^ N * ((d : ℝ) / s) ^ (N * d / 2) * (1 - (d : ℝ) / s) ^ (N * (s - d) / 2) : ℝ) : ℂ)⁻¹
      * ∫ θ, Fint H ((d : ℝ) / s) θ ∂cubeM N := by
  set l : ℝ := (d : ℝ) / s with hl
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hl0 : 0 < l := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    positivity
  have hl1 : l < 1 := by
    rw [hl, div_lt_one hs0]; exact_mod_cast hds
  have hls : l * s = d := by rw [hl]; field_simp
  have h1l : 0 < 1 - l := by linarith
  set q : ℝ := l / (1 - l) with hq
  set E := H.edgeFinset.card with hE
  set m := N * d / 2 with hm
  have h2m : 2 * m = N * d := by
    obtain ⟨k, hk⟩ := hpar; omega
  have h2E : 2 * E = N * s := two_card_edges hH
  have hmE : m ≤ E := by
    have := Nat.mul_le_mul_left N hds.le
    omega
  have hEm : N * (s - d) / 2 = E - m := by
    rw [Nat.mul_sub]; omega
  have hsum : ∑ K ∈ factorsOf H d, (q : ℂ) ^ K.edgeFinset.card = (Zf H d : ℂ) * (q : ℂ) ^ m := by
    rw [Zf, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun K hK => ?_
    have h := two_card_edges (mem_factorsOf.1 hK).2
    have : K.edgeFinset.card = m := by omega
    rw [this]
  have hint : ∫ θ, Fint H l θ ∂cubeM N
      = ((1 - l : ℝ) : ℂ) ^ E * (((2 * π : ℝ) : ℂ) ^ N * ((Zf H d : ℂ) * (q : ℂ) ^ m)) := by
    simp only [Fint_eq hH hl1 hls]
    rw [integral_const_mul, integral_intg_cube, Spectral.fourier, hsum]
  have key : (1 - l) ^ E * q ^ m = l ^ m * (1 - l) ^ (E - m) := by
    rw [hq, div_pow]
    conv_lhs => rw [← Nat.sub_add_cancel hmE, pow_add]
    field_simp
  have keyC := congrArg (fun t : ℝ => (t : ℂ)) key
  push_cast at keyC
  have hD : ((((2 * π) ^ N * l ^ m * (1 - l) ^ (N * (s - d) / 2) : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (2 * π) ^ N * l ^ m * (1 - l) ^ (N * (s - d) / 2)).ne'
  rw [hEm] at hD ⊢
  rw [hint, eq_inv_mul_iff_mul_eq₀ hD]
  push_cast
  linear_combination (-((2 * π : ℂ) ^ N * (Zf H d : ℂ))) * keyC

/-! ### The two boxes -/

lemma setIntegral_boxPi {H : SimpleGraph (Fin N)} (hH : IsRegular H s) {l a : ℝ} (hl1 : l < 1)
    (hls : l * s = d) (hpar : Even (N * d)) :
    ∫ θ in boxPi N a, Fint H l θ ∂cubeM N = ∫ θ in box0 N a, Fint H l θ ∂cubeM N := by
  have hmp := measurePreserving_Turn (N := N)
  have h1 : boxPi N a =ᵐ[cubeM N] (Turn ⁻¹' box0 N a : Set (Fin N → ℝ)) := by
    filter_upwards [ae_cube (N := N)] with θ hθ
    change θ ∈ boxPi N a ↔ Turn θ ∈ box0 N a
    exact forall_congr' fun v => (abs_turn (hθ v (Set.mem_univ _))).symm
  have h2 := setIntegral_map (μ := cubeM N) (g := Turn) (f := Fint H l) (measurableSet_box0 (N := N) a)
    (continuous_Fint H l).aestronglyMeasurable hmp.measurable.aemeasurable
  rw [hmp.map_eq] at h2
  rw [setIntegral_congr_set h1, h2]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  exact (Fint_Turn hH hl1 hls hpar θ).symm

/-! ### The Gaussian value -/

/-- The Gaussian integral of a positive definite form. -/
lemma integral_posDef {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    ∫ θ : Fin N → ℝ, Real.exp (-((θ ⬝ᵥ M *ᵥ θ) / 2)) = √(2 * π) ^ N / √M.det := by
  have hH := hM.isHermitian
  set e := hH.eigenvectorBasis with he
  set lam := hH.eigenvalues with hlam
  have hpos : ∀ i, 0 < lam i := fun i => hM.eigenvalues_pos i
  set f : (Fin N → ℝ) → ℝ := fun y => ∏ i, Real.exp (-(lam i / 2) * y i ^ 2) with hf
  have hquad : ∀ x : EuclideanSpace ℝ (Fin N),
      Real.exp (-((x.ofLp ⬝ᵥ M *ᵥ x.ofLp) / 2)) = f (e.repr x).ofLp := by
    intro x
    have h1 : x.ofLp ⬝ᵥ M *ᵥ x.ofLp = ∑ i, lam i * (e.repr x).ofLp i ^ 2 := by
      have hT : Mᵀ = M := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH
      have hin : ∀ a b : EuclideanSpace ℝ (Fin N), inner ℝ a b = a.ofLp ⬝ᵥ b.ofLp := by
        intro a b
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      set w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (M *ᵥ x.ofLp) with hw
      have h2 : x.ofLp ⬝ᵥ M *ᵥ x.ofLp = inner ℝ x w := (hin x w).symm
      have h3 : ∀ i, inner ℝ (e i) w = lam i * inner ℝ (e i) x := by
        intro i
        have hev : M *ᵥ (e i).ofLp = lam i • (e i).ofLp := hH.mulVec_eigenvectorBasis i
        have h4 : (e i).ofLp ⬝ᵥ (M *ᵥ x.ofLp) = (M *ᵥ (e i).ofLp) ⬝ᵥ x.ofLp := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]
        rw [hin, hin, hw]
        change (e i).ofLp ⬝ᵥ (M *ᵥ x.ofLp) = _
        rw [h4, hev, smul_dotProduct, smul_eq_mul]
      rw [h2, ← e.sum_inner_mul_inner x w]
      refine sum_congr rfl fun i _ => ?_
      rw [h3, e.repr_apply_apply, real_inner_comm x]; ring
    rw [h1, hf]; dsimp only
    rw [← Real.exp_sum, sum_div, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have m1 := PiLp.volume_preserving_toLp (Fin N)
  have m2 := PiLp.volume_preserving_ofLp (Fin N)
  have m3 := e.measurePreserving_repr
  have m := (m2.comp m3).comp m1
  have hfm : Continuous f := by
    rw [hf]
    exact continuous_finsetProd _ fun i _ =>
      Real.continuous_exp.comp (continuous_const.mul ((continuous_apply i).pow 2))
  have h4 : ∫ θ : Fin N → ℝ, Real.exp (-((θ ⬝ᵥ M *ᵥ θ) / 2)) = ∫ y, f y := by
    have h := integral_map (μ := (volume : Measure (Fin N → ℝ))) m.measurable.aemeasurable
      hfm.aestronglyMeasurable
    rw [m.map_eq] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    exact hquad (WithLp.toLp 2 θ)
  rw [h4, hf, integral_fintype_prod_volume_eq_prod (fun i x => Real.exp (-(lam i / 2) * x ^ 2))]
  have h5 : ∀ i, ∫ x : ℝ, Real.exp (-(lam i / 2) * x ^ 2) = √(2 * π) / √(lam i) := by
    intro i
    rw [integral_gaussian, ← Real.sqrt_div (by positivity)]
    congr 1; have := (hpos i).ne'; field_simp
  simp only [h5]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← hlam]
  have : ∀ t : Finset (Fin N), ∏ i ∈ t, √(lam i) = √(∏ i ∈ t, lam i) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [prod_insert ha, prod_insert ha, ih, Real.sqrt_mul (hpos a).le]
  exact this _

/-- `sI + A`. -/
def signless (H : SimpleGraph (Fin N)) (s : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (s : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + H.adjMatrix ℝ

lemma quad_signless (H : SimpleGraph (Fin N)) (θ : Fin N → ℝ) :
    θ ⬝ᵥ signless H s *ᵥ θ = s * ∑ v, θ v ^ 2 + quad H θ := by
  have h1 : θ ⬝ᵥ H.adjMatrix ℝ *ᵥ θ = quad H θ := by
    simp only [quad, dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [signless, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h1,
    smul_eq_mul]
  congr 2
  exact sum_congr rfl fun v _ => (sq _).symm

/-- **The Gaussian value.** -/
theorem Gm_eq {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) {r L : ℝ} (hr : SpecBound H r)
    (hr0 : 0 ≤ r) (hrs : r < s) (hL : 0 < L) :
    Gm H L = √(2 * π) ^ N / √(L ^ N * (signless H s).det) := by
  have hpd : (L • signless H s).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp [signless, Matrix.one_apply, eq_comm, H.adj_comm]
    · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad_signless, ← Qf_eq hH]
      refine mul_pos hL (lt_of_lt_of_le ?_ (Qf_ge hH hN hr hr0 x))
      refine mul_pos (by linarith) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by simpa using pow_two_pos_of_ne_zero hi⟩
  have h := integral_posDef hpd
  rw [Matrix.det_smul, Fintype.card_fin] at h
  rw [← h, Gm]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad_signless, ← Qf_eq hH]
  congr 2; ring

end

end LargeDegrees.Imported
