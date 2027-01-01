module

public import Mathlib

@[expose] public section

/-!
# Gaussian integrals and a comparison of determinants

The mass of `exp (-Q/2)` for a positive definite form `Q` (`gauss_integral`; the proof is that
of the module `BlockLaws.Gaussian` of the directory `latin-universality`). If the form is replaced by
its restriction to some coordinates, slightly decreased there, plus the sum of squares of the other
ones, the mass increases by a controlled factor (`gauss_compare`). No Schur complement is needed: the
logarithm of the determinant is concave, and the trace is computed entry by entry.
-/

namespace DesignCount

open Matrix MeasureTheory Finset
open scoped MatrixOrder

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M M' : Matrix ι ι ℝ}

/-- The quadratic form of a matrix. -/
def quad (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ M *ᵥ x

theorem exists_factor (hM : M.PosDef) :
    ∃ B : Matrix ι ι ℝ, B.det ≠ 0 ∧ |B.det| = Real.sqrt M.det ∧ M = Bᵀ * B ∧
      ∀ x, quad M x = ∑ i, (B.mulVec x i) ^ 2 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have hd : M.det = B.det ^ 2 := by rw [hB, det_mul, det_transpose, sq]
  have hs : |B.det| = Real.sqrt M.det := by rw [hd, Real.sqrt_sq_eq_abs]
  have hn : B.det ≠ 0 := by
    apply abs_pos.mp
    rw [hs]
    exact Real.sqrt_pos.mpr hM.det_pos
  refine ⟨B, hn, hs, hB, fun x => ?_⟩
  rw [hB, quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

/-- The Gaussian integral. -/
theorem gauss_integral (hM : M.PosDef) :
    ∫ x, Real.exp (-(quad M x) / 2) = Real.sqrt (2 * Real.pi) ^ Fintype.card ι / Real.sqrt M.det := by
  obtain ⟨B, hn, hd, -, hq⟩ := exists_factor hM
  let g (y : ι → ℝ) := ∏ i, Real.exp (-(1 / 2) * (y i) ^ 2)
  have hc : Continuous g := by unfold g; fun_prop
  have he (x : ι → ℝ) : Real.exp (-(quad M x) / 2) = g (toLin' B x) := by
    rw [hq, neg_div, sum_div, ← sum_neg_distrib, Real.exp_sum, toLin'_apply]
    exact prod_congr rfl fun i _ => by congr 1; ring
  have hg : (∫ y, g y) = Real.sqrt (2 * Real.pi) ^ Fintype.card ι := by
    unfold g
    rw [integral_fintype_prod_volume_eq_pow (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2)),
      integral_gaussian]
    congr 2; ring
  have hm : Measurable (toLin' B) := (toLin' B).continuous_of_finiteDimensional.measurable
  simp_rw [he]
  rw [← integral_map_of_stronglyMeasurable hm hc.stronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, hd, hg, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

theorem gauss_pos (hM : M.PosDef) : 0 < ∫ x, Real.exp (-(quad M x) / 2) := by
  rw [gauss_integral hM]
  have := hM.det_pos
  positivity

theorem gauss_integrable (hM : M.PosDef) :
    Integrable fun x : ι → ℝ => Real.exp (-(quad M x) / 2) := by
  by_contra h
  have := gauss_pos hM
  rw [integral_undef h] at this
  exact lt_irrefl _ this

/-- Concavity of the logarithm of the determinant. -/
theorem det_le_trace (hM : M.PosDef) (hM' : M'.PosDef) :
    M.det ≤ M'.det * Real.exp ((M'⁻¹ * M).trace - Fintype.card ι) := by
  obtain ⟨B, hn, -, hB, -⟩ := exists_factor hM'
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hn
  set X : Matrix ι ι ℝ := (B⁻¹)ᵀ * M * B⁻¹ with hX
  have hXp : X.PosSemidef := by
    have := hM.posSemidef.conjTranspose_mul_mul_same B⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdX : M.det = M'.det * X.det := by
    rw [hX, hB, det_mul, det_mul, det_mul, det_transpose, det_transpose, det_nonsing_inv,
      Ring.inverse_eq_inv']
    field_simp
  have htX : (M'⁻¹ * M).trace = X.trace := by
    rw [hX, hB, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc, trace_mul_comm]
  have hdet : X.det ≤ Real.exp (X.trace - Fintype.card ι) := by
    have h₁ := hXp.isHermitian.det_eq_prod_eigenvalues
    have h₂ := hXp.isHermitian.trace_eq_sum_eigenvalues
    rw [h₁, h₂]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have e : (∑ i, hXp.isHermitian.eigenvalues i) - (Fintype.card ι : ℝ) =
        ∑ i, (hXp.isHermitian.eigenvalues i - 1) := by simp [sum_sub_distrib]
    rw [e, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => hXp.eigenvalues_nonneg i) fun i _ => ?_
    linarith [Real.add_one_le_exp (hXp.isHermitian.eigenvalues i - 1)]
  rw [hdX, htX]
  exact mul_le_mul_of_nonneg_left hdet hM'.det_pos.le

section Compare

variable (M) (S : Finset ι) (e : ι → ℝ)

/-- The form restricted to the complement of `S`, decreased by `e`, plus `μ` times the squares
of the coordinates in `S`. -/
def reduced (μ : ℝ) : Matrix ι ι ℝ := Matrix.of fun a b =>
  if a ∈ S ∨ b ∈ S then (if a = b then μ else 0) else M a b - if a = b then e a else 0

/-- Removing some coordinates. -/
def off (x : ι → ℝ) (a : ι) : ℝ := if a ∈ S then 0 else x a

theorem quad_reduced (μ : ℝ) (x : ι → ℝ) : quad (reduced M S e μ) x =
    quad M (off S x) - ∑ a ∈ Sᶜ, e a * x a ^ 2 + μ * ∑ a ∈ S, x a ^ 2 := by
  have hq : ∀ (N : Matrix ι ι ℝ) (y : ι → ℝ), quad N y = ∑ a, ∑ b, y a * (N a b * y b) := by
    intro N y
    simp only [quad, dotProduct, mulVec, mul_sum]
  have h₁ : ∀ a b, x a * (reduced M S e μ a b * x b) = off S x a * (M a b * off S x b) +
      (if a = b then (if a ∈ S then μ * x a ^ 2 else -(e a * x a ^ 2)) else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a ∈ S <;> simp [reduced, off, ha] <;> ring
    · by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [reduced, off, ha, hb, hab]
  rw [hq, hq]
  simp only [h₁, sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true]
  rw [sum_ite, mul_sum]
  have f₁ : (univ : Finset ι).filter (· ∈ S) = S := by ext; simp
  have f₂ : (univ : Finset ι).filter (¬ · ∈ S) = Sᶜ := by ext; simp
  rw [f₁, f₂, sum_neg_distrib]
  ring

variable {M S e} {κ g : ℝ}

theorem reduced_lower (hM : ∀ x, κ * ∑ a, x a ^ 2 ≤ quad M x) (he : ∀ a ∉ S, e a ≤ κ / 2)
    {μ : ℝ} (x : ι → ℝ) :
    κ / 2 * ∑ a ∈ Sᶜ, x a ^ 2 + μ * ∑ a ∈ S, x a ^ 2 ≤ quad (reduced M S e μ) x := by
  rw [quad_reduced]
  have h₁ := hM (off S x)
  have h₂ : ∑ a, off S x a ^ 2 = ∑ a ∈ Sᶜ, x a ^ 2 := by
    rw [← sum_add_sum_compl S]
    rw [sum_eq_zero fun a ha => by simp [off, ha], zero_add]
    exact sum_congr rfl fun a ha => by simp [off, mem_compl.mp ha]
  have h₃ : ∑ a ∈ Sᶜ, e a * x a ^ 2 ≤ κ / 2 * ∑ a ∈ Sᶜ, x a ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (he a (mem_compl.mp ha)) (sq_nonneg _)
  rw [h₂] at h₁
  linarith

theorem reduced_posDef (hs : M.IsSymm) (hM : ∀ x, κ * ∑ a, x a ^ 2 ≤ quad M x) (hκ : 0 < κ)
    (he : ∀ a ∉ S, e a ≤ κ / 2) {μ : ℝ} (hμ : 0 < μ) : (reduced M S e μ).PosDef := by
  have hsym : (reduced M S e μ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    have hab : M b a = M a b := hs.apply a b
    by_cases h : a = b
    · subst h; rfl
    · simp only [transpose_apply, reduced, of_apply, or_comm (a := b ∈ S), hab, if_neg h,
        if_neg (Ne.symm h)]
  refine PosDef.of_dotProduct_mulVec_pos hsym fun x hx => ?_
  have h₁ := reduced_lower hM he (μ := μ) x
  rw [star_trivial]
  refine lt_of_lt_of_le ?_ h₁
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  have ha' : 0 < x a ^ 2 := by positivity [show x a ≠ 0 from ha]
  have n₁ : 0 ≤ ∑ a ∈ Sᶜ, x a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n₂ : 0 ≤ ∑ a ∈ S, x a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases haS : a ∈ S
  · have := single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) haS
    have : 0 < ∑ a ∈ S, x a ^ 2 := lt_of_lt_of_le ha' this
    positivity
  · have := single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (mem_compl.mpr haS)
    have : 0 < ∑ a ∈ Sᶜ, x a ^ 2 := lt_of_lt_of_le ha' this
    positivity

theorem det_reduced (hg : 0 ≤ g) :
    (reduced M S e g).det = g ^ S.card * (reduced M S e 1).det := by
  set D : Matrix ι ι ℝ := diagonal fun a => if a ∈ S then Real.sqrt g else 1
  have h : reduced M S e g = D * reduced M S e 1 * D := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a ∈ S <;> simp [reduced, ha, Real.mul_self_sqrt hg]
    · by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [reduced, ha, hb, hab]
  have hD : D.det * D.det = g ^ S.card := by
    rw [det_diagonal, ← prod_mul_distrib]
    have : ∀ a, (if a ∈ S then Real.sqrt g else 1) * (if a ∈ S then Real.sqrt g else 1) =
        if a ∈ S then g else 1 := fun a => by split_ifs <;> simp [Real.mul_self_sqrt hg]
    rw [prod_congr rfl fun a _ => this a, prod_ite_mem, univ_inter, prod_const]
  rw [h, det_mul, det_mul, ← hD]; ring

theorem trace_reduced (hs : M.IsSymm) (hM : ∀ x, κ * ∑ a, x a ^ 2 ≤ quad M x) (hκ : 0 < κ)
    (he : ∀ a ∉ S, e a ≤ κ / 2) (he0 : ∀ a ∉ S, 0 ≤ e a) (hg : κ ≤ g) (hd : ∀ a, M a a ≤ g) :
    ((reduced M S e g)⁻¹ * M).trace - Fintype.card ι ≤ 2 / κ * ∑ a ∈ Sᶜ, e a := by
  have hg0 : 0 < g := hκ.trans_le hg
  have hP := reduced_posDef hs hM hκ he hg0
  set N := reduced M S e g with hN
  have hu : IsUnit N.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have h₁ : N⁻¹ * N = 1 := nonsing_inv_mul N hu
  have h₂ : N * N⁻¹ = 1 := mul_nonsing_inv N hu
  have hsW : (N⁻¹)ᵀ = N⁻¹ := by
    rw [transpose_nonsing_inv]
    have := hP.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [this]
  -- the columns of the inverse in `S`
  have col : ∀ a b, b ∈ S → N⁻¹ a b = if a = b then g⁻¹ else 0 := by
    intro a b hb
    have h₃ : N *ᵥ Pi.single b 1 = g • Pi.single b (1 : ℝ) := by
      ext c
      rw [mulVec_single_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp only [hN, reduced, col_apply, of_apply, hb, or_true, if_true]
      split_ifs <;> simp
    have h₄ : N⁻¹ *ᵥ Pi.single b 1 = g⁻¹ • Pi.single b (1 : ℝ) := by
      have := congrArg (fun v => N⁻¹ *ᵥ v) h₃
      beta_reduce at this
      rw [mulVec_mulVec, h₁, one_mulVec, mulVec_smul] at this
      conv_rhs => rw [this, smul_smul, inv_mul_cancel₀ hg0.ne', one_smul]
    have h₅ := congrFun h₄ a
    rw [mulVec_single_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h₅
    rw [show N⁻¹ a b = N⁻¹.col b a from rfl, h₅]
    split_ifs <;> simp
  have row : ∀ a b, a ∈ S → N⁻¹ a b = if a = b then g⁻¹ else 0 := by
    intro a b ha
    have := col b a ha
    rw [← hsW, transpose_apply, this]
    simp only [eq_comm]
  -- the diagonal of the inverse
  have dia : ∀ a, N⁻¹ a a ≤ 2 / κ := by
    intro a
    set y := N⁻¹ *ᵥ Pi.single a 1 with hy
    have hya : y a = N⁻¹ a a := by rw [hy, mulVec_single_one]; rfl
    have h₃ : quad N y = y a := by
      rw [quad, hy, mulVec_mulVec, h₂, one_mulVec, dotProduct_single_one]
    have h₄ := reduced_lower hM he (μ := g) y
    rw [← hN, h₃] at h₄
    have h₅ : κ / 2 * y a ^ 2 ≤ y a := by
      refine le_trans ?_ h₄
      have n₁ : 0 ≤ ∑ a ∈ Sᶜ, y a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have n₂ : 0 ≤ ∑ a ∈ S, y a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      by_cases haS : a ∈ S
      · have := single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) haS
        nlinarith
      · have := single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) (mem_compl.mpr haS)
        nlinarith
    rw [← hya, le_div_iff₀ hκ]
    by_contra hlt
    have : 0 < y a := by nlinarith
    nlinarith
  have h₆ : (N⁻¹ * M).trace - Fintype.card ι = ∑ a, ∑ b, N⁻¹ a b * (M b a - N b a) := by
    have : ((Fintype.card ι : ℕ) : ℝ) = (N⁻¹ * N).trace := by rw [h₁, trace_one]
    have tr : ∀ X : Matrix ι ι ℝ, (N⁻¹ * X).trace = ∑ a, ∑ b, N⁻¹ a b * X b a := fun X => by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [this, tr, tr]
    simp only [mul_sub, sum_sub_distrib]
  rw [h₆]
  have h₇ : ∀ a b, N⁻¹ a b * (M b a - N b a) ≤
      if a = b then (if a ∈ S then 0 else 2 / κ * e a) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a ∈ S
      · rw [col a a ha]
        simp only [hN, reduced, of_apply, ha, or_true, if_true]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hd a])
      · have : M a a - N a a = e a := by simp [hN, reduced, ha]
        rw [this, if_pos rfl, if_neg ha]
        exact mul_le_mul_of_nonneg_right (dia a) (he0 a ha)
    · rw [if_neg hab]
      by_cases ha : a ∈ S
      · rw [row a b ha, if_neg hab, zero_mul]
      · by_cases hb : b ∈ S
        · rw [col a b hb, if_neg hab, zero_mul]
        · have : M b a - N b a = 0 := by simp [hN, reduced, ha, hb, Ne.symm hab]
          rw [this, mul_zero]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => h₇ a b).trans (le_of_eq ?_)
  simp only [Finset.sum_ite_eq, mem_univ, if_true]
  rw [sum_ite, sum_const_zero, zero_add, mul_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext; simp

/-- **Comparison of masses.** -/
theorem gauss_compare (hs : M.IsSymm) (hM : ∀ x, κ * ∑ a, x a ^ 2 ≤ quad M x) (hκ : 0 < κ)
    (he : ∀ a ∉ S, e a ≤ κ / 2) (he0 : ∀ a ∉ S, 0 ≤ e a) (hg : κ ≤ g) (hd : ∀ a, M a a ≤ g) :
    Integrable (fun x : ι → ℝ => Real.exp (-(quad (reduced M S e 1) x) / 2)) ∧
      ∫ x, Real.exp (-(quad (reduced M S e 1) x) / 2) ≤
        Real.sqrt g ^ S.card * Real.exp (1 / κ * ∑ a ∈ Sᶜ, e a) *
          ∫ x, Real.exp (-(quad M x) / 2) := by
  have hg0 : 0 < g := hκ.trans_le hg
  have h₁ := reduced_posDef hs hM hκ he one_pos
  have hP := reduced_posDef hs hM hκ he hg0
  have h₀ : M.PosDef := by
    have h := reduced_posDef (S := ∅) (e := 0) hs hM hκ (fun _ _ => (half_pos hκ).le) one_pos
    have : reduced M ∅ 0 1 = M := by ext a b; simp [reduced]
    rwa [this] at h
  refine ⟨gauss_integrable h₁, ?_⟩
  rw [gauss_integral h₁, gauss_integral h₀]
  have hdet := det_le_trace h₀ hP
  have ht := trace_reduced hs hM hκ he he0 hg hd
  rw [det_reduced hg0.le] at hdet
  set T := ∑ a ∈ Sᶜ, e a
  have h₂ : M.det ≤ (Real.sqrt g ^ S.card * Real.exp (1 / κ * T)) ^ 2 * (reduced M S e 1).det := by
    refine hdet.trans ?_
    have e₁ : (Real.sqrt g ^ S.card * Real.exp (1 / κ * T)) ^ 2 =
        g ^ S.card * Real.exp (2 / κ * T) := by
      rw [mul_pow, ← pow_mul, mul_comm S.card, pow_mul, Real.sq_sqrt hg0.le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [e₁, mul_right_comm]
    have := h₁.det_pos
    gcongr
  have h₃ : Real.sqrt M.det ≤ Real.sqrt g ^ S.card * Real.exp (1 / κ * T) *
      Real.sqrt (reduced M S e 1).det := by
    refine (Real.sqrt_le_sqrt h₂).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have p₁ := Real.sqrt_pos.mpr h₁.det_pos
  have p₀ := Real.sqrt_pos.mpr h₀.det_pos
  rw [mul_div_assoc', div_le_div_iff₀ p₁ p₀]
  calc Real.sqrt (2 * Real.pi) ^ Fintype.card ι * Real.sqrt M.det
      ≤ Real.sqrt (2 * Real.pi) ^ Fintype.card ι * (Real.sqrt g ^ S.card *
          Real.exp (1 / κ * T) * Real.sqrt (reduced M S e 1).det) := by gcongr
    _ = _ := by ring

end Compare

end

end DesignCount
