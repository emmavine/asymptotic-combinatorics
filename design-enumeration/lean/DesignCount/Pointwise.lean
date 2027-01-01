module

public import DesignCount.Scheme
public import DesignCount.Gauss

@[expose] public section

/-!
# The deformed integrand away from the peaks

`moved_bound` bounds the deformed integrand at every point of the torus. At a point which is
not close to a peak, and whose closest peak is `0`, `moved_gauss` compares it with a Gaussian
function in the coordinates outside an enlarged set, with a gain for every large coordinate.
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

/-- A periodic cutoff at scale `r`. -/
structure Cutoff (h : ℕ) (r C₀ : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  period : ∀ x (m : ℤ), χ (x + m * (2 * Real.pi / h)) = χ x
  small : ∀ x, |χ x| ≤ 2 * r
  deriv_le : ∀ x, |deriv χ x| ≤ C₀
  near : ∀ x, |x| ≤ r → χ x = x ∧ deriv χ x = 1

theorem turn_eq_abs {x : ℝ} (hx : |x| ≤ Real.pi) : turn x = |x| := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  refine (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) hp).mpr ?_
  rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]

variable {t q n k h : ℕ} {p z ρ C₀ r : ℝ} {χ : ℝ → ℝ}

/-- The error for one large coordinate. -/
def loss (b m τ : ℝ) : ℝ := 3 / 2 * (b * τ) ^ 2 + b * m * (b * τ) + 2 * (b * m + b * τ) ^ 3

/-- The energy of a point. -/
def energy (q : ℕ) (F : Finset (Blocks t n)) (x : Blocks t n → ℝ) : ℝ :=
  (∑ B ∈ univ.filter (fun B : Blocks q n => ¬ Touched F B), realSum x B ^ 2) / 2 +
    (∑ B ∈ univ.filter (Touched (q := q) F), turn (realSum x B) ^ 2) / 60

theorem inner_mem (S : Scheme t q n k p z ρ C₀) (hχ : Cutoff h (z * ρ / 8) C₀ χ)
    (x : Blocks t n → ℝ) : inner χ z x ∈ ball (0 : Blocks t n → ℂ) (ρ / 2) := by
  have hz := S.z_pos
  have hρ := S.ρ_pos
  refine mem_ball_zero_iff.mpr ((inner_norm hz (by positivity) hχ.small x).trans_lt ?_)
  have : z⁻¹ * (2 * (z * ρ / 8)) = ρ / 4 := by field_simp; norm_num
  rw [this]; linarith

/-- **The pointwise bound.** -/
theorem moved_bound (S : Scheme t q n k p z ρ C₀) (hχ : Cutoff h (z * ρ / 8) C₀ χ)
    {x : Blocks t n → ℝ} (hx : ∀ a, |x a| ≤ Real.pi) :
    ‖moved (normalMap t q n k p z ρ) χ z (integrand t q n p) x‖ ≤
      Real.exp ((logConst t q n k p z).re + rest t q n k z ρ) *
        Real.exp ((large (z * ρ / 8) x).card * (Real.log 2 + p * (1 - p) * topIndex t q n *
          loss (q.choose t) (z * ρ / 4) (z * drift t q k z ρ)) -
          p * (1 - p) * energy q (large (z * ρ / 8) x) x) := by
  classical
  have hz := S.z_pos
  have hρ := S.ρ_pos
  have hv := S.v_pos
  set T := normalMap t q n k p z ρ with hT
  set F := large (z * ρ / 8) x with hF
  set w := inner χ z x with hw
  let W : Blocks t n → ℝ := fun a => χ (x a)
  have hwb : w ∈ ball (0 : Blocks t n → ℂ) (ρ / 2) := inner_mem S hχ x
  have N := S.normal
  have hnF : ∀ a ∉ F, |x a| ≤ z * ρ / 8 := fun a ha => by
    have : ¬ (z * ρ / 8 < turn (x a)) := fun h => ha (mem_large.mpr h)
    rwa [not_lt, turn_eq_abs (hx a)] at this
  -- the determinant
  have ht0 : 0 ≤ tilt t q k z ρ := by
    have h₁ := S.sizeR_nonneg
    have h₂ := inverseConst_nonneg t q t
    unfold tilt
    exact sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hC₀ := S.C_nonneg
  have hdet := det_columns (M := excess T w) (s := tilt t q k z ρ) (C := C₀)
    (fun j => N.columns w hwb j) (by nlinarith [S.tilt_le, mul_nonneg hC₀ ht0]) hC₀ S.tilt_le
    (fun j => ((deriv χ (x j) : ℝ) : ℂ))
    (fun j => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hχ.deriv_le _) F
    (fun j hj => by rw [(hχ.near _ (hnF j hj)).2, Complex.ofReal_one])
  rw [det_excess] at hdet
  -- the product
  have hfield : ‖field T χ z x‖ ≤ z * drift t q k z ρ := by
    have h₁ := N.close w hwb
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hz.le S.drift_nonneg)).mpr fun a => ?_
    have e : field T χ z x a = z * (T w - w) a := by
      have : (χ (x a) : ℂ) = z * w a := by
        rw [hw, inner, ← Complex.ofReal_mul, mul_inv_cancel_left₀ hz.ne']
      rw [field, Pi.sub_apply, mul_sub, ← this]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ a).trans h₁) hz.le
  have hprod := product_bound S.p_pos S.p_lt S.htq.le F (x := x) (w := W) (f := field T χ z x)
    (fun a ha => (hχ.near _ (hnF a ha)).1.symm) (m := z * ρ / 4) (τ := z * drift t q k z ρ)
    (fun a => (hχ.small _).trans (le_of_eq (by ring))) hfield (by
      have := S.drift_le
      rwa [show z * ρ / 4 + z * drift t q k z ρ = z * (ρ / 4 + drift t q k z ρ) by ring])
  have hW : (fun a => (W a : ℂ) + field T χ z x a) = (z : ℂ) • T w := by
    funext a; simp [W, field, hw]
  rw [hW] at hprod
  obtain ⟨E, hE, hval⟩ := S.value hwb
  have hnorm : ‖integrand t q n p ((z : ℂ) • T w)‖ * ‖(fderiv ℂ T w).det‖ ≤
      Real.exp ((logConst t q n k p z).re + rest t q n k z ρ) *
        Real.exp (-(p * (1 - p) * (∑ B : Blocks q n, realSum W B ^ 2) / 2)) := by
    rw [← norm_mul, hval, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hform : form t q n w w = ((p * (1 - p) * ∑ B : Blocks q n, realSum W B ^ 2 : ℝ) : ℂ) := by
      have h₁ := form_real (q := q) W z⁻¹
      rw [show w = fun a => ((z⁻¹ * W a : ℝ) : ℂ) from rfl, h₁]
      congr 2
      have hd : (topIndex t q n : ℝ) ≠ 0 := by exact_mod_cast S.d_pos.ne'
      have hs := S.scale
      field_simp
      linear_combination -hs
    rw [hform, show (-(1 / 2) * ((p * (1 - p) * ∑ B : Blocks q n, realSum W B ^ 2 : ℝ) : ℂ) +
        logConst t q n k p z + E) = ((-(1 / 2) * (p * (1 - p) * ∑ B : Blocks q n,
        realSum W B ^ 2) : ℝ) : ℂ) + logConst t q n k p z + E by push_cast; ring,
      Complex.add_re, Complex.add_re, Complex.ofReal_re]
    have := (Complex.re_le_norm E).trans hE
    linarith
  rw [moved, norm_mul]
  set X₁ := ‖integrand t q n p ((z : ℂ) • T w)‖
  set X₂ := ‖(fderiv ℂ T w).det‖
  have n₁ : 0 ≤ X₁ := norm_nonneg _
  have n₂ : 0 ≤ X₂ := norm_nonneg _
  have h2 : (2 : ℝ) ^ F.card = Real.exp (F.card * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  refine (mul_le_mul hdet hprod (norm_nonneg _) (by positivity)).trans ?_
  rw [h2]
  set Y := Real.exp (p * (1 - p) * (∑ B ∈ univ.filter (Touched (q := q) F),
        (realSum W B ^ 2 / 2 - turn (realSum x B) ^ 2 / 60)) + p * (1 - p) * topIndex t q n *
        F.card * (3 / 2 * (q.choose t * (z * drift t q k z ρ)) ^ 2 +
          q.choose t * (z * ρ / 4) * (q.choose t * (z * drift t q k z ρ)) +
          2 * (q.choose t * (z * ρ / 4) + q.choose t * (z * drift t q k z ρ)) ^ 3)) with hY
  calc Real.exp (F.card * Real.log 2) * X₂ * (X₁ * Y) =
        (X₁ * X₂) * (Real.exp (F.card * Real.log 2) * Y) := by ring
    _ ≤ (Real.exp ((logConst t q n k p z).re + rest t q n k z ρ) *
        Real.exp (-(p * (1 - p) * (∑ B : Blocks q n, realSum W B ^ 2) / 2))) *
          (Real.exp (F.card * Real.log 2) * Y) := by gcongr
    _ = Real.exp ((logConst t q n k p z).re + rest t q n k z ρ) *
        (Real.exp (-(p * (1 - p) * (∑ B : Blocks q n, realSum W B ^ 2) / 2)) *
          Real.exp (F.card * Real.log 2) * Y) := by ring
    _ = _ := by
        congr 1
        rw [hY, ← Real.exp_add, ← Real.exp_add]
        congr 1
        have s₁ : ∑ B : Blocks q n, realSum W B ^ 2 =
            ∑ B ∈ univ.filter (Touched (q := q) F), realSum W B ^ 2 +
            ∑ B ∈ univ.filter (fun B : Blocks q n => ¬ Touched F B), realSum x B ^ 2 := by
          rw [← sum_filter_add_sum_filter_not univ (Touched (q := q) F)]
          congr 1
          refine sum_congr rfl fun B hB => ?_
          have hB' := (mem_filter.mp hB).2
          congr 1
          refine sum_congr rfl fun a _ => ?_
          split_ifs with haB
          · exact (hχ.near _ (hnF a fun haF => hB' ⟨a, haF, haB⟩)).1
          · rfl
        rw [s₁, sum_sub_distrib, ← sum_div, ← sum_div, energy, loss]
        ring

/-! ## The Gaussian comparison -/

/-- The matrix `v Aᵀ A`. -/
def gramMat (t q n : ℕ) (p : ℝ) : Matrix (Blocks t n) (Blocks t n) ℝ :=
  (p * (1 - p)) • ((incidence t q n).transpose * incidence t q n)

theorem incidence_mulVec (x : Blocks t n → ℝ) (B : Blocks q n) :
    ((incidence t q n).mulVec x) B = realSum x B := by
  simp only [Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, realSum]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

theorem quad_gram (x : Blocks t n → ℝ) :
    quad (gramMat t q n p) x = p * (1 - p) * ∑ B : Blocks q n, realSum x B ^ 2 := by
  rw [quad, gramMat, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, smul_eq_mul]
  congr 1
  simp only [dotProduct, incidence_mulVec, sq]

theorem gram_symm : (gramMat t q n p).IsSymm := by
  rw [Matrix.IsSymm, gramMat, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem gram_diag (htq : t ≤ q) (a : Blocks t n) :
    gramMat t q n p a a = p * (1 - p) * topIndex t q n := by
  rw [gramMat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  have : ∀ B : Blocks q n, (incidence t q n).transpose a B * incidence t q n B a =
      if a.1 ⊆ B.1 then 1 else 0 := fun B => by
    simp only [Matrix.transpose_apply, incidence, Matrix.of_apply]; split_ifs <;> simp
  rw [sum_congr rfl fun B _ => this B, ← sum_filter, sum_const, card_star htq, nsmul_eq_mul, mul_one]

/-- The weights which measure the influence of `P`. -/
def influence (q : ℕ) (p : ℝ) (P : Finset (Blocks t n)) (a : Blocks t n) : ℝ :=
  2 * q.choose t * (p * (1 - p)) * meets q P a

/-- The squares of the sums in the touched blocks. -/
theorem touched_squares (P : Finset (Blocks t n)) (x : Blocks t n → ℝ) :
    ∑ B ∈ univ.filter (Touched (q := q) P), realSum (off P x) B ^ 2 ≤
      q.choose t * ∑ a ∈ Pᶜ, meets q P a * x a ^ 2 := by
  have h₁ : ∀ B : Blocks q n, realSum (off P x) B ^ 2 ≤
      q.choose t * ∑ a : Blocks t n, if a.1 ⊆ B.1 then off P x a ^ 2 else 0 := by
    intro B
    rw [realSum, ← sum_filter, ← sum_filter]
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    rw [card_inside]
  calc _ ≤ ∑ B ∈ univ.filter (Touched (q := q) P), (q.choose t : ℝ) *
        ∑ a : Blocks t n, (if a.1 ⊆ B.1 then off P x a ^ 2 else 0) := sum_le_sum fun B _ => h₁ B
    _ = q.choose t * ∑ a : Blocks t n, meets q P a * off P x a ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, meets]
        congr 3
        exact filter_congr fun _ _ => and_comm
    _ = _ := by
        congr 1
        rw [← sum_add_sum_compl P, sum_eq_zero fun a ha => by simp [off, ha], zero_add]
        exact sum_congr rfl fun a ha => by simp [off, mem_compl.mp ha]

/-- **The energy controls a quadratic form and the number of large coordinates.** -/
theorem energy_bound (htq : t < q) {K : ℝ} (hK : 0 < K) {F P : Finset (Blocks t n)} (hFP : F ⊆ P)
    {x : Blocks t n → ℝ} {G : ℝ}
    (hG : G ≤ K * ∑ B : Blocks q n, turn (realSum (part P x) B) ^ 2) :
    (∑ B : Blocks q n, realSum (off P x) B ^ 2) / 2 -
      q.choose t * ∑ a ∈ Pᶜ, meets q P a * x a ^ 2 + G / (120 * K) ≤ energy q F x := by
  classical
  have hsplit : ∀ B : Blocks q n, realSum x B = realSum (off P x) B + realSum (part P x) B := by
    intro B
    rw [← realSum_add]
    congr 1
    funext a
    by_cases ha : a ∈ P <;> simp [off, part, ha]
  have hun : ∀ B : Blocks q n, ¬ Touched P B → realSum (part P x) B = 0 := by
    intro B hB
    refine sum_eq_zero fun a _ => ?_
    split_ifs with haB
    · exact if_neg fun haP => hB ⟨a, haP, haB⟩
    · rfl
  have hone : ∀ B : Blocks q n, (if Touched P B then turn (realSum x B) ^ 2 / 60 else
      realSum x B ^ 2 / 2) ≤ if Touched F B then turn (realSum x B) ^ 2 / 60 else
        realSum x B ^ 2 / 2 := by
    intro B
    have h₁ : turn (realSum x B) ^ 2 ≤ realSum x B ^ 2 := by
      rw [← sq_abs (realSum x B)]
      exact pow_le_pow_left₀ (turn_nonneg _) (turn_le_abs _) 2
    by_cases hF : Touched F B
    · have hP : Touched P B := by
        obtain ⟨s, hs, hsB⟩ := hF
        exact ⟨s, hFP hs, hsB⟩
      rw [if_pos hF, if_pos hP]
    · rw [if_neg hF]
      split_ifs
      · nlinarith [sq_nonneg (realSum x B)]
      · exact le_rfl
  have htwo : ∀ B : Blocks q n, realSum (off P x) B ^ 2 / 2 -
      (if Touched P B then realSum (off P x) B ^ 2 else 0) +
      turn (realSum (part P x) B) ^ 2 / 120 ≤
        if Touched P B then turn (realSum x B) ^ 2 / 60 else realSum x B ^ 2 / 2 := by
    intro B
    split_ifs with hB
    · have h₁ : turn (realSum (part P x) B) ≤ turn (realSum x B) + |realSum (off P x) B| := by
        have h₂ := turn_add (realSum x B) (-realSum (off P x) B)
        rw [hsplit B, add_neg_cancel_comm, ← hsplit B] at h₂
        exact h₂.trans (add_le_add_right ((turn_le_abs _).trans (abs_neg _).le) _)
      have h₃ := turn_nonneg (realSum (part P x) B)
      have h₄ := sq_abs (realSum (off P x) B)
      nlinarith [sq_nonneg (turn (realSum x B) - |realSum (off P x) B|)]
    · rw [hsplit B, hun B hB]
      have : turn 0 = 0 := by simp [turn]
      rw [this]; simp
  have hE : energy q F x = ∑ B : Blocks q n, if Touched F B then turn (realSum x B) ^ 2 / 60 else
      realSum x B ^ 2 / 2 := by
    rw [energy, sum_ite, sum_div, sum_div, add_comm]
  rw [hE]
  refine le_trans ?_ (sum_le_sum fun B _ => (htwo B).trans (hone B))
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← sum_filter]
  have h₅ := touched_squares (q := q) P x
  have h₆ : G / (120 * K) ≤ (∑ B : Blocks q n, turn (realSum (part P x) B) ^ 2) / 120 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **The bound outside the peaks.** -/
theorem moved_gauss (S : Scheme t q n k p z ρ C₀) (hχ : Cutoff h (z * ρ / 8) C₀ χ)
    {x : Blocks t n → ℝ} (hx : ∀ a, |x a| ≤ Real.pi) {K : ℝ} (hK : 0 < K)
    {P : Finset (Blocks t n)} (hFP : large (z * ρ / 8) x ⊆ P)
    (hG : topIndex t q n * ((z * ρ / 8) ^ 2 * (large (z * ρ / 8) x).card) ≤
      K * ∑ B : Blocks q n, turn (realSum (part P x) B) ^ 2) :
    ‖moved (normalMap t q n k p z ρ) χ z (integrand t q n p) x‖ ≤
      Real.exp ((logConst t q n k p z).re + rest t q n k z ρ) *
        Real.exp ((large (z * ρ / 8) x).card * (Real.log 2 + p * (1 - p) * topIndex t q n *
          loss (q.choose t) (z * ρ / 4) (z * drift t q k z ρ) - ρ ^ 2 / (7680 * K)) + 5 * P.card) *
        Real.exp (-(quad (reduced (gramMat t q n p) P (influence q p P) 1) x) / 2) := by
  have hv := S.v_pos
  refine (moved_bound S hχ hx).trans ?_
  rw [mul_assoc (Real.exp _) (Real.exp _) (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h₁ := mul_le_mul_of_nonneg_left (energy_bound S.htq hK hFP hG) hv.le
  rw [quad_reduced, quad_gram]
  have h₂ : ∑ a ∈ P, x a ^ 2 ≤ 10 * P.card := by
    have : ∀ a ∈ P, x a ^ 2 ≤ 10 := fun a _ => by
      rw [← sq_abs]
      have := Real.pi_lt_d2
      have := Real.pi_pos
      have := hx a
      nlinarith [abs_nonneg (x a)]
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have h₃ : ∑ a ∈ Pᶜ, influence q p P a * x a ^ 2 =
      2 * (p * (1 - p)) * (q.choose t * ∑ a ∈ Pᶜ, meets q P a * x a ^ 2) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [influence]; ring
  rw [h₃]
  have h₄ : p * (1 - p) * (topIndex t q n * ((z * ρ / 8) ^ 2 * (large (z * ρ / 8) x).card) /
      (120 * K)) = (large (z * ρ / 8) x).card * (ρ ^ 2 / (7680 * K)) := by
    have hs := S.scale
    have : p * (1 - p) * (topIndex t q n * ((z * ρ / 8) ^ 2 * (large (z * ρ / 8) x).card) /
      (120 * K)) = (z ^ 2 * (p * (1 - p) * topIndex t q n)) * ((large (z * ρ / 8) x).card *
        (ρ ^ 2 / (7680 * K))) := by field_simp; ring
    rw [this, hs, one_mul]
  nlinarith

end

end DesignCount
