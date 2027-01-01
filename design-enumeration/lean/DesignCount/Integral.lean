module

public import DesignCount.Torus

@[expose] public section

/-!
# The integral over the torus

The integral of the integrand is the number of peaks times the exponential of the constant of
the normal form times a Gaussian mass, up to an explicit relative error (`integral_estimate`).
-/

namespace DesignCount

open MeasureTheory Set Filter Topology Metric

noncomputable section

variable {t q n k h lam : ℕ} {p z ρ C₀ : ℝ} {χ : ℝ → ℝ}

theorem integrand_differentiable (t q n : ℕ) (p : ℝ) : Differentiable ℂ (integrand t q n p) := by
  have h : ∀ B : Blocks q n, Differentiable ℂ fun y : Blocks t n → ℂ => phi p (lineSum y B) := by
    intro B
    have : Differentiable ℂ fun y : Blocks t n → ℂ => lineSum y B := by
      simp only [← line_apply]; exact (line (t := t) B).differentiable
    exact (phi_differentiable p).comp this
  unfold integrand
  fun_prop

/-- Translation by a multiple of the period of the cutoff. -/
theorem moved_shift (T : (Blocks t n → ℂ) → Blocks t n → ℂ) (hh : 0 < h) {r : ℝ}
    (hχ : Cutoff h r C₀ χ) {I : (Blocks t n → ℂ) → ℂ} {w : Blocks t n → ℝ}
    (hw : ∀ a, ∃ m : ℤ, w a = m * (2 * Real.pi / h))
    (hI : ∀ y : Blocks t n → ℂ, I (fun a => y a + w a) = I y) (x : Blocks t n → ℝ) :
    moved T χ z I (fun a => x a + w a) = moved T χ z I x := by
  have h₁ : ∀ a, χ (x a + w a) = χ (x a) := fun a => by
    obtain ⟨m, hm⟩ := hw a; rw [hm]; exact hχ.period _ _
  have h₂ : ∀ a, deriv χ (x a + w a) = deriv χ (x a) := fun a => by
    obtain ⟨m, hm⟩ := hw a
    have : (fun y => χ (y + w a)) = χ := funext fun y => by rw [hm]; exact hχ.period _ _
    conv_rhs => rw [← this]
    rw [deriv_comp_add_const]
  have h₃ : inner χ z (fun a => x a + w a) = inner χ z x := by
    funext a; simp only [inner, h₁]
  have h₄ : field T χ z (fun a => x a + w a) = field T χ z x := by
    funext a; simp only [field, h₁, h₃]
  rw [moved, moved, h₃, h₄]
  simp only [h₂]
  congr 1
  refine Eq.trans (congrArg I ?_) (hI _)
  funext a
  push_cast; ring

theorem moved_periodic (T : (Blocks t n → ℂ) → Blocks t n → ℂ) (hh : 0 < h) {r : ℝ}
    (hχ : Cutoff h r C₀ χ) (htq : t < q) (hn : 2 * q ≤ n) :
    Periodic' (moved T χ z (integrand t q n (density t q n lam))) := fun x m => by
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  refine moved_shift T hh hχ (w := fun a => m a * (2 * Real.pi)) (fun a => ⟨m a * h, ?_⟩)
    (fun y => integrand_periodic htq hn m y) x
  push_cast; field_simp

theorem moved_peak [NeZero h] (T : (Blocks t n → ℂ) → Blocks t n → ℂ) {r : ℝ}
    (hχ : Cutoff h r C₀ χ) (htq : t < q) (hn : 2 * q ≤ n) (hdiv : Divisible t q n lam)
    (P : Peaks t q n h) (x : Blocks t n → ℝ) :
    moved T χ z (integrand t q n (density t q n lam)) (fun a => x a - peakPoint P a) =
      moved T χ z (integrand t q n (density t q n lam)) x := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  rw [← moved_shift T hh hχ (w := peakPoint P) (fun a => ⟨(P.1 a).val, ?_⟩)
    (integrand_peak htq hn hdiv P) fun a => x a - peakPoint P a]
  · simp only [sub_add_cancel]
  · rw [peakPoint]; push_cast; ring

/-- The value in the central box. -/
theorem moved_center (S : Scheme t q n k p z ρ C₀) (hχ : Cutoff h (z * ρ / 8) C₀ χ)
    {x : Blocks t n → ℝ} (hx : ∀ a, |x a| ≤ z * ρ / 8) :
    ∃ E : ℂ, ‖E‖ ≤ rest t q n k z ρ ∧
      moved (normalMap t q n k p z ρ) χ z (integrand t q n p) x =
        Complex.exp (((-(quad (gramMat t q n p) x) / 2 : ℝ) : ℂ) + logConst t q n k p z + E) := by
  have hz := S.z_pos
  set T := normalMap t q n k p z ρ
  have hwb := inner_mem S hχ x
  obtain ⟨E, hE, hval⟩ := S.value hwb
  refine ⟨E, hE, ?_⟩
  have h₁ : ∀ a, χ (x a) = x a := fun a => (hχ.near _ (hx a)).1
  have hd : (Matrix.diagonal fun j => ((deriv χ (x j) : ℝ) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext j
    rw [(hχ.near _ (hx j)).2, Complex.ofReal_one]
  have hW : (fun a => (x a : ℂ) + field T χ z x a) = (z : ℂ) • T (inner χ z x) := by
    funext a; simp [field, h₁]
  rw [moved, hd, Matrix.mul_one, det_excess, hW, mul_comm, hval]
  have hin : inner χ z x = fun a => ((z⁻¹ * x a : ℝ) : ℂ) := by
    funext a; rw [inner, h₁]
  rw [hin, form_real (q := q) x z⁻¹, quad_gram]
  have hdR : (topIndex t q n : ℝ) ≠ 0 := by exact_mod_cast S.d_pos.ne'
  have hs := S.scale
  have hv : z⁻¹ ^ 2 * (topIndex t q n : ℝ)⁻¹ = p * (1 - p) := by
    field_simp
    linear_combination -hs
  rw [hv]
  congr 3
  push_cast
  ring

/-- The Gaussian mass. -/
def mass (t q n : ℕ) (p : ℝ) : ℝ := ∫ x, Real.exp (-(quad (gramMat t q n p) x) / 2)

theorem quad_continuous {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) : Continuous (quad M) := by
  unfold quad dotProduct Matrix.mulVec dotProduct
  fun_prop

/-- The sum over the nonempty sets. -/
theorem sum_sets {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℝ) :
    ∑ F ∈ (Finset.univ : Finset (Finset ι)).erase ∅, Real.exp (F.card * X) ≤
      Real.exp (Fintype.card ι * Real.exp X) - 1 := by
  have h₁ : ∑ F : Finset ι, Real.exp (F.card * X) = (Real.exp X + 1) ^ Fintype.card ι := by
    rw [← Fintype.sum_pow_mul_eq_add_pow]
    exact Finset.sum_congr rfl fun F _ => by rw [one_pow, mul_one, ← Real.exp_nat_mul]
  have h₂ := Finset.add_sum_erase (Finset.univ : Finset (Finset ι))
    (fun F => Real.exp (F.card * X)) (Finset.mem_univ ∅)
  rw [h₁] at h₂
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Real.exp_zero] at h₂
  have h₃ : (Real.exp X + 1) ^ Fintype.card ι ≤ Real.exp (Fintype.card ι * Real.exp X) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  linarith

/-- The exponent attached to one large coordinate. -/
def cost (t q n k : ℕ) (p z ρ K A : ℝ) : ℝ :=
  Real.log 2 + p * (1 - p) * topIndex t q n *
    loss (q.choose t) (z * ρ / 4) (z * drift t q k z ρ) - ρ ^ 2 / (7680 * K) +
      A * (1 + Real.log (p * (1 - p) * topIndex t q n))

/-- The relative error of the estimate. -/
def relError (t q n k : ℕ) (p z ρ K A : ℝ) : ℝ :=
  Real.exp (rest t q n k z ρ) * (Real.exp (n.choose t * Real.exp (cost t q n k p z ρ K A)) - 1) +
    (2 * rest t q n k z ρ + n.choose t * Real.exp (1 / 2 - ρ ^ 2 / (256 * K)))

section Gaps

variable {K : ℝ}

/-- The spectral gap for the matrix `v Aᵀ A`. -/
theorem gram_gap (htq : t < q) : ∃ K : ℝ, 1 ≤ K ∧ ∀ n ≥ 2 * q, ∀ p : ℝ, 0 ≤ p * (1 - p) →
    ∀ x : Blocks t n → ℝ,
      p * (1 - p) * topIndex t q n / K * ∑ a, x a ^ 2 ≤ quad (gramMat t q n p) x := by
  obtain ⟨K, hK, H⟩ := spectral_gap htq
  refine ⟨max 1 K, le_max_left _ _, fun n hn p hv x => ?_⟩
  let θ : Finset (Fin n) → ℝ := fun S => if hS : S.card = t then x ⟨S, hS⟩ else 0
  have hθ : ∀ a : Blocks t n, θ a.1 = x a := fun a => dif_pos a.2
  have h₁ := H n (by omega) θ
  rw [← sum_blocks fun a => θ a ^ 2, ← sum_blocks fun B => blockSum t θ B ^ 2] at h₁
  have h₂ : ∀ B : Blocks q n, blockSum t θ B.1 = realSum x B := fun B => by
    rw [blockSum_blocks]; simp only [hθ]; rfl
  simp only [hθ, h₂] at h₁
  rw [quad_gram, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h₃ : 0 ≤ ∑ B : Blocks q n, realSum x B ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ = p * (1 - p) * (topIndex t q n * ∑ a, x a ^ 2) := by ring
    _ ≤ p * (1 - p) * (K * ∑ B : Blocks q n, realSum x B ^ 2) := by gcongr
    _ ≤ p * (1 - p) * (max 1 K * ∑ B : Blocks q n, realSum x B ^ 2) := by
        gcongr; exact le_max_right _ _
    _ = _ := by ring

theorem gram_posDef {n : ℕ} {p κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ x : Blocks t n → ℝ, κ * ∑ a, x a ^ 2 ≤ quad (gramMat t q n p) x) :
    (gramMat t q n p).PosDef := by
  have h := reduced_posDef (S := ∅) (e := 0) gram_symm hgap hκ
    (fun _ _ => (half_pos hκ).le) one_pos
  have : reduced (gramMat t q n p) ∅ 0 1 = gramMat t q n p := by ext a b; simp [reduced]
  rwa [this] at h

/-- The central part. -/
theorem center_estimate (S : Scheme t q n k p z ρ C₀) (hχ : Cutoff h (z * ρ / 8) C₀ χ)
    (hK : 1 ≤ K) (hgap : ∀ x : Blocks t n → ℝ,
      p * (1 - p) * topIndex t q n / K * ∑ a, x a ^ 2 ≤ quad (gramMat t q n p) x)
    (hr : z * ρ / 8 < Real.pi) (hrest : rest t q n k z ρ ≤ 1) :
    ‖(∫ x in cube (Blocks t n), (if large (z * ρ / 8) x = ∅ then
        moved (normalMap t q n k p z ρ) χ z (integrand t q n p) x else 0)) -
        Complex.exp (logConst t q n k p z) * mass t q n p‖ ≤
      Real.exp (logConst t q n k p z).re * mass t q n p *
        (2 * rest t q n k z ρ + n.choose t * Real.exp (1 / 2 - ρ ^ 2 / (256 * K))) := by
  classical
  have hg := S.g_pos
  have hz := S.z_pos
  have hρ := S.ρ_pos
  have hK0 : 0 < K := by linarith
  set g := p * (1 - p) * topIndex t q n with hgdef
  set κ := g / K with hκdef
  have hκ : 0 < κ := div_pos hg hK0
  set M := gramMat t q n p with hM
  have hP : M.PosDef := gram_posDef hκ hgap
  set r := z * ρ / 8 with hrdef
  have hr0 : 0 < r := by positivity
  set R := rest t q n k z ρ with hR
  have hR0 : 0 ≤ R := by
    have h₁ := S.rate_nonneg
    have h₂ := S.sizeR_nonneg
    rw [hR]; unfold rest; positivity
  set C := logConst t q n k p z with hC
  set f := moved (normalMap t q n k p z ρ) χ z (integrand t q n p) with hf
  let gs : (Blocks t n → ℝ) → ℝ := fun x => Real.exp (-(quad M x) / 2)
  have hgs : Integrable gs := gauss_integrable hP
  let δ : Blocks t n → Blocks t n → ℝ := fun a b => if b = a then κ / 2 else 0
  let ta : Blocks t n → (Blocks t n → ℝ) → ℝ := fun a x =>
    Real.exp (-(quad (reduced M ∅ (δ a) 1) x) / 2)
  have hδ₁ : ∀ a b, b ∉ (∅ : Finset (Blocks t n)) → δ a b ≤ κ / 2 := fun a b _ => by
    simp only [δ]; split_ifs <;> linarith
  have hδ₀ : ∀ a b, b ∉ (∅ : Finset (Blocks t n)) → 0 ≤ δ a b := fun a b _ => by
    simp only [δ]; split_ifs <;> linarith
  have hκg : κ ≤ g := div_le_self hg.le hK
  have hta := fun a => gauss_compare (S := ∅) (e := δ a) gram_symm hgap hκ (hδ₁ a) (hδ₀ a) hκg
    (fun a => (gram_diag S.htq.le a).le)
  have hta' : ∀ a, ∫ x, ta a x ≤ Real.exp (1 / 2) * mass t q n p := by
    intro a
    refine (hta a).2.trans (le_of_eq ?_)
    have : 1 / κ * ∑ b ∈ (∅ : Finset (Blocks t n))ᶜ, δ a b = 1 / 2 := by
      rw [Finset.compl_empty]
      simp only [δ, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp
    rw [this, Finset.card_empty, pow_zero, one_mul, mass]
  have htae : ∀ a x, ta a x = gs x * Real.exp (κ / 4 * x a ^ 2) := by
    intro a x
    have h₁ : off (∅ : Finset (Blocks t n)) x = x := by funext b; simp [off]
    have h₂ : ∑ b ∈ (∅ : Finset (Blocks t n))ᶜ, δ a b * x b ^ 2 = κ / 2 * x a ^ 2 := by
      rw [Finset.compl_empty]
      simp only [δ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [ta, gs]
    rw [quad_reduced, h₁, h₂, Finset.sum_empty, mul_zero, add_zero, ← Real.exp_add]
    congr 1; ring
  let f₁ : (Blocks t n → ℝ) → ℂ := fun x => if large r x = ∅ then f x else 0
  let bound : (Blocks t n → ℝ) → ℝ := fun x => Real.exp C.re * (2 * R * gs x +
    ∑ a, Real.exp (-(κ / 4 * r ^ 2)) * ta a x)
  have hbi : Integrable bound := ((hgs.const_mul _).add
    (integrable_finsetSum _ fun a _ => (hta a).1.const_mul _)).const_mul _
  have hpt : ∀ x, ‖(cube (Blocks t n)).indicator f₁ x - Complex.exp C * (gs x : ℂ)‖ ≤ bound x := by
    intro x
    have hgs0 : 0 < gs x := Real.exp_pos _
    have htail0 : 0 ≤ ∑ a, Real.exp (-(κ / 4 * r ^ 2)) * ta a x :=
      Finset.sum_nonneg fun a _ => by positivity
    have hbig : ∀ a, r < |x a| → ‖(0 : ℂ) - Complex.exp C * (gs x : ℂ)‖ ≤ bound x := by
      intro a ha
      have h₁ : gs x ≤ Real.exp (-(κ / 4 * r ^ 2)) * ta a x := by
        rw [htae, mul_left_comm, ← Real.exp_add]
        refine le_mul_of_one_le_right hgs0.le (Real.one_le_exp ?_)
        have : r ^ 2 ≤ x a ^ 2 := by rw [← sq_abs (x a)]; exact pow_le_pow_left₀ hr0.le ha.le 2
        nlinarith
      have h₂ := Finset.single_le_sum (f := fun a => Real.exp (-(κ / 4 * r ^ 2)) * ta a x)
        (fun a _ => by positivity) (Finset.mem_univ a)
      rw [zero_sub, norm_neg, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg hgs0.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have : 0 ≤ 2 * R * gs x := by positivity
      linarith
    by_cases hx : x ∈ cube (Blocks t n)
    · rw [indicator_of_mem hx]
      have hxπ : ∀ a, |x a| ≤ Real.pi := fun a => by
        have := hx a (mem_univ a)
        exact abs_le.mpr ⟨this.1, this.2.le⟩
      by_cases hl : large r x = ∅
      · have hxr : ∀ a, |x a| ≤ r := fun a => by
          by_contra hlt
          have : a ∈ large r x := mem_large.mpr (by rw [turn_eq_abs (hxπ a)]; exact not_le.mp hlt)
          rw [hl] at this; simp at this
        obtain ⟨E, hE, hval⟩ := moved_center S hχ hxr
        have e : f₁ x - Complex.exp C * (gs x : ℂ) =
            Complex.exp C * (gs x : ℂ) * (Complex.exp E - 1) := by
          have : f₁ x = f x := if_pos hl
          rw [this, hf, hval, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
          ring
        rw [e, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg hgs0.le]
        have h₁ := Complex.norm_exp_sub_one_le (hE.trans hrest)
        have h₂ : ‖Complex.exp E - 1‖ ≤ 2 * R := h₁.trans (by linarith)
        calc Real.exp C.re * gs x * ‖Complex.exp E - 1‖ ≤ Real.exp C.re * gs x * (2 * R) := by
              gcongr
          _ = Real.exp C.re * (2 * R * gs x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail0) (Real.exp_pos _).le
      · have h₁ : f₁ x = 0 := if_neg hl
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hl
        rw [mem_large, turn_eq_abs (hxπ a)] at ha
        rw [h₁]
        exact hbig a ha
    · rw [indicator_of_notMem hx]
      obtain ⟨a, ha⟩ : ∃ a, x a ∉ Ico (-Real.pi) Real.pi := by
        by_contra hall
        push Not at hall
        exact hx fun a _ => hall a
      refine hbig a (hr.trans_le ?_)
      by_contra hlt
      have := abs_lt.mp (not_le.mp hlt)
      exact ha ⟨this.1.le, this.2⟩
  have i₁ : IntegrableOn f₁ (cube (Blocks t n)) := by
    have hm : AEStronglyMeasurable ((cube (Blocks t n)).indicator f₁) := by
      have hfc : Continuous f := moved_continuous (integrand_differentiable t q n p) hz
        (show 0 ≤ 2 * r by positivity) hχ.smooth hχ.small (by
          have : z⁻¹ * (2 * r) = ρ / 4 := by rw [hrdef]; field_simp; norm_num
          rw [this]; linarith : z⁻¹ * (2 * r) < ρ / 2) S.normal.diff
      have hset : MeasurableSet {x : Blocks t n → ℝ | large r x = ∅} := by
        have : {x : Blocks t n → ℝ | large r x = ∅} = ⋂ a, {x | turn (x a) ≤ r} := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_iInter, large, Finset.filter_eq_empty_iff,
            Finset.mem_univ, true_implies, not_lt]
        rw [this]
        exact MeasurableSet.iInter fun a => (isClosed_le
          (turn_continuous.comp (continuous_apply a)) continuous_const).measurableSet
      exact ((Measurable.ite hset hfc.measurable measurable_const).indicator
        measurable_cube).aestronglyMeasurable
    have h₁ : Integrable fun x => (cube (Blocks t n)).indicator f₁ x - Complex.exp C * (gs x : ℂ) :=
      hbi.mono' (hm.sub ((hgs.ofReal.const_mul _).aestronglyMeasurable)) (Eventually.of_forall hpt)
    have h₂ := h₁.add (hgs.ofReal.const_mul (Complex.exp C))
    rw [← integrable_indicator_iff measurable_cube]
    refine h₂.congr (Eventually.of_forall fun x => ?_)
    simp
  have e₁ : (∫ x in cube (Blocks t n), f₁ x) - Complex.exp C * mass t q n p =
      ∫ x, ((cube (Blocks t n)).indicator f₁ x - Complex.exp C * (gs x : ℂ)) := by
    rw [integral_sub (f := fun x => (cube (Blocks t n)).indicator f₁ x)
      (g := fun x => Complex.exp C * (gs x : ℂ)) ((integrable_indicator_iff measurable_cube).mpr i₁)
      (hgs.ofReal.const_mul _), integral_indicator measurable_cube, integral_const_mul,
      integral_complex_ofReal]
    rfl
  rw [e₁]
  refine (norm_integral_le_of_norm_le hbi (Eventually.of_forall hpt)).trans ?_
  have hZ : 0 < mass t q n p := gauss_pos hP
  have hcard : Fintype.card (Blocks t n) = n.choose t := card_blocks t n
  calc ∫ x, bound x = Real.exp C.re * (2 * R * mass t q n p +
        ∑ a, Real.exp (-(κ / 4 * r ^ 2)) * ∫ x, ta a x) := by
        simp only [bound]
        rw [integral_const_mul, integral_add (hgs.const_mul _)
          (integrable_finsetSum _ fun a _ => (hta a).1.const_mul _), integral_const_mul,
          integral_finsetSum _ fun a _ => (hta a).1.const_mul _]
        simp only [integral_const_mul]
        rfl
    _ ≤ Real.exp C.re * (2 * R * mass t q n p +
        ∑ _a : Blocks t n, Real.exp (-(κ / 4 * r ^ 2)) * (Real.exp (1 / 2) * mass t q n p)) := by
        gcongr with a _
        exact hta' a
    _ = _ := by
        have e₂ : κ / 4 * r ^ 2 = ρ ^ 2 / (256 * K) := by
          have hs := S.scale
          have : κ / 4 * r ^ 2 = (z ^ 2 * g) * (ρ ^ 2 / (256 * K)) := by
            rw [hκdef, hrdef]; field_simp; norm_num
          rw [this, hs, one_mul]
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, e₂,
          show (1 : ℝ) / 2 - ρ ^ 2 / (256 * K) = -(ρ ^ 2 / (256 * K)) + 1 / 2 by ring,
          Real.exp_add]
        ring

end Gaps

end

end DesignCount
