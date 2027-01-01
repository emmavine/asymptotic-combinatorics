module

public import DesignCount.Remainder
public import DesignCount.Peak
public import DesignCount.Enlarge
public import DesignCount.Field

@[expose] public section

/-!
# The pointwise bound

All sizes are collected in the structure `Scheme`. The deformed integrand is compared with its
value at the retracted point, where it is known exactly. Both points are displaced by the same
vector, so that the blocks without a large coordinate give equal factors (`moved_bound`).
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

/-- The bound of the partial derivatives of the first remainder. -/
def sizeR (t q : ℕ) (z ρ : ℝ) : ℝ := 2 * (q.choose t : ℝ) ^ 2 * z * ρ ^ 2

/-- The displacement of the change of variables. -/
def drift (t q k : ℕ) (z ρ : ℝ) : ℝ := k * (inverseConst t q t * sizeR t q z ρ)

/-- The factor gained in one step. -/
def rate (t q k : ℕ) (z ρ : ℝ) : ℝ :=
  gain (inverseConst t q t) (q.choose t) (spreadBound t q) (sizeR t q z ρ) (ρ / (4 * k))

/-- The size of the columns of the Jacobian. -/
def tilt (t q k : ℕ) (z ρ : ℝ) : ℝ :=
  (1 + inverseConst t q t * (2 * sizeR t q z ρ / (ρ / (4 * k)))) ^ k - 1

/-- The conditions on the sizes. The scale is `z = (v d)^(-1/2)`. -/
structure Scheme (t q n k : ℕ) (p z ρ C₀ : ℝ) : Prop where
  htq : t < q
  hn : 4 * q ≤ n
  p_pos : 0 < p
  p_lt : p < 1
  z_pos : 0 < z
  scale : z ^ 2 * (p * (1 - p) * topIndex t q n) = 1
  ρ_pos : 0 < ρ
  hk : 1 ≤ k
  C_nonneg : 0 ≤ C₀
  region : z * (q.choose t * ρ) ≤ 1
  step : 4 * (inverseConst t q t * sizeR t q z ρ) ≤ ρ / (4 * k)
  rate_le : rate t q k z ρ ≤ 1
  tilt_le : 2 * (1 + C₀) * tilt t q k z ρ ≤ 1
  drift_le : q.choose t * (z * (ρ / 4 + drift t q k z ρ)) < 1

/-- The map of the normal form. -/
def normalMap (t q n k : ℕ) (p z ρ : ℝ) : (Blocks t n → ℂ) → Blocks t n → ℂ :=
  warp (signWeight t n) (vector t q n) (form t q n) (remainder t q n p z) k

/-- The constant of the normal form. -/
def logConst (t q n k : ℕ) (p : ℝ) (z : ℂ) : ℂ :=
  constant (signWeight t n) (vector t q n) (form t q n) (remainder t q n p z) (k + 1)

/-- The final error. -/
def rest (t q n k : ℕ) (z ρ : ℝ) : ℝ :=
  rate t q k z ρ ^ k * sizeR t q z ρ * (n.choose t * (ρ / 2))

namespace Scheme

variable {t q n k : ℕ} {p z ρ C₀ : ℝ}

theorem b_pos (S : Scheme t q n k p z ρ C₀) : (0 : ℝ) < q.choose t := by
  exact_mod_cast Nat.choose_pos S.htq.le

theorem d_pos (S : Scheme t q n k p z ρ C₀) : 0 < topIndex t q n :=
  topIndex_pos S.htq (by have := S.hn; omega)

theorem v_pos (S : Scheme t q n k p z ρ C₀) : 0 < p * (1 - p) :=
  mul_pos S.p_pos (sub_pos.mpr S.p_lt)

theorem g_pos (S : Scheme t q n k p z ρ C₀) : 0 < p * (1 - p) * topIndex t q n :=
  mul_pos S.v_pos (by exact_mod_cast S.d_pos)

theorem sizeR_nonneg (S : Scheme t q n k p z ρ C₀) : 0 ≤ sizeR t q z ρ := by
  have := S.z_pos; unfold sizeR; positivity

theorem drift_nonneg (S : Scheme t q n k p z ρ C₀) : 0 ≤ drift t q k z ρ := by
  have := S.sizeR_nonneg
  have := inverseConst_nonneg t q t
  unfold drift; positivity

theorem rate_nonneg (S : Scheme t q n k p z ρ C₀) : 0 ≤ rate t q k z ρ := by
  have := S.sizeR_nonneg
  have := inverseConst_nonneg t q t
  have := spreadBound_nonneg t q
  have := S.ρ_pos
  unfold rate gain; positivity

/-- **The normal form of a design.** -/
theorem normal (S : Scheme t q n k p z ρ C₀) :
    Normal (form t q n) (remainder t q n p z) ρ (ρ / 2)
      (rate t q k z ρ ^ k * sizeR t q z ρ) (drift t q k z ρ) (tilt t q k z ρ)
      (normalMap t q n k p z ρ)
      (constant (signWeight t n) (vector t q n) (form t q n) (remainder t q n p z) k)
      (iterate (signWeight t n) (vector t q n) (form t q n) (remainder t q n p z) k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast S.hk
  have hz : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg S.z_pos.le]
  have hR := remainder_small S.p_pos S.p_lt S.htq.le S.d_pos (z := z) (ρ := ρ)
    (by rw [hz]; exact S.region)
  rw [hz] at hR
  have h := normal_iterate (frame_designs S.htq S.hn) hR S.sizeR_nonneg
    (show 0 < ρ / (4 * k) by have := S.ρ_pos; positivity) S.step (spreadBound_nonneg t q)
    S.rate_le k
  have e : ρ - 2 * k * (ρ / (4 * k)) = ρ / 2 := by field_simp; ring
  rw [e] at h
  exact h

/-- The exact value near the origin. -/
theorem value (S : Scheme t q n k p z ρ C₀) {w : Blocks t n → ℂ}
    (hw : w ∈ ball (0 : Blocks t n → ℂ) (ρ / 2)) :
    ∃ E : ℂ, ‖E‖ ≤ rest t q n k z ρ ∧
      integrand t q n p ((z : ℂ) • normalMap t q n k p z ρ w) *
        (fderiv ℂ (normalMap t q n k p z ρ) w).det =
      Complex.exp (-(1 / 2) * form t q n w w + logConst t q n k p z + E) := by
  have hz : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg S.z_pos.le]
  have N := S.normal
  have h₀ : (0 : Blocks t n → ℂ) ∈ ball (0 : Blocks t n → ℂ) (ρ / 2) :=
    mem_ball_self (by have := S.ρ_pos; positivity)
  set R := iterate (signWeight t n) (vector t q n) (form t q n) (remainder t q n p z) k with hR
  refine ⟨R w - R 0, ?_, ?_⟩
  · have hnn : 0 ≤ rate t q k z ρ ^ k * sizeR t q z ρ :=
      mul_nonneg (pow_nonneg S.rate_nonneg k) S.sizeR_nonneg
    have hb : ∀ y ∈ ball (0 : Blocks t n → ℂ) (ρ / 2), ‖fderiv ℂ R y‖ ≤
        rate t q k z ρ ^ k * sizeR t q z ρ * n.choose t := by
      intro y hy
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine (apply_le_sum _ (N.small.partials y hy) u).trans ?_
      rw [mul_assoc _ (n.choose t : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      calc ∑ a, ‖u a‖ ≤ ∑ _a : Blocks t n, ‖u‖ := sum_le_sum fun a _ => norm_le_pi_norm u a
        _ = _ := by rw [sum_const, card_univ, card_blocks, nsmul_eq_mul]
    have h := (convex_ball (0 : Blocks t n → ℂ) (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (fun y hy => N.small.diff.differentiableAt (isOpen_ball.mem_nhds hy)) hb h₀ hw
    rw [sub_zero] at h
    refine h.trans ?_
    have h₁ := (mem_ball_zero_iff.mp hw).le
    unfold rest
    calc _ ≤ rate t q k z ρ ^ k * sizeR t q z ρ * n.choose t * (ρ / 2) := by gcongr
      _ = _ := by ring
  · have hT := N.maps w hw
    have hg : ((z : ℂ)) ^ 2 * ((p * (1 - p) * topIndex t q n : ℝ) : ℂ) = 1 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) S.scale
      push_cast at this ⊢
      exact this
    rw [← exp_remainder S.p_pos S.p_lt S.htq.le S.d_pos (by rw [hz]; exact S.region) hg hT,
      N.identity w hw]
    congr 1
    have : logConst t q n k p z = constant (signWeight t n) (vector t q n) (form t q n)
        (remainder t q n p z) k + R 0 := rfl
    rw [this]; ring

end Scheme

/-! ## Comparison of two products -/

variable {t q n : ℕ} {p : ℝ}

/-- The form at a real point. -/
theorem form_real (x : Blocks t n → ℝ) (c : ℝ) :
    form t q n (fun a => ((c * x a : ℝ) : ℂ)) (fun a => ((c * x a : ℝ) : ℂ)) =
      ((c ^ 2 * (topIndex t q n : ℝ)⁻¹ * ∑ B : Blocks q n, realSum x B ^ 2 : ℝ) : ℂ) := by
  have h : ∀ B : Blocks q n, lineSum (fun a => ((c * x a : ℝ) : ℂ)) B = ((c * realSum x B : ℝ) : ℂ) := by
    intro B
    rw [realSum_coe]
    congr 1
    rw [realSum, realSum, mul_sum]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [form_apply]
  simp only [h]
  push_cast
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun B _ => by ring

/-- One factor where the two points differ. -/
theorem factor_bound (h₀ : 0 < p) (h₁ : p < 1) {x w m τ : ℝ} {δ : ℂ} (hw : |w| ≤ m)
    (hδ : ‖δ‖ ≤ τ) (hm : m + τ < 1) :
    ‖phi p (x + δ)‖ ≤ ‖phi p (w + δ)‖ * Real.exp (p * (1 - p) * (w ^ 2 / 2 - turn x ^ 2 / 60 +
      (3 / 2 * τ ^ 2 + m * τ + 2 * (m + τ) ^ 3))) := by
  have hv : 0 < p * (1 - p) := mul_pos h₀ (sub_pos.mpr h₁)
  have hm0 : 0 ≤ m := (abs_nonneg w).trans hw
  have hτ0 : 0 ≤ τ := (norm_nonneg δ).trans hδ
  have hu : ‖(w : ℂ) + δ‖ ≤ m + τ := (norm_add_le _ _).trans
    (add_le_add (by rwa [Complex.norm_real, Real.norm_eq_abs]) hδ)
  have hlow := phase_lower h₀.le h₁.le (u := (w : ℂ) + δ)
    (mem_ball_zero_iff.mpr (hu.trans_lt hm))
  have hup := phase_upper h₀.le h₁.le x (δ := δ) (by linarith)
  have hre : (((w : ℂ) + δ) ^ 2).re ≤ w ^ 2 + 2 * (m * τ) + τ ^ 2 := by
    have e : (((w : ℂ) + δ) ^ 2).re = w ^ 2 + 2 * (w * δ.re) + (δ ^ 2).re := by
      have : ((w : ℂ) + δ) ^ 2 = ((w ^ 2 : ℝ) : ℂ) + ((2 * w : ℝ) : ℂ) * δ + δ ^ 2 := by
        push_cast; ring
      rw [this, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
    have e₁ : w * δ.re ≤ m * τ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hw ((Complex.abs_re_le_norm δ).trans hδ) (abs_nonneg _) hm0
    have e₂ : (δ ^ 2).re ≤ τ ^ 2 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hδ 2
    rw [e]; linarith
  have h₃ : ‖(w : ℂ) + δ‖ ^ 3 ≤ (m + τ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hu 3
  have h₄ : ‖δ‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  refine hup.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have : ‖δ‖ ^ 2 - turn x ^ 2 / 60 ≤ -((((w : ℂ) + δ) ^ 2).re / 2 + 2 * ‖(w : ℂ) + δ‖ ^ 3) +
      (w ^ 2 / 2 - turn x ^ 2 / 60 + (3 / 2 * τ ^ 2 + m * τ + 2 * (m + τ) ^ 3)) := by linarith
  have := mul_le_mul_of_nonneg_left this hv.le
  linarith

/-- The products at two points which agree outside `F`. -/
theorem product_bound (h₀ : 0 < p) (h₁ : p < 1) (htq : t ≤ q) (F : Finset (Blocks t n))
    {x w : Blocks t n → ℝ} {f : Blocks t n → ℂ} (hxw : ∀ a ∉ F, x a = w a) {m τ : ℝ}
    (hw : ∀ a, |w a| ≤ m) (hf : ‖f‖ ≤ τ) (hm : q.choose t * (m + τ) < 1) :
    ‖integrand t q n p fun a => x a + f a‖ ≤ ‖integrand t q n p fun a => w a + f a‖ *
      Real.exp (p * (1 - p) * (∑ B ∈ univ.filter (Touched (q := q) F),
        (realSum w B ^ 2 / 2 - turn (realSum x B) ^ 2 / 60)) +
        p * (1 - p) * topIndex t q n * F.card * (3 / 2 * (q.choose t * τ) ^ 2 +
          q.choose t * m * (q.choose t * τ) + 2 * (q.choose t * m + q.choose t * τ) ^ 3)) := by
  classical
  have hv : 0 < p * (1 - p) := mul_pos h₀ (sub_pos.mpr h₁)
  set b : ℝ := (q.choose t : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hτ0 : 0 ≤ τ := (norm_nonneg f).trans hf
  set E := 3 / 2 * (b * τ) ^ 2 + b * m * (b * τ) + 2 * (b * m + b * τ) ^ 3 with hE
  have hadd : ∀ (y : Blocks t n → ℝ) (B : Blocks q n),
      lineSum (fun a => (y a : ℂ) + f a) B = (realSum y B : ℂ) + lineSum f B := by
    intro y B
    rw [← realSum_coe]
    simp only [lineSum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  have hsum : ∀ B : Blocks q n, |realSum w B| ≤ b * m := by
    intro B
    rw [realSum, ← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hw a).trans ?_)
    rw [sum_const, card_inside, nsmul_eq_mul]
  have hfB : ∀ B : Blocks q n, ‖lineSum f B‖ ≤ b * τ := fun B =>
    (lineSum_norm f B).trans (by gcongr)
  have hm0 : 0 ≤ b * m ∨ IsEmpty (Blocks q n) := by
    rcases isEmpty_or_nonempty (Blocks q n) with h | ⟨⟨B⟩⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hsum B))
  have factor : ∀ B : Blocks q n, ‖phi p (lineSum (fun a => (x a : ℂ) + f a) B)‖ ≤
      ‖phi p (lineSum (fun a => (w a : ℂ) + f a) B)‖ *
        (if Touched F B then Real.exp (p * (1 - p) * (realSum w B ^ 2 / 2 -
          turn (realSum x B) ^ 2 / 60 + E)) else 1) := by
    intro B
    rw [hadd, hadd]
    split_ifs with hB
    · exact factor_bound h₀ h₁ (hsum B) (hfB B) (by linarith)
    · have : realSum x B = realSum w B := by
        rw [realSum, realSum]
        refine sum_congr rfl fun a _ => ?_
        split_ifs with haB
        · exact hxw a fun haF => hB ⟨a, haF, haB⟩
        · rfl
      rw [this, mul_one]
  rw [integrand, integrand, norm_prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun B _ => factor B).trans ?_
  rw [prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => norm_nonneg _)
  rw [← prod_filter, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add]
  refine add_le_add_right ?_ _
  have hc : (((univ : Finset (Blocks q n)).filter (Touched F)).card : ℝ) ≤
      F.card * topIndex t q n := by exact_mod_cast card_touched htq F
  rcases hm0 with hm0 | hemp
  · have hE0 : 0 ≤ E := by positivity
    calc p * (1 - p) * (_ * E) ≤ p * (1 - p) * (F.card * topIndex t q n * E) := by gcongr
      _ = _ := by ring
  · have : topIndex t q n = 0 ∨ F = ∅ := by
      by_cases hF : F = ∅
      · exact Or.inr hF
      · obtain ⟨a, -⟩ := Finset.nonempty_iff_ne_empty.mpr hF
        refine Or.inl ?_
        rw [← card_star htq a]
        simp
    have hz : p * (1 - p) * topIndex t q n * F.card * E = 0 := by
      rcases this with h | h <;> simp [h]
    rw [hz, Finset.univ_eq_empty]
    simp

end

end DesignCount
