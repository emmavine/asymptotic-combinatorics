module

public import BoundedDegree.Local.Core.Price.Shift.Xi

@[expose] public section

/-!
# The two bounds on `Ξ`
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open Finset Complex MeasureTheory Filter
open scoped Real Topology Classical

noncomputable section

variable {N : ℕ}

def Xi1 (F : Fam2 N) (Q : Fin N → Fin N → ℂ) (w : Fin N) (g : Fin N → ℂ) : ℂ :=
  Xi0 F Q (fun s => F.ζ w (s w)) g

def Xi2 (F : Fam2 N) (Q : Fin N → Fin N → ℂ) (w x : Fin N) (g : Fin N → ℂ) : ℂ :=
  Xi0 F Q (fun s => F.ζ w (s w) * F.ζ x (s x)) g

def Dg (F : Fam2 N) (Q : Fin N → Fin N → ℂ) (w : Fin N) : ℂ := Xi1 F Q w 0 / XiF F Q 0

section
variable {F : Fam2 N} {Q : Fin N → Fin N → ℂ} {κ M u α δ q : ℝ} {j : ℕ} (c : Ctx F Q κ M u α δ q j)
  (hR : ∀ e, Continuous (F.R e))
include c hR

omit hR in
lemma zeta_le (s : Fin N → ℝ × ℝ) (v : Fin N) : ‖F.ζ v (s v)‖ ≤ ∏ w, (1 + ‖F.ζ w (s w)‖) := by
  refine (le_add_of_nonneg_left zero_le_one).trans ?_
  rw [← mul_prod_erase univ (fun w => 1 + ‖F.ζ w (s w)‖) (mem_univ v)]
  refine le_mul_of_one_le_right (by positivity) ?_
  exact le_of_eq_of_le (prod_const_one (s := univ.erase v)).symm
    (prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => le_add_of_nonneg_right (norm_nonneg _))

omit c hR in
lemma one_le_P (s : Fin N → ℝ × ℝ) : 1 ≤ ∏ w, (1 + ‖F.ζ w (s w)‖) :=
  le_of_eq_of_le (prod_const_one (s := univ)).symm
    (prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => le_add_of_nonneg_right (norm_nonneg _))

lemma linear (φ : Fin N → (Fin N → ℝ × ℝ) → ℂ) (cφ : ∀ v, Continuous (φ v)) (e g : Fin N → ℂ)
    (hφ : ∀ v s, ‖φ v s‖ ≤ 1 * ∏ w, (1 + ‖F.ζ w (s w)‖) ^ 3) :
    Xi0 F Q (fun s => ∑ v, e v * φ v s) g = ∑ v, e v * Xi0 F Q (φ v) g := by
  have i := fun v => Xi0_int c hR (φ v) (cφ v) g zero_le_one (hφ v)
  unfold Xi0
  rw [show ∑ v, e v * ∫ s, φ v s * cexp (∑ w, g w * F.ζ w (s w)) * fT F univ 0 Q 1 ∅ s
        ∂(Measure.pi fun _ => mu)
      = ∫ s, ∑ v, e v * (φ v s * cexp (∑ w, g w * F.ζ w (s w)) * fT F univ 0 Q 1 ∅ s)
        ∂(Measure.pi fun _ => mu) by
    rw [integral_finsetSum _ fun v _ => (i v).const_mul (e v)]
    exact sum_congr rfl fun v _ => (integral_const_mul _ _).symm]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [sum_mul]
  exact sum_congr rfl fun v _ => by ring

omit hR in
lemma b1 (w : Fin N) (s : Fin N → ℝ × ℝ) (n : ℕ) (n1 : n ≠ 0) :
    ‖F.ζ w (s w)‖ ≤ 1 * ∏ v, (1 + ‖F.ζ v (s v)‖) ^ n := by
  rw [one_mul, prod_pow]
  exact (zeta_le c s w).trans (le_self_pow₀ (one_le_P (F := F) s) n1)

omit hR in
lemma b2 (w x : Fin N) (s : Fin N → ℝ × ℝ) (n : ℕ) (n2 : 2 ≤ n) :
    ‖F.ζ w (s w) * F.ζ x (s x)‖ ≤ 1 * ∏ v, (1 + ‖F.ζ v (s v)‖) ^ n := by
  rw [one_mul, prod_pow, norm_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_P (F := F) s) n2)
  rw [sq]
  exact mul_le_mul (zeta_le c s w) (zeta_le c s x) (norm_nonneg _)
    (zero_le_one.trans (one_le_P (F := F) s))

lemma cz (v : Fin N) : Continuous fun s : Fin N → ℝ × ℝ => F.ζ v (s v) :=
  (c.base v).cζ.comp (continuous_apply v)

lemma XiF_deriv (g0 e : Fin N → ℂ) (τ : ℂ) :
    HasDerivAt (fun z => XiF F Q (g0 + z • e)) (∑ v, e v * Xi1 F Q v (g0 + τ • e)) τ := by
  have d := Xi0_deriv c hR (fun _ => 1) continuous_const zero_le_one
    (fun s => by
      rw [norm_one, one_mul, prod_pow]
      exact one_le_pow₀ (one_le_P (F := F) s)) g0 e τ
  refine d.congr_deriv ?_
  simp only [one_mul]
  exact linear c hR (fun v s => F.ζ v (s v)) (cz c hR) e _ fun v s => b1 c v s 3 (by norm_num)

lemma Xi1_deriv (w : Fin N) (g0 e : Fin N → ℂ) (τ : ℂ) :
    HasDerivAt (fun z => Xi1 F Q w (g0 + z • e)) (∑ x, e x * Xi2 F Q w x (g0 + τ • e)) τ := by
  have d := Xi0_deriv c hR (fun s => F.ζ w (s w)) (cz c hR w) zero_le_one
    (fun s => b1 c w s 2 two_ne_zero) g0 e τ
  refine d.congr_deriv ?_
  have e1 : (fun s : Fin N → ℝ × ℝ => F.ζ w (s w) * ∑ v, e v * F.ζ v (s v))
      = fun s => ∑ x, e x * (F.ζ w (s w) * F.ζ x (s x)) := by
    funext s
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e1]
  exact linear c hR (fun x s => F.ζ w (s w) * F.ζ x (s x)) (fun x => (cz c hR w).mul (cz c hR x))
    e _ fun x s => b2 c w x s 3 (by norm_num)

/-- A bound on the first derivative. -/
lemma Xi1_le (g : Fin N → ℂ) (hg : ∀ v, ‖g v‖ ≤ u / 2) (w : Fin N) :
    ‖Xi1 F Q w g‖ ≤ 32 / u * ‖XiF F Q g‖ := by
  have u0 := c.su.u0
  set e : Fin N → ℂ := Pi.single w 1 with he
  have d := fun τ => XiF_deriv c hR g e τ
  have diff : Differentiable ℂ fun z => XiF F Q (g + z • e) := fun z => (d z).differentiableAt
  have le : ∀ z ∈ Metric.sphere (0:ℂ) (u / 2), ‖XiF F Q (g + z • e)‖ ≤ 16 * ‖XiF F Q g‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have gz : ∀ v, ‖(g + z • e) v‖ ≤ u := by
      intro v
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      have : ‖z * e v‖ ≤ u / 2 := by
        rw [norm_mul, he, Pi.single_apply]
        split_ifs
        · rw [norm_one, mul_one, hz]
        · rw [norm_zero, mul_zero]; linarith
      linarith [hg v]
    have := XiF_change c hR (g + z • e) g gz (fun v => (hg v).trans (by linarith)) {w}
      (fun v hv => by
        rw [mem_singleton] at hv
        simp [he, hv]) w
    rwa [card_singleton, pow_one] at this
  have b := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos u0) diff.diffContOnCl le
  rw [(d 0).deriv] at b
  have s : ∑ v, e v * Xi1 F Q v (g + (0:ℂ) • e) = Xi1 F Q w g := by
    simp [he, Pi.single_apply]
  rw [s] at b
  refine b.trans (le_of_eq ?_)
  field_simp
  ring

lemma Dg_le (w : Fin N) : ‖Dg F Q w‖ ≤ 32 / u := by
  have u0 := c.su.u0
  have z : ∀ v : Fin N, ‖(0 : Fin N → ℂ) v‖ ≤ u := fun v => by simp [u0.le]
  have n := norm_pos_iff.2 (XiF_ne c hR 0 z w)
  unfold Dg
  rw [norm_div, div_le_iff₀ n]
  exact Xi1_le c hR 0 (fun v => by rw [Pi.zero_apply, norm_zero]; positivity) w

/-- The Hessian of `log Ξ` has bounded rows. -/
lemma hess_row (g : Fin N → ℂ) (hg : ∀ v, ‖g v‖ ≤ u / 4) (w : Fin N) :
    ∑ x, ‖Xi2 F Q w x g / XiF F Q g - Xi1 F Q w g * Xi1 F Q x g / XiF F Q g ^ 2‖ ≤ 128 / u ^ 2 := by
  have u0 := c.su.u0
  set H : Fin N → ℂ := fun x =>
    Xi2 F Q w x g / XiF F Q g - Xi1 F Q w g * Xi1 F Q x g / XiF F Q g ^ 2 with hH
  set e : Fin N → ℂ := fun x => if H x = 0 then 0 else (‖H x‖ : ℂ) / H x with he
  have e1 : ∀ x, ‖e x‖ ≤ 1 := by
    intro x
    simp only [he]
    split_ifs with z
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 z)]
  have eH : ∑ x, e x * H x = ((∑ x, ‖H x‖ : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun x _ => ?_
    simp only [he]
    split_ifs with z
    · simp [z]
    · field_simp
  have gz : ∀ z : ℂ, ‖z‖ ≤ u / 4 → ∀ v, ‖(g + z • e) v‖ ≤ u / 2 := by
    intro z hz v
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    have : ‖z * e v‖ ≤ u / 4 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (e1 v)).trans hz
    linarith [hg v]
  have ne : ∀ z : ℂ, ‖z‖ ≤ u / 4 → XiF F Q (g + z • e) ≠ 0 := fun z hz =>
    XiF_ne c hR _ (fun v => (gz z hz v).trans (by linarith)) w
  set p : ℂ → ℂ := fun z => Xi1 F Q w (g + z • e) / XiF F Q (g + z • e) with hp
  have d1 := fun τ => Xi1_deriv c hR w g e τ
  have d0 := fun τ => XiF_deriv c hR g e τ
  have pd : DifferentiableOn ℂ p (Metric.closedBall 0 (u / 4)) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact ((d1 z).differentiableAt.div (d0 z).differentiableAt (ne z hz)).differentiableWithinAt
  have dcl : DiffContOnCl ℂ p (Metric.ball 0 (u / 4)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by positivity)]
    exact pd
  have le : ∀ z ∈ Metric.sphere (0:ℂ) (u / 4), ‖p z‖ ≤ 32 / u := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have n := norm_pos_iff.2 (ne z hz.le)
    simp only [hp]
    rw [norm_div, div_le_iff₀ n]
    exact Xi1_le c hR _ (gz z hz.le) w
  have b := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0 < u / 4 by positivity) dcl le
  have n0 : ‖(0:ℂ)‖ ≤ u / 4 := by rw [norm_zero]; positivity
  have dp : HasDerivAt p (∑ x, e x * H x) 0 := by
    have q := (d1 0).div (d0 0) (ne 0 n0)
    have z0 : g + (0:ℂ) • e = g := by rw [zero_smul, add_zero]
    rw [z0] at q
    refine q.congr_deriv ?_
    have X0 : XiF F Q g ≠ 0 := by
      have := ne 0 n0
      rwa [z0] at this
    have s : ∑ x, e x * H x = (∑ x, e x * Xi2 F Q w x g) / XiF F Q g
        - Xi1 F Q w g * (∑ x, e x * Xi1 F Q x g) / XiF F Q g ^ 2 := by
      rw [mul_sum, sum_div, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by simp only [hH]; ring
    rw [s]
    field_simp
  rw [dp.deriv, eH, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at b
  refine b.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Small shifts.** -/
lemma small_bound (g : Fin N → ℂ) (hg : ∀ v, ‖g v‖ ≤ u / 4) (i0 : Fin N) :
    |Real.log ‖XiF F Q g‖ - Real.log ‖XiF F Q 0‖ - (∑ w, g w * Dg F Q w).re|
      ≤ 128 / u ^ 2 * ∑ v, ‖g v‖ ^ 2 := by
  have u0 := c.su.u0
  set S := ∑ v, ‖g v‖ ^ 2 with hS
  set f : ℂ → ℂ := fun z => XiF F Q (0 + z • g) with hf
  set f1 : ℂ → ℂ := fun z => ∑ v, g v * Xi1 F Q v (0 + z • g) with hf1
  have df : ∀ z, HasDerivAt f (f1 z) z := fun z => XiF_deriv c hR 0 g z
  have gs : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ v, ‖(0 + (s:ℂ) • g) v‖ ≤ u / 4 := by
    intro s hs v
    rw [zero_add, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hg v)
  have ne : ∀ s ∈ Set.Icc (0:ℝ) 1, f s ≠ 0 := fun s hs =>
    XiF_ne c hR _ (fun v => (gs s hs v).trans (by linarith)) i0
  set Qd : ℝ → ℂ := fun s => f1 s / f s with hQd
  set Q2 : ℝ → ℂ := fun s => ∑ w, ∑ x, g w * g x *
    (Xi2 F Q w x (0 + (s:ℂ) • g) / f s - Xi1 F Q w (0 + (s:ℂ) • g) * Xi1 F Q x (0 + (s:ℂ) • g) / f s ^ 2)
    with hQ2
  have dQ : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt Qd (Q2 s) s := by
    intro s hs
    have d1 : HasDerivAt f1 (∑ w, g w * ∑ x, g x * Xi2 F Q w x (0 + (s:ℂ) • g)) (s:ℂ) := by
      refine HasDerivAt.fun_sum fun w _ => ?_
      exact (Xi1_deriv c hR w 0 g s).const_mul (g w)
    have q := ((d1.div (df s) (ne s hs))).comp_ofReal
    refine q.congr_deriv ?_
    have X0 : f s ≠ 0 := ne s hs
    have a : ∑ w, g w * ∑ x, g x * Xi2 F Q w x (0 + (s:ℂ) • g)
        = ∑ w, ∑ x, g w * g x * Xi2 F Q w x (0 + (s:ℂ) • g) :=
      sum_congr rfl fun w _ => by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    have b : f1 s * f1 s = ∑ w, ∑ x, g w * g x *
        (Xi1 F Q w (0 + (s:ℂ) • g) * Xi1 F Q x (0 + (s:ℂ) • g)) := by
      simp only [hf1]
      rw [sum_mul_sum]
      exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by ring
    have r : Q2 s = (∑ w, ∑ x, g w * g x * Xi2 F Q w x (0 + (s:ℂ) • g)) / f s
        - (f1 s * f1 s) / f s ^ 2 := by
      rw [b]
      simp only [hQ2]
      rw [sum_div, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_div, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [r, a]
    field_simp
  have Q2b : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Q2 s‖ ≤ 128 / u ^ 2 * S := by
    intro s hs
    set H : Fin N → Fin N → ℂ := fun w x =>
      Xi2 F Q w x (0 + (s:ℂ) • g) / f s
        - Xi1 F Q w (0 + (s:ℂ) • g) * Xi1 F Q x (0 + (s:ℂ) • g) / f s ^ 2 with hH
    have rows : ∀ w, ∑ x, ‖H w x‖ ≤ 128 / u ^ 2 := fun w => hess_row c hR _ (gs s hs) w
    have symm : ∀ w x, H w x = H x w := by
      intro w x
      have : Xi2 F Q w x (0 + (s:ℂ) • g) = Xi2 F Q x w (0 + (s:ℂ) • g) := by
        unfold Xi2
        refine congrArg (fun φ => Xi0 F Q φ _) ?_
        funext y
        ring
      simp only [hH, this]
      ring
    have b : ‖Q2 s‖ ≤ ∑ w, ∑ x, (‖g w‖ ^ 2 / 2 * ‖H w x‖ + ‖g x‖ ^ 2 / 2 * ‖H w x‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => (norm_sum_le _ _).trans
        (sum_le_sum fun x _ => ?_))
      change ‖g w * g x * H w x‖ ≤ _
      rw [norm_mul, norm_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith [sq_nonneg (‖g w‖ - ‖g x‖)]
    have one : ∑ w, ∑ x, ‖g w‖ ^ 2 / 2 * ‖H w x‖ ≤ 128 / u ^ 2 * S / 2 := by
      have : ∀ w, ∑ x, ‖g w‖ ^ 2 / 2 * ‖H w x‖ ≤ ‖g w‖ ^ 2 / 2 * (128 / u ^ 2) := fun w => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (rows w) (by positivity)
      refine (sum_le_sum fun w _ => this w).trans (le_of_eq ?_)
      rw [← sum_mul, ← sum_div, hS]
      ring
    have two : ∑ w, ∑ x, ‖g x‖ ^ 2 / 2 * ‖H w x‖ = ∑ w, ∑ x, ‖g w‖ ^ 2 / 2 * ‖H w x‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => by rw [symm]
    simp only [sum_add_distrib] at b
    rw [two] at b
    linarith
  set B := 128 / u ^ 2 * S with hB
  have B0 : 0 ≤ B := by
    have : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have Qlip : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Qd s - Qd 0‖ ≤ B := by
    intro s hs
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (dQ x hx).hasDerivWithinAt) Q2b (Set.left_mem_Icc.2 zero_le_one) hs
    rw [sub_zero, Real.norm_of_nonneg hs.1] at this
    exact this.trans (mul_le_of_le_one_right B0 hs.2)
  set L : ℝ → ℝ := fun s => Real.log (‖f s‖ ^ 2) / 2 - s * (Qd 0).re with hL
  have dL : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt L ((Qd s).re - (Qd 0).re) s := by
    intro s hs
    have d := ((df (s:ℂ)).comp_ofReal).norm_sq
    have n0 : ‖f s‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (ne s hs))
    have q := ((d.log n0).div_const 2).sub ((hasDerivAt_id s).mul_const (Qd 0).re)
    simp only [id, one_mul] at q
    refine q.congr_deriv ?_
    have e : inner ℝ (f s) (f1 s) / ‖f s‖ ^ 2 = (Qd s).re := by
      simp only [hQd]
      rw [Complex.inner, Complex.div_re, Complex.sq_norm]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [← e]
    ring
  have mvt := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := L) (f' := fun s => (Qd s).re - (Qd 0).re) (C := B)
    (fun x hx => (dL x hx).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (Qlip x hx))
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  rw [sub_zero, norm_one, mul_one, Real.norm_eq_abs] at mvt
  have ev : ∀ s : ℝ, Real.log (‖f s‖ ^ 2) / 2 = Real.log ‖f s‖ := fun s => by
    rw [Real.log_pow]; push_cast; ring
  have f1g : f 1 = XiF F Q g := by simp [hf]
  have f0g : f 0 = XiF F Q 0 := by simp [hf]
  have Q0 : Qd 0 = ∑ w, g w * Dg F Q w := by
    simp only [hQd, hf1, hf, Complex.ofReal_zero, zero_smul, add_zero]
    rw [sum_div]
    refine sum_congr rfl fun w _ => ?_
    unfold Dg
    rw [mul_div_assoc]
  have goal : L 1 - L 0 = Real.log ‖XiF F Q g‖ - Real.log ‖XiF F Q 0‖ - (∑ w, g w * Dg F Q w).re := by
    simp only [hL, ev, Complex.ofReal_one, Complex.ofReal_zero, f1g, f0g, ← Q0]
    ring
  rw [goal] at mvt
  exact mvt

/-! ## Large shifts -/

/-- The mixed expansion. -/
lemma large_step (g : Fin N → ℂ) (J : Finset (Fin N)) (small : ∀ v ∉ J, ‖g v‖ ≤ u / 4) (i0 : Fin N) :
    ‖XiF F Q g‖ ≤ (8 / u ^ 3) ^ J.card * Real.exp (∑ v ∈ J, ‖g v‖ ^ 2 / κ)
      * ‖XiF F Q (fun v => if v ∈ J then 0 else g v)‖ := by
  have u0 := c.su.u0
  have κ0 := c.κ0
  set g' : Fin N → ℂ := fun v => if v ∈ J then 0 else g v with hg'
  have g'u : ∀ v, ‖g' v‖ ≤ u := by
    intro v
    simp only [hg']
    split_ifs with h
    · rw [norm_zero]; exact u0.le
    · exact (small v h).trans (by linarith)
  set r := u ^ 3 with hr
  have r0 : 0 < r := by positivity
  set lam : Fin N → ℝ := fun v => r * Real.exp (-(‖g v‖ ^ 2 / κ)) with hlam
  have lam0 : ∀ v, 0 < lam v := fun v => mul_pos r0 (Real.exp_pos _)
  set l : Finset (Fin N) → Fin N → ℂ := fun P v => if v ∈ P then -(lam v : ℂ) else (lam v : ℂ) with hl
  have lb : ∀ P v, ‖l P v‖ ≤ r * Real.exp (-(‖g v‖ ^ 2 / κ)) := by
    intro P v
    have : ‖l P v‖ = lam v := by
      simp only [hl]
      split_ifs <;> simp [abs_of_pos (lam0 v)]
    rw [this]
  set F0 : Fin N → ℂ → ℂ := fun v w => Fs (F.ρ v) (F.ζ v) 0 w with hF0
  set ρP : Finset (Fin N) → Fin N → ℝ × ℝ → ℂ := fun P v =>
    if v ∈ J then rhoM (F.ρ v) (F.ζ v) (g v) (l P v) else rhoT (F.ρ v) (F.ζ v) (g' v) with hρP
  have gP : ∀ P v, Good (ρP P v) (F.ζ v) (κ / 2) (6 * M) (K1 κ M) u := by
    intro P v
    simp only [hρP]
    split_ifs
    · exact good_mix (c.base v) (c.m1 v) (c.m2 v) c.su r0.le le_rfl (lb P v)
    · exact good_tilt (c.base v) (c.m1 v) (c.m2 v) c.su (g'u v)
  have gT : ∀ v, Good (rhoT (F.ρ v) (F.ζ v) (g' v)) (F.ζ v) (κ / 2) (6 * M) (K1 κ M) u := fun v =>
    good_tilt (c.base v) (c.m1 v) (c.m2 v) c.su (g'u v)
  have mn := fun P v => mix_norm (c.base v) (c.m1 v) (c.m2 v) c.su r0.le le_rfl (lb P v)
  have ne1 : ∀ P v, (1:ℂ) + l P v * F0 v (g v) ≠ 0 := by
    intro P v z
    have := (mn P v).2.2.1
    rw [show Fs (F.ρ v) (F.ζ v) 0 (g v) = F0 v (g v) from rfl, z, norm_zero] at this
    linarith
  have neT : ∀ v, F0 v (g' v) ≠ 0 := fun v =>
    (F0_norm (c.base v) (c.m1 v) (c.m2 v) c.su (g'u v)).2.2
  set φ : Finset (Fin N) → (Fin N → ℝ × ℝ) → ℂ := fun P s =>
    ∏ v ∈ J, (1 + l P v * cexp (F.ζ v (s v) * g v)) with hφ
  set term : (Fin N → ℝ × ℝ) → ℂ := fun s => cexp (∑ v, g' v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s
    with hterm
  -- the expansion of `φ P` into exponentials
  have expand : ∀ P s, φ P s * term s = ∑ T ∈ J.powerset, (∏ v ∈ T, l P v)
      * (1 * cexp (∑ v, (g' v + if v ∈ T then g v else 0) * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s) := by
    intro P s
    have e : φ P s = ∑ T ∈ J.powerset, (∏ v ∈ T, l P v) * cexp (∑ v ∈ T, g v * F.ζ v (s v)) := by
      simp only [hφ]
      rw [prod_one_add]
      refine sum_congr rfl fun T _ => ?_
      rw [prod_mul_distrib, Complex.exp_sum]
      congr 1
      exact prod_congr rfl fun v _ => by rw [mul_comm]
    rw [e, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    have ex : ∑ v, (g' v + if v ∈ T then g v else 0) * F.ζ v (s v)
        = (∑ v, g' v * F.ζ v (s v)) + ∑ v ∈ T, g v * F.ζ v (s v) := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [ex, Complex.exp_add]
    simp only [hterm]
    ring
  have iT : ∀ g2 : Fin N → ℂ, Integrable
      (fun s => 1 * cexp (∑ v, g2 v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s) (Measure.pi fun _ => mu) :=
    fun g2 => Xi0_int c hR (fun _ => 1) continuous_const g2 zero_le_one fun s => by
      rw [norm_one, one_mul, prod_pow]
      exact one_le_pow₀ (one_le_P (F := F) s)
  have iP : ∀ P, Integrable (fun s => φ P s * term s) (Measure.pi fun _ => mu) := by
    intro P
    simp only [expand]
    exact integrable_finsetSum _ fun T _ => (iT _).const_mul _
  have id1 : ∀ P, ∫ s, φ P s * term s ∂(Measure.pi fun _ => mu)
      = (∏ v ∈ J, (1 + l P v * F0 v (g v))) * (∏ v, F0 v (g' v))
        * Zf { F with ρ := ρP P } Q univ := by
    intro P
    unfold Zf Tz
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    set A := ∏ v ∈ J, (1 + l P v * F0 v (g v)) with hA
    set B := ∏ v, F0 v (g' v) with hB
    have A0 : A ≠ 0 := prod_ne_zero_iff.2 fun v _ => ne1 P v
    have B0 : B ≠ 0 := prod_ne_zero_iff.2 fun v _ => neT v
    have site : ∀ v, ρP P v (s v) = F.ρ v (s v)
        * (if v ∈ J then 1 + l P v * cexp (F.ζ v (s v) * g v) else 1) * cexp (g' v * F.ζ v (s v))
        * (if v ∈ J then 1 + l P v * F0 v (g v) else 1)⁻¹ * (F0 v (g' v))⁻¹ := by
      intro v
      simp only [hρP]
      split_ifs with hv
      · have z : g' v = 0 := by simp [hg', hv]
        have z1 : F0 v (g' v) = 1 := by rw [z]; exact (c.base v).F00
        rw [z1, z]
        unfold rhoM
        simp only [zero_mul, Complex.exp_zero, mul_one, inv_one]
        rw [div_eq_mul_inv]
      · unfold rhoT
        rw [mul_comm (F.ζ v (s v)), div_eq_mul_inv]
        simp only [inv_one, mul_one]
        rfl
    have pr : ∏ v, ρP P v (s v)
        = (∏ v, F.ρ v (s v)) * φ P s * cexp (∑ v, g' v * F.ζ v (s v)) * A⁻¹ * B⁻¹ := by
      simp only [site, prod_mul_distrib, ← Complex.exp_sum, prod_inv_distrib, prod_ite_mem,
        univ_inter, hA, hB, hφ]
    simp only [hterm, fT, one_mul]
    rw [pr]
    field_simp
  have id2 : ∑ P ∈ J.powerset, (-1:ℂ) ^ P.card * ∫ s, φ P s * term s ∂(Measure.pi fun _ => mu)
      = (∏ v ∈ J, (2 * (lam v : ℂ))) * XiF F Q g := by
    have s1 : ∑ P ∈ J.powerset, (-1:ℂ) ^ P.card * ∫ s, φ P s * term s ∂(Measure.pi fun _ => mu)
        = ∫ s, ∑ P ∈ J.powerset, (-1:ℂ) ^ P.card * (φ P s * term s) ∂(Measure.pi fun _ => mu) := by
      rw [integral_finsetSum _ fun P _ => (iP P).const_mul _]
      exact sum_congr rfl fun P _ => (integral_const_mul _ _).symm
    rw [s1]
    unfold XiF Xi0
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    set k : Fin N → ℂ := fun v => cexp (F.ζ v (s v) * g v) with hk
    have key : ∑ P ∈ J.powerset, (-1:ℂ) ^ P.card * φ P s = (∏ v ∈ J, (2 * (lam v : ℂ))) * ∏ v ∈ J, k v := by
      rw [← prod_mul_distrib]
      have : ∀ v ∈ J, 2 * (lam v : ℂ) * k v
          = (-(1 - (lam v : ℂ) * k v)) + (1 + (lam v : ℂ) * k v) := fun v _ => by ring
      rw [prod_congr rfl this, prod_add]
      refine sum_congr rfl fun P hP => ?_
      rw [mem_powerset] at hP
      rw [prod_neg, mul_assoc]
      congr 1
      simp only [hφ]
      rw [← prod_sdiff hP, mul_comm]
      congr 1
      · refine prod_congr rfl fun v hv => ?_
        simp only [hl, if_pos hv, hk]
        ring
      · refine prod_congr rfl fun v hv => ?_
        simp only [hl, if_neg (mem_sdiff.1 hv).2, hk]
    have ex : (∏ v ∈ J, k v) * cexp (∑ v, g' v * F.ζ v (s v)) = cexp (∑ v, g v * F.ζ v (s v)) := by
      have : ∏ v ∈ J, k v = cexp (∑ v ∈ J, g v * F.ζ v (s v)) := by
        rw [Complex.exp_sum]
        exact prod_congr rfl fun v _ => by simp only [hk, mul_comm]
      rw [this, ← Complex.exp_add]
      congr 1
      have e1 : ∑ v ∈ J, g v * F.ζ v (s v) = ∑ v, if v ∈ J then g v * F.ζ v (s v) else 0 := by
        rw [sum_ite_mem, univ_inter]
      rw [e1, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      simp only [hg']
      split_ifs <;> ring
    have a : ∑ P ∈ J.powerset, (-1:ℂ) ^ P.card * (φ P s * term s)
        = (∑ P ∈ J.powerset, (-1:ℂ) ^ P.card * φ P s) * term s := by
      rw [sum_mul]
      exact sum_congr rfl fun P _ => by ring
    dsimp only
    rw [a, key]
    simp only [hterm]
    rw [← ex]
    ring
  -- the norm bound
  set X' := ‖XiF F Q g'‖ with hX'
  have tilt := XiF_tilt c hR g' g'u
  have each : ∀ P ∈ J.powerset, ‖(-1:ℂ) ^ P.card * ∫ s, φ P s * term s ∂(Measure.pi fun _ => mu)‖
      ≤ 8 ^ J.card * X' := by
    intro P _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, id1, norm_mul, norm_mul]
    have a1 : ‖∏ v ∈ J, (1 + l P v * F0 v (g v))‖ ≤ 2 ^ J.card := by
      rw [norm_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (mn P v).2.2.2
    have a2 := change (c.hyp gT) i0 (ρP P) (gP P) J (fun v hv => by simp only [hρP, if_neg hv])
    have a3 : X' = ‖∏ v, F0 v (g' v)‖
        * ‖Zf { F with ρ := fun v => rhoT (F.ρ v) (F.ζ v) (g' v) } Q univ‖ := by
      rw [hX', tilt, norm_mul]
    rw [mul_assoc, show (8:ℝ) ^ J.card = 2 ^ J.card * 4 ^ J.card by rw [← mul_pow]; norm_num, mul_assoc]
    refine mul_le_mul a1 ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    rw [a3]
    refine (mul_le_mul_of_nonneg_left a2 (norm_nonneg _)).trans (le_of_eq (by ring))
  have tot := (norm_sum_le _ _).trans (sum_le_sum each)
  rw [id2, sum_const, card_powerset, nsmul_eq_mul, norm_mul, norm_prod] at tot
  have lp : ∏ v ∈ J, ‖2 * (lam v : ℂ)‖ = 2 ^ J.card * r ^ J.card * Real.exp (-(∑ v ∈ J, ‖g v‖ ^ 2 / κ)) := by
    have e : ∀ v ∈ J, ‖2 * (lam v : ℂ)‖ = 2 * r * Real.exp (-(‖g v‖ ^ 2 / κ)) := by
      intro v _
      rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg (lam0 v).le]
      simp only [hlam]; ring
    rw [prod_congr rfl e, prod_mul_distrib, prod_const, mul_pow, ← Real.exp_sum, sum_neg_distrib]
  rw [lp] at tot
  set E := ∑ v ∈ J, ‖g v‖ ^ 2 / κ with hE
  have pos : 0 < 2 ^ J.card * r ^ J.card * Real.exp (-E) := by positivity
  refine le_of_mul_le_mul_left (tot.trans (le_of_eq ?_)) pos
  have e : (2:ℝ) ^ J.card * r ^ J.card * Real.exp (-E) * ((8 / r) ^ J.card * Real.exp E * X')
      = (2:ℝ) ^ J.card * 8 ^ J.card * X' := by
    have a : r ^ J.card * (8 / r) ^ J.card = 8 ^ J.card := by
      rw [← mul_pow]
      congr 1
      field_simp
    have b : Real.exp (-E) * Real.exp E = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (2 ^ J.card * X' * (Real.exp (-E) * Real.exp E)) * a
      + (2 ^ J.card * 8 ^ J.card * X') * b
  rw [e]
  push_cast
  ring

/-- **All shifts.** -/
def CL (κ u : ℝ) : ℝ := 256 / u ^ 2 + 16 * Real.log (8 / u ^ 3) / u ^ 2 + 1 / κ

lemma all_bound (g : Fin N → ℂ) (i0 : Fin N) :
    ‖XiF F Q g‖ ≤ ‖XiF F Q 0‖ * Real.exp ((∑ w, g w * Dg F Q w).re + CL κ u * ∑ v, ‖g v‖ ^ 2) := by
  have u0 := c.su.u0
  have u1 := c.su.u1
  have κ0 := c.κ0
  set J : Finset (Fin N) := univ.filter fun v => u / 4 < ‖g v‖ with hJ
  have small : ∀ v ∉ J, ‖g v‖ ≤ u / 4 := by
    intro v hv
    simpa [hJ] using hv
  set g' : Fin N → ℂ := fun v => if v ∈ J then 0 else g v with hg'
  have g'u : ∀ v, ‖g' v‖ ≤ u / 4 := by
    intro v
    simp only [hg']
    split_ifs with h
    · rw [norm_zero]; positivity
    · exact small v h
  have a := large_step c hR g J small i0
  have b := small_bound c hR g' g'u i0
  have z : ∀ v : Fin N, ‖(0 : Fin N → ℂ) v‖ ≤ u := fun v => by simp [u0.le]
  have X0 := norm_pos_iff.2 (XiF_ne c hR 0 z i0)
  have Xg := norm_pos_iff.2 (XiF_ne c hR g' (fun v => (g'u v).trans (by linarith)) i0)
  have b' : ‖XiF F Q g'‖ ≤ ‖XiF F Q 0‖
      * Real.exp ((∑ w, g' w * Dg F Q w).re + 128 / u ^ 2 * ∑ v, ‖g' v‖ ^ 2) := by
    have := (le_abs_self _).trans b
    rw [← Real.log_le_log_iff Xg (mul_pos X0 (Real.exp_pos _)), Real.log_mul X0.ne' (Real.exp_ne_zero _),
      Real.log_exp]
    linarith
  set Sg2 := ∑ v, ‖g v‖ ^ 2 with hS
  set SJ := ∑ v ∈ J, ‖g v‖ ^ 2 with hSJ
  have SJS : SJ ≤ Sg2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have SJ0 : 0 ≤ SJ := sum_nonneg fun _ _ => sq_nonneg _
  have S0 : 0 ≤ Sg2 := sum_nonneg fun _ _ => sq_nonneg _
  have big : ∀ v ∈ J, u ^ 2 ≤ 16 * ‖g v‖ ^ 2 := by
    intro v hv
    have := (mem_filter.1 hv).2
    have h := pow_le_pow_left₀ (by positivity) this.le 2
    nlinarith
  have card : (J.card : ℝ) ≤ 16 * SJ / u ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := sum_le_sum big
    rwa [sum_const, nsmul_eq_mul, ← mul_sum] at this
  have sq' : ∑ v, ‖g' v‖ ^ 2 ≤ Sg2 := by
    refine sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [hg']
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have lin : (∑ w, g' w * Dg F Q w).re ≤ (∑ w, g w * Dg F Q w).re + 128 / u ^ 2 * SJ := by
    have e : ∑ w, g' w * Dg F Q w = (∑ w, g w * Dg F Q w) - ∑ w ∈ J, g w * Dg F Q w := by
      have e1 : ∑ w ∈ J, g w * Dg F Q w = ∑ w, if w ∈ J then g w * Dg F Q w else 0 := by
        rw [sum_ite_mem, univ_inter]
      rw [e1, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      simp only [hg']
      split_ifs <;> ring
    rw [e, Complex.sub_re]
    have n : ‖∑ w ∈ J, g w * Dg F Q w‖ ≤ 128 / u ^ 2 * SJ := by
      refine (norm_sum_le _ _).trans ?_
      rw [hSJ, mul_sum]
      refine sum_le_sum fun v hv => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (Dg_le c hR v) (norm_nonneg _)).trans ?_
      have h := (mem_filter.1 hv).2
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ u0 (by positivity)]
      have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ 128 * ‖g v‖ * u by positivity)
      nlinarith
    have := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans n)
    linarith
  have L0 : 0 ≤ Real.log (8 / u ^ 3) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by positivity)]
    have := pow_le_one₀ (n := 3) u0.le u1
    linarith
  have pw : (8 / u ^ 3) ^ J.card ≤ Real.exp (16 * Real.log (8 / u ^ 3) / u ^ 2 * SJ) := by
    have p : (0:ℝ) < 8 / u ^ 3 := by positivity
    conv_lhs => rw [← Real.exp_log p]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    refine (mul_le_mul_of_nonneg_right card L0).trans (le_of_eq (by ring))
  have ex : ∑ v ∈ J, ‖g v‖ ^ 2 / κ = 1 / κ * SJ := by
    rw [hSJ, ← sum_div]; ring
  refine a.trans ?_
  rw [ex]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right pw (Real.exp_pos _).le) b' (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left SJS (show 0 ≤ 16 * Real.log (8 / u ^ 3) / u ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left SJS (show 0 ≤ 1 / κ by positivity)
  have h3 := mul_le_mul_of_nonneg_left SJS (show 0 ≤ 128 / u ^ 2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left sq' (show 0 ≤ 128 / u ^ 2 by positivity)
  have e : CL κ u * Sg2 = 128 / u ^ 2 * Sg2 + 128 / u ^ 2 * Sg2
      + 16 * Real.log (8 / u ^ 3) / u ^ 2 * Sg2 + 1 / κ * Sg2 := by unfold CL; ring
  rw [e]
  linarith

end

end

end BoundedDegree.Local.Core.Shift
