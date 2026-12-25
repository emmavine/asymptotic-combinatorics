module

public import BoundedDegree.Local.Core.Price.Shift.Peel

@[expose] public section

/-!
# The entire function `Ξ(g)`: non-vanishing, derivatives, the two bounds
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open Finset Complex MeasureTheory Filter
open scoped Real Topology Classical

noncomputable section

variable {N : ℕ}

structure Ctx (F : Fam2 N) (Q : Fin N → Fin N → ℂ) (κ M u α δ q : ℝ) (j : ℕ) : Prop where
  base : ∀ v, Base (F.ρ v) (F.ζ v) κ M
  m1 : ∀ v, Fs (F.ρ v) (F.ζ v) 1 0 = 0
  m2 : ∀ v, Fs (F.ρ v) (F.ζ v) 2 0 = 0
  su : Small_u κ M u
  edge : EdgeCond F.G F.R α j
  κ0 : 0 < κ
  M0 : 0 ≤ M
  δ0 : 0 < δ
  δk : δ ≤ κ / 4
  δu : 9 * δ ≤ u ^ 2
  Q : Sm2 Q δ q
  q1 : 1 ≤ q
  β : j * (α * (u ^ 6)⁻¹) ≤ 1
  W : Wb (κ / 2) (6 * M) (K1 κ M) * (q * u) ≤ 1

def Xi0 (F : Fam2 N) (Q : Fin N → Fin N → ℂ) (φ : (Fin N → ℝ × ℝ) → ℂ) (g : Fin N → ℂ) : ℂ :=
  ∫ s, φ s * cexp (∑ v, g v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s ∂(Measure.pi fun _ => mu)

def XiF (F : Fam2 N) (Q : Fin N → Fin N → ℂ) (g : Fin N → ℂ) : ℂ := Xi0 F Q (fun _ => 1) g

section
variable {F : Fam2 N} {Q : Fin N → Fin N → ℂ} {κ M u α δ q : ℝ} {j : ℕ} (c : Ctx F Q κ M u α δ q j)
include c

lemma Ctx.hyp {ρ' : Fin N → ℝ × ℝ → ℂ}
    (g : ∀ v, Good (ρ' v) (F.ζ v) (κ / 2) (6 * M) (K1 κ M) u) :
    Hyp { F with ρ := ρ' } (κ / 2) (6 * M) (K1 κ M) u α j Q δ q := by
  have u0 := c.su.u0
  refine
    { c := { good := g, edge := c.edge, κ0 := half_pos c.κ0, K0 := ?_, M0 := ?_, u0 := u0,
             u1 := c.su.u1, uk := ?_, β := c.β }
      δ0 := c.δ0, δk := ?_, δu := c.δu, Q := c.Q, q1 := c.q1, W := c.W }
  · have := c.M0; unfold K1; positivity
  · have := c.M0; positivity
  · have := c.su.uk
    nlinarith [sq_nonneg u]
  · have := c.δk
    have := c.κ0
    linarith

/-! ### Integrability -/

lemma cont_fT0 (hR : ∀ e, Continuous (F.R e)) : Continuous (fT F univ 0 Q 1 ∅) := by
  have cz : ∀ v : Fin N, Continuous fun s : Fin N → ℝ × ℝ => F.ζ v (s v) :=
    fun v => (c.base v).cζ.comp (continuous_apply v)
  have cr : ∀ v : Fin N, Continuous fun s : Fin N → ℝ × ℝ => F.ρ v (s v) :=
    fun v => (c.base v).cρ.comp (continuous_apply v)
  unfold fT
  refine (((( continuous_finsetProd _ fun v _ => cr v).mul
    (continuous_finsetProd _ fun v _ => (cz v).pow _)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => (continuous_const.mul (cz a)).mul (cz b))))).mul
    (continuous_finsetProd _ fun e _ => hR e)).mul
    (continuous_finsetProd _ fun e _ => continuous_const.add (continuous_const.mul (hR e)))

lemma norm_fT0 (s : Fin N → ℝ × ℝ) : ‖fT F univ 0 Q 1 ∅ s‖
    ≤ (1 + α) ^ (F.G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ (univ : Finset (Fin N))).card
      * ∏ v, (‖F.ρ v (s v)‖ * Real.exp (κ / 4 * ‖F.ζ v (s v)‖ ^ 2)) := by
  have h2 : ‖cexp ((1 / 2) * ∑ a, ∑ b, Q a b * F.ζ a (s a) * F.ζ b (s b))‖
      ≤ ∏ v, Real.exp (κ / 4 * ‖F.ζ v (s v)‖ ^ 2) := by
    rw [← Real.exp_sum, ← mul_sum]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    have h1 := quad_le c.δ0.le c.Q.op univ fun v => F.ζ v (s v)
    have h3 := mul_le_mul_of_nonneg_right c.δk
      (sum_nonneg (s := univ) fun v _ => sq_nonneg ‖F.ζ v (s v)‖)
    have h4 : (0:ℝ) ≤ ∑ v, ‖F.ζ v (s v)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h5 := mul_nonneg c.κ0.le h4
    norm_num
    linarith
  have h5 : ‖∏ e ∈ F.G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ (univ : Finset (Fin N))),
        (1 + (((1 : Sym2 (Fin N) → ℝ) e : ℝ) : ℂ) * F.R e s)‖
      ≤ (1 + α) ^ (F.G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ (univ : Finset (Fin N))).card := by
    rw [norm_prod, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => (norm_add_le _ _).trans ?_
    rw [norm_one, Pi.one_apply, Complex.ofReal_one, one_mul]
    have := c.edge.bd e s
    linarith
  unfold fT
  simp only [Pi.zero_apply, pow_zero, prod_const_one, mul_one, prod_empty]
  rw [norm_mul, norm_mul, norm_prod, prod_mul_distrib]
  have α0 := c.edge.α0
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (prod_nonneg fun _ _ => norm_nonneg _)) h5
    (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- Integrability of `φ e^{gζ} f` for `φ` of degree at most `3`, locally uniformly in `g`. -/
lemma dom (B C : ℝ) (C0 : 0 ≤ C) : ∃ D : (Fin N → ℝ × ℝ) → ℝ,
    Integrable D (Measure.pi fun _ => mu) ∧
    ∀ (φ : (Fin N → ℝ × ℝ) → ℂ) (g : Fin N → ℂ),
      (∀ s, ‖φ s‖ ≤ C * ∏ v, (1 + ‖F.ζ v (s v)‖) ^ 3) → (∀ v, ‖g v‖ ≤ B) →
      ∀ s, ‖φ s * cexp (∑ v, g v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s‖ ≤ D s := by
  set E := (1 + α) ^ (F.G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ (univ : Finset (Fin N))).card with hE
  set K := Real.exp ((3 + B) ^ 2 / (2 * κ)) with hK
  have α0 := c.edge.α0
  have E0 : 0 ≤ E := by positivity
  refine ⟨fun s => C * E * ∏ v, (K * (‖F.ρ v (s v)‖ * Real.exp (κ * ‖F.ζ v (s v)‖ ^ 2))),
    ((Integrable.fintype_prod (μ := fun _ : Fin N => mu)
      (f := fun v y => K * (‖F.ρ v y‖ * Real.exp (κ * ‖F.ζ v y‖ ^ 2)))
      fun v => (c.base v).int.const_mul K).const_mul (C * E)), fun φ g hφ hg s => ?_⟩
  have h1 : ‖cexp (∑ v, g v * F.ζ v (s v))‖ ≤ ∏ v, Real.exp (B * ‖F.ζ v (s v)‖) := by
    rw [← Real.exp_sum]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg v) (norm_nonneg _)
  rw [norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul (hφ s) h1 (norm_nonneg _)
    (mul_nonneg C0 (prod_nonneg fun _ _ => by positivity))) (norm_fT0 c s) (norm_nonneg _)
    (mul_nonneg (mul_nonneg C0 (prod_nonneg fun _ _ => by positivity))
      (prod_nonneg fun _ _ => (Real.exp_pos _).le))).trans ?_
  rw [← hE]
  have pt : ∀ v, (1 + ‖F.ζ v (s v)‖) ^ 3 * Real.exp (B * ‖F.ζ v (s v)‖)
        * (‖F.ρ v (s v)‖ * Real.exp (κ / 4 * ‖F.ζ v (s v)‖ ^ 2))
      ≤ K * (‖F.ρ v (s v)‖ * Real.exp (κ * ‖F.ζ v (s v)‖ ^ 2)) := by
    intro v
    set z := ‖F.ζ v (s v)‖ with hz
    have z0 : 0 ≤ z := norm_nonneg _
    have κ0 := c.κ0
    have a : (1 + z) ^ 3 ≤ Real.exp (3 * z) := by
      rw [show Real.exp (3 * z) = Real.exp z ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp z) 3
    have q : 3 * z + B * z + κ / 4 * z ^ 2 ≤ (3 + B) ^ 2 / (2 * κ) + κ * z ^ 2 := by
      have t : 0 ≤ (κ * z - (3 + B)) ^ 2 / (2 * κ) := by positivity
      have e : (κ * z - (3 + B)) ^ 2 / (2 * κ) = κ / 2 * z ^ 2 - (3 + B) * z + (3 + B) ^ 2 / (2 * κ) := by
        field_simp; ring
      have := mul_nonneg κ0.le (sq_nonneg z)
      linarith
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le)
      (by positivity)).trans ?_
    have := Real.exp_le_exp.2 q
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at this
    have := mul_le_mul_of_nonneg_left this (norm_nonneg (F.ρ v (s v)))
    rw [hK]
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have p := prod_le_prod₀ (s := univ) (fun v _ => by positivity) (fun v _ => pt v)
  rw [prod_mul_distrib, prod_mul_distrib] at p
  have := mul_le_mul_of_nonneg_left p (mul_nonneg C0 E0)
  exact le_trans (le_of_eq (by ring)) this

variable (hR : ∀ e, Continuous (F.R e))
include hR

lemma Xi0_int (φ : (Fin N → ℝ × ℝ) → ℂ) (cφ : Continuous φ) (g : Fin N → ℂ) {C : ℝ} (C0 : 0 ≤ C)
    (hφ : ∀ s, ‖φ s‖ ≤ C * ∏ v, (1 + ‖F.ζ v (s v)‖) ^ 3) :
    Integrable (fun s => φ s * cexp (∑ v, g v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s)
      (Measure.pi fun _ => mu) := by
  obtain ⟨D, iD, hD⟩ := dom c (∑ v, ‖g v‖) C C0
  have cz : ∀ v : Fin N, Continuous fun s : Fin N → ℝ × ℝ => F.ζ v (s v) :=
    fun v => (c.base v).cζ.comp (continuous_apply v)
  refine iD.mono' ((cφ.mul (Complex.continuous_exp.comp (continuous_finsetSum _ fun v _ =>
    continuous_const.mul (cz v)))).mul (cont_fT0 c hR)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  exact hD φ g hφ (fun v => single_le_sum (fun w _ => norm_nonneg (g w)) (mem_univ v)) s

/-- Derivative along a line. -/
lemma Xi0_deriv (φ : (Fin N → ℝ × ℝ) → ℂ) (cφ : Continuous φ) {C : ℝ} (C0 : 0 ≤ C)
    (hφ : ∀ s, ‖φ s‖ ≤ C * ∏ v, (1 + ‖F.ζ v (s v)‖) ^ 2) (g0 e : Fin N → ℂ) (τ : ℂ) :
    HasDerivAt (fun z => Xi0 F Q φ (g0 + z • e))
      (Xi0 F Q (fun s => φ s * ∑ v, e v * F.ζ v (s v)) (g0 + τ • e)) τ := by
  have cz : ∀ v : Fin N, Continuous fun s : Fin N → ℝ × ℝ => F.ζ v (s v) :=
    fun v => (c.base v).cζ.comp (continuous_apply v)
  set L : (Fin N → ℝ × ℝ) → ℂ := fun s => ∑ v, e v * F.ζ v (s v) with hL
  have cL : Continuous L := continuous_finsetSum _ fun v _ => continuous_const.mul (cz v)
  set E := ∑ v, ‖e v‖ with hE
  have E0 : 0 ≤ E := sum_nonneg fun _ _ => norm_nonneg _
  have one : ∀ s : Fin N → ℝ × ℝ, ∀ v, 1 + ‖F.ζ v (s v)‖ ≤ ∏ w, (1 + ‖F.ζ w (s w)‖) := by
    intro s v
    rw [← mul_prod_erase univ (fun w => 1 + ‖F.ζ w (s w)‖) (mem_univ v)]
    refine le_mul_of_one_le_right (by positivity) ?_
    refine le_of_eq_of_le (prod_const_one (s := univ.erase v)).symm
      (prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => le_add_of_nonneg_right (norm_nonneg _))
  have Lb : ∀ s, ‖L s‖ ≤ E * ∏ w, (1 + ‖F.ζ w (s w)‖) := by
    intro s
    rw [hE, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans (one s v)) (norm_nonneg _)
  have φL : ∀ s, ‖φ s * L s‖ ≤ (C * E) * ∏ v, (1 + ‖F.ζ v (s v)‖) ^ 3 := by
    intro s
    rw [norm_mul]
    refine (mul_le_mul (hφ s) (Lb s) (norm_nonneg _)
      (mul_nonneg C0 (prod_nonneg fun _ _ => by positivity))).trans (le_of_eq ?_)
    rw [prod_pow, prod_pow]
    ring
  have φ3 : ∀ s, ‖φ s‖ ≤ C * ∏ v, (1 + ‖F.ζ v (s v)‖) ^ 3 := by
    intro s
    refine (hφ s).trans (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
      fun v _ => ?_) C0)
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  set B := ∑ v, (‖g0 v‖ + (‖τ‖ + 1) * ‖e v‖) with hB
  obtain ⟨D, iD, hD⟩ := dom c B (C * E) (mul_nonneg C0 E0)
  have gb : ∀ z ∈ Metric.ball τ 1, ∀ v, ‖(g0 + z • e) v‖ ≤ B := by
    intro z hz v
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have zb : ‖z‖ ≤ ‖τ‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z τ
      linarith
    refine le_trans ?_ (single_le_sum (f := fun w => ‖g0 w‖ + (‖τ‖ + 1) * ‖e w‖)
      (fun w _ => by positivity) (mem_univ v))
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right zb (norm_nonneg _)
  have meas : ∀ (ψ : (Fin N → ℝ × ℝ) → ℂ), Continuous ψ → ∀ z : ℂ, AEStronglyMeasurable
      (fun s => ψ s * cexp (∑ v, (g0 + z • e) v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s)
      (Measure.pi fun _ => mu) := fun ψ cψ z =>
    ((cψ.mul (Complex.continuous_exp.comp (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (cz v)))).mul (cont_fT0 c hR)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => φ s * cexp (∑ v, (g0 + z • e) v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s)
    (F' := fun z s => (φ s * L s) * cexp (∑ v, (g0 + z • e) v * F.ζ v (s v)) * fT F univ 0 Q 1 ∅ s)
    (bound := D) (s := Metric.ball τ 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun z => meas φ cφ z)
    (Xi0_int c hR φ cφ _ C0 φ3) (meas _ (cφ.mul cL) τ)
    (Eventually.of_forall fun s z hz => hD _ _ φL (gb z hz) s) iD
    (Eventually.of_forall fun s z _ => ?_)).2
  have ex : ∀ z : ℂ, ∑ v, (g0 + z • e) v * F.ζ v (s v) = (∑ v, g0 v * F.ζ v (s v)) + z * L s := by
    intro z
    simp only [hL, mul_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [ex]
  have d := ((((hasDerivAt_id z).mul_const (L s)).const_add
    (∑ v, g0 v * F.ζ v (s v))).cexp.const_mul (φ s)).mul_const (fT F univ 0 Q 1 ∅ s)
  simp only [id, one_mul] at d
  refine d.congr_deriv ?_
  ring

/-! ### Non-vanishing and the cost of changing coordinates -/

lemma XiF_tilt (g : Fin N → ℂ) (hg : ∀ v, ‖g v‖ ≤ u) :
    XiF F Q g = (∏ v, Fs (F.ρ v) (F.ζ v) 0 (g v))
      * Zf { F with ρ := fun v => rhoT (F.ρ v) (F.ζ v) (g v) } Q univ := by
  unfold XiF Xi0 Zf Tz
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have ne : ∀ v, Fs (F.ρ v) (F.ζ v) 0 (g v) ≠ 0 := fun v =>
    (F0_norm (c.base v) (c.m1 v) (c.m2 v) c.su (hg v)).2.2
  have e : ∏ v, rhoT (F.ρ v) (F.ζ v) (g v) (s v)
      = (∏ v, F.ρ v (s v)) * cexp (∑ v, g v * F.ζ v (s v)) * (∏ v, Fs (F.ρ v) (F.ζ v) 0 (g v))⁻¹ := by
    rw [Complex.exp_sum, ← prod_inv_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    unfold rhoT
    rw [mul_comm (F.ζ v (s v)), div_eq_mul_inv]
  have P : ∏ v, Fs (F.ρ v) (F.ζ v) 0 (g v) ≠ 0 := prod_ne_zero_iff.2 fun v _ => ne v
  simp only [fT, one_mul]
  rw [e]
  field_simp

lemma XiF_ne (g : Fin N → ℂ) (hg : ∀ v, ‖g v‖ ≤ u) (i0 : Fin N) : XiF F Q g ≠ 0 := by
  rw [XiF_tilt c hR g hg]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun v _ =>
    (F0_norm (c.base v) (c.m1 v) (c.m2 v) c.su (hg v)).2.2) ?_
  exact Zf_ne (c.hyp fun v => good_tilt (c.base v) (c.m1 v) (c.m2 v) c.su (hg v)) i0 _

lemma XiF_change (g g' : Fin N → ℂ) (hg : ∀ v, ‖g v‖ ≤ u) (hg' : ∀ v, ‖g' v‖ ≤ u)
    (T : Finset (Fin N)) (e : ∀ v ∉ T, g v = g' v) (i0 : Fin N) :
    ‖XiF F Q g‖ ≤ 16 ^ T.card * ‖XiF F Q g'‖ := by
  rw [XiF_tilt c hR g hg, XiF_tilt c hR g' hg', norm_mul, norm_mul, norm_prod, norm_prod]
  set a : Fin N → ℝ := fun v => ‖Fs (F.ρ v) (F.ζ v) 0 (g v)‖ with ha
  set b : Fin N → ℝ := fun v => ‖Fs (F.ρ v) (F.ζ v) 0 (g' v)‖ with hb
  have na := fun v => F0_norm (c.base v) (c.m1 v) (c.m2 v) c.su (hg v)
  have nb := fun v => F0_norm (c.base v) (c.m1 v) (c.m2 v) c.su (hg' v)
  have b0 : 0 ≤ ∏ v, b v := prod_nonneg fun _ _ => norm_nonneg _
  have P : ∏ v, a v ≤ 4 ^ T.card * ∏ v, b v := by
    have h1 : ∀ v, a v ≤ (if v ∈ T then 4 else 1) * b v := by
      intro v
      split_ifs with hv
      · have h2 : a v ≤ 2 := (na v).2.1
        have h3 : 1 / 2 ≤ b v := (nb v).1
        linarith
      · rw [one_mul]; simp only [ha, hb, e v hv, le_refl]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => h1 v).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
  have Z := change (c.hyp fun v => good_tilt (c.base v) (c.m1 v) (c.m2 v) c.su (hg' v)) i0
    (fun v => rhoT (F.ρ v) (F.ζ v) (g v))
    (fun v => good_tilt (c.base v) (c.m1 v) (c.m2 v) c.su (hg v)) T
    (fun v hv => by simp only [e v hv])
  refine (mul_le_mul P Z (norm_nonneg _) (mul_nonneg (by positivity) b0)).trans (le_of_eq ?_)
  rw [show (16:ℝ) ^ T.card = 4 ^ T.card * 4 ^ T.card by rw [← mul_pow]; norm_num]
  ring

end

end

end BoundedDegree.Local.Core.Shift
