module

public import BoundedDegree.Local.Core.Price.Coef.Expand

@[expose] public section

/-!
# The coefficient formulas
-/

namespace BoundedDegree.Local.Core.Coef

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Core.Price Filter
open BoundedDegree.Local.Boundary (GC)
open BoundedDegree.Local.Core.Poly (BC ic)
open scoped Real Classical Topology

noncomputable section

lemma poly_diff {β : Type*} (T : Finset β) (c : β → ℂ) (k : β → ℕ) :
    Differentiable ℂ fun t : ℂ => ∑ f ∈ T, c f * t ^ k f :=
  Differentiable.fun_sum fun _ _ => (differentiable_pow _).const_mul _

lemma iteratedDeriv_poly {β : Type*} (T : Finset β) (c : β → ℂ) (k : β → ℕ) (q : ℕ) :
    iteratedDeriv q (fun t : ℂ => ∑ f ∈ T, c f * t ^ k f) 0
      = q.factorial * ∑ f ∈ T, if k f = q then c f else 0 := by
  rw [iteratedDeriv_fun_sum fun f _ => (contDiff_const.mul (contDiff_id.pow _)).contDiffAt, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [iteratedDeriv_mono]
  split_ifs <;> ring

lemma log_lip {a b : ℂ} (ha : ‖a - 1‖ ≤ 1 / 2) (hb : ‖b - 1‖ ≤ 1 / 2) :
    ‖log a - log b‖ ≤ 2 * ‖a - b‖ := by
  have mem : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2), z ∈ slitPlane ∧ ‖z⁻¹‖ ≤ 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    constructor
    · have := Complex.mem_slitPlane_of_norm_lt_one (z := z - 1) (lt_of_le_of_lt hz (by norm_num))
      rwa [add_sub_cancel] at this
    · have h1 : 1 / 2 ≤ ‖z‖ := by
        have := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one, norm_sub_rev] at this
        linarith
      rw [norm_inv]
      refine (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := log) (f' := fun z => z⁻¹)
    (s := Metric.closedBall (1 : ℂ) (1 / 2)) (C := 2)
    (fun z hz => (Complex.hasDerivAt_log (mem z hz).1).hasDerivWithinAt)
    (fun z hz => (mem z hz).2) (convex_closedBall _ _)
    (show b ∈ _ by rwa [Metric.mem_closedBall, dist_eq_norm])
    (show a ∈ _ by rwa [Metric.mem_closedBall, dist_eq_norm])
  exact h

variable {N L Δ j a : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
  (b : Base Δ G S j a) {x : ℝ} (x1 : |x| ≤ 1)
  (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2) {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)

local notation "s" => sys G S j a b x1 hx hd L
local notation "m" => mV S j a x d

/-- The coefficient of an item. -/
def c1 (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (m0 : Fin N → ℂ) : Al N L → ℂ :=
  Wt G S j m0 1 0

/-- Its order in `t`. -/
def Kd : Al N L → ℕ := Sum.elim (fun i => tk i.1) fun _ => 0

lemma Wt_zero (m0 : Fin N → ℂ) (t : ℂ) (i : Al N L) :
    Wt G S j m0 t 0 i = c1 G S j a m0 i * t ^ Kd i := by
  rcases i with i | u <;> simp [Wt, c1, Kd]

lemma c1_Kd (m0 : Fin N → ℂ) (i : Al N L) (h : Kd i = 0) : c1 G S j a m0 i = 0 := by
  rcases i with i | u
  · simp only [c1, Wt, Sum.elim_inl, one_pow, mul_one]
    exact cf_tk0 G S j m0 i h
  · simp [c1, Wt]

include b in
lemma small : ∃ r > (0 : ℝ), r ≤ 1 ∧ ∀ t : ℂ, ‖t‖ < r →
    ∀ u v φ, ‖t * y1 S j a u v φ‖ ≤ 1 / 2 := by
  have hR := R0_nonneg Δ
  refine ⟨1 / (2 * (R0 Δ ^ 2 + 1)), by positivity, ?_, fun t ht u v φ => ?_⟩
  · rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg (R0 Δ)]
  have j1 : (1 : ℝ) ≤ j := by
    have h1 := b.a1; have h2 := b.aj
    exact_mod_cast (show 1 ≤ j by omega)
  have h1 : ‖y1 S j a u v φ‖ ≤ R0 Δ ^ 2 := by
    unfold y1
    rw [norm_div, norm_mul, Complex.norm_natCast, pow_two]
    refine (div_le_self (by positivity) j1).trans ?_
    exact mul_le_mul (b.ole u (φ u)) (b.ole v (φ v)) (norm_nonneg _) hR
  rw [norm_mul]
  refine (mul_le_mul ht.le h1 (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

include b in
lemma Rm_le {t : ℂ} (hy : ∀ u v φ, ‖t * y1 S j a u v φ‖ ≤ 1 / 2) (φ : Fin N → ℝ) :
    ‖Rm L G S j a t φ‖ ≤ (N : ℝ) ^ 2 * (R0 Δ ^ 2) ^ (L + 1) * ‖t‖ ^ (L + 1) := by
  have hR := R0_nonneg Δ
  have j1 : (1 : ℝ) ≤ j := by
    have h1 := b.a1; have h2 := b.aj
    exact_mod_cast (show 1 ≤ j by omega)
  set B : ℝ := (R0 Δ ^ 2) ^ (L + 1) * ‖t‖ ^ (L + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  have term : ∀ u v : Fin N, ‖if (GC G S).Adj u v then log (1 + t * y1 S j a u v φ)
      - logTaylor (L + 1) (t * y1 S j a u v φ) else 0‖ ≤ 2 * B := by
    intro u v
    split_ifs
    swap
    · simpa using hB0
    have h1 := hy u v φ
    refine (Complex.norm_log_sub_logTaylor_le L (lt_of_le_of_lt h1 (by norm_num))).trans ?_
    have h2 : ‖t * y1 S j a u v φ‖ ^ (L + 1) ≤ B := by
      have h3 : ‖y1 S j a u v φ‖ ≤ R0 Δ ^ 2 := by
        unfold y1
        rw [norm_div, norm_mul, Complex.norm_natCast, pow_two]
        refine (div_le_self (by positivity) j1).trans ?_
        exact mul_le_mul (b.ole u (φ u)) (b.ole v (φ v)) (norm_nonneg _) hR
      rw [norm_mul, mul_pow, hB, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 _) (by positivity)
    have h4 : (1 - ‖t * y1 S j a u v φ‖)⁻¹ ≤ 2 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by norm_num)
    have h5 : 0 ≤ (1 - ‖t * y1 S j a u v φ‖)⁻¹ := inv_nonneg.2 (by linarith)
    have h6 := mul_le_mul h2 h4 h5 hB0
    refine (div_le_self (mul_nonneg (by positivity) h5) ?_).trans (h6.trans (le_of_eq (by ring)))
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  unfold Rm
  rw [norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ => (norm_sum_le _ _).trans
    (sum_le_sum fun v _ => term u v)).trans (le_of_eq ?_))
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hB]
  ring

set_option maxHeartbeats 600000 in
/-- The difference between the true integral and its truncation. -/
lemma trunc (hL : 1 ≤ L) (g : (Fin N → ℝ) → ℂ) (cg : Continuous g) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t : ℂ, ‖t‖ < r →
      ‖(∫ φ, Fint s G S j a m t φ * g φ ∂(Measure.pi fun _ => arc))
          - ∫ φ, (s).P φ * cexp (Xl G S j m s t φ) * g φ ∂(Measure.pi fun _ => arc)‖
        ≤ C * ‖t‖ ^ (L + 1)
      ∧ ‖∫ φ, (s).P φ * cexp (Xl G S j m s t φ) * g φ ∂(Measure.pi fun _ => arc)‖ ≤ C := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  obtain ⟨r0, r00, r01, hy⟩ := small (S := S) b
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have cX : Continuous fun p : ℂ × (Fin N → ℝ) => Xl G S j m s p.1 p.2 := by
    unfold Xl
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const.mul (continuous_fst.pow _)).mul (((s).cobs (Sum.inl i)).comp continuous_snd)
  obtain ⟨Xm, hXm⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod hK).exists_bound_of_continuousOn
    cX.continuousOn
  obtain ⟨gm, hgm⟩ := hK.exists_bound_of_continuousOn cg.continuousOn
  set Z : ℝ := ∫ φ, ‖(s).P φ‖ ∂(Measure.pi fun _ => arc) with hZ
  have Z0 : 0 ≤ Z := integral_nonneg fun _ => norm_nonneg _
  set D : ℝ := (N : ℝ) ^ 2 * (R0 Δ ^ 2) ^ (L + 1) with hD
  have D0 : 0 ≤ D := by positivity
  set E : ℝ := Real.exp |Xm| * |gm| with hE
  have E0' : 0 ≤ E := by positivity
  set r : ℝ := min r0 (1 / (D + 1)) with hr
  have r_pos : 0 < r := lt_min r00 (by positivity)
  refine ⟨r, r_pos, Z * E * (2 * D + 1), mul_nonneg (mul_nonneg Z0 E0') (by linarith), fun t ht => ?_⟩
  have ht0 : ‖t‖ < r0 := ht.trans_le (min_le_left _ _)
  have ht1 : ‖t‖ ≤ 1 := ht0.le.trans r01
  have hyt := hy t ht0
  have cxt : Continuous fun φ => Xl G S j m s t φ := by
    unfold Xl
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((s).cobs (Sum.inl i))
  have i1 : Integrable (fun φ => Fint s G S j a m t φ * g φ) (Measure.pi fun _ => arc) :=
    integrable_cube ((cFint b x1 hx hd t).mul cg)
  have i2 : Integrable (fun φ => (s).P φ * cexp (Xl G S j m s t φ) * g φ) (Measure.pi fun _ => arc) :=
    integrable_cube (((s).cP.mul cxt.cexp).mul cg)
  have hPi : Integrable (fun φ => ‖(s).P φ‖) (Measure.pi fun _ : Fin N => arc) :=
    (integrable_cube (s).cP).norm
  have hexp : ∀ φ ∈ Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) (2 * π),
      ‖cexp (Xl G S j m s t φ)‖ * ‖g φ‖ ≤ E := by
    intro φ hφ
    have h1 := hXm (t, φ) ⟨by simpa using ht1, hφ⟩
    refine mul_le_mul ?_ ((hgm φ hφ).trans (le_abs_self _)) (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (h1.trans (le_abs_self _)))
  constructor
  · rw [← integral_sub i1 i2]
    have bd : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc),
        ‖Fint s G S j a m t φ * g φ - (s).P φ * cexp (Xl G S j m s t φ) * g φ‖
          ≤ ‖(s).P φ‖ * (E * (2 * D * ‖t‖ ^ (L + 1))) := by
      refine ae_cube.mono fun φ hφ => ?_
      rw [Fint_eq b x1 hx hd hL t hyt]
      have e : (s).P φ * cexp (Xl G S j m s t φ) * cexp (Rm L G S j a t φ) * g φ
            - (s).P φ * cexp (Xl G S j m s t φ) * g φ
          = (s).P φ * (cexp (Xl G S j m s t φ) * g φ) * (cexp (Rm L G S j a t φ) - 1) := by ring
      rw [e, norm_mul, norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 := Rm_le (L := L) b hyt φ
      have h2 : ‖Rm L G S j a t φ‖ ≤ 1 := by
        refine h1.trans ?_
        have h3 : ‖t‖ ^ (L + 1) ≤ 1 / (D + 1) :=
          (pow_le_of_le_one (norm_nonneg _) ht1 (Nat.succ_ne_zero _)).trans
            (ht.le.trans (min_le_right _ _))
        refine (mul_le_mul_of_nonneg_left h3 D0).trans ?_
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      refine mul_le_mul (hexp φ hφ) ((Complex.norm_exp_sub_one_le h2).trans ?_) (norm_nonneg _) E0'
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 zero_le_two
    refine (norm_integral_le_of_norm_le (hPi.mul_const _) bd).trans ?_
    rw [integral_mul_const, ← hZ]
    have : 0 ≤ Z * E * ‖t‖ ^ (L + 1) := mul_nonneg (mul_nonneg Z0 E0') (by positivity)
    have e : Z * E * (2 * D + 1) * ‖t‖ ^ (L + 1)
        = Z * (E * (2 * D * ‖t‖ ^ (L + 1))) + Z * E * ‖t‖ ^ (L + 1) := by ring
    linarith only [this, e]
  · have bd : ∀ᵐ φ ∂(Measure.pi fun _ : Fin N => arc),
        ‖(s).P φ * cexp (Xl G S j m s t φ) * g φ‖ ≤ ‖(s).P φ‖ * E := by
      refine ae_cube.mono fun φ hφ => ?_
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hexp φ hφ) (norm_nonneg _)
    refine (norm_integral_le_of_norm_le (hPi.mul_const _) bd).trans ?_
    rw [integral_mul_const, ← hZ]
    have : 0 ≤ Z * E * (2 * D) := mul_nonneg (mul_nonneg Z0 E0') (by linarith)
    linarith only [this]

end

end BoundedDegree.Local.Core.Coef
