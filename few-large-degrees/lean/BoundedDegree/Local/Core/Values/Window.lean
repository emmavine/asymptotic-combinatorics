module

public import BoundedDegree.Local.Core.Values.VCore

@[expose] public section

/-!
# The central window, used for `ICore`
-/

namespace BoundedDegree.Local.Core

open Finset Complex MeasureTheory Filter BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary
open scoped Real Classical Topology Nat

noncomputable section

set_option maxHeartbeats 2000000 in
/-- Two parabolas enclose the exponent on the window. -/
theorem window (L Δ : ℕ) (hL : 4 ≤ L) : ∃ cmax > (0 : ℝ), cmax ≤ 1 ∧ ∃ E ≥ (0 : ℝ), ∃ N₀ : ℕ,
    ∀ c0, 0 < c0 → c0 ≤ cmax → ∀ N ≥ N₀, ∀ j a, Range Δ N j a → ∀ G ∈ regs N j,
      ∃ d0 d1 : ℝ, |d1| ≤ E * (N / j)
        ∧ ContinuousOn (fun x : ℝ => -(N * x ^ 2 / 2) + (Strunc L G j a x).re) (Set.Icc (-c0) c0)
        ∧ (∀ x : ℝ, |x| ≤ c0 → d0 + d1 * x - 3 / 2 * N * x ^ 2
            ≤ -(N * x ^ 2 / 2) + (Strunc L G j a x).re)
        ∧ (∀ x : ℝ, |x| ≤ c0 → -(N * x ^ 2 / 2) + (Strunc L G j a x).re
            ≤ d0 + d1 * x - N * x ^ 2 / 2) := by
  obtain ⟨R, hR, K0, hK0, hmom⟩ := moment_bounds Δ
  obtain ⟨E1, hE1, S1⟩ := S1_est Δ L hL K0 hK0
  obtain ⟨E2', hE2', S2'⟩ := S2_det Δ L hL K0 hK0
  obtain ⟨Cd, hCd, hdev⟩ := dev_le L
  set W : ℝ := Wm K0 Δ L with hWm
  have hW1 : 1 ≤ W := one_le_Wm hK0
  set CM : ℝ := 1 + (L : ℝ) * (2 * L + 1) * W with hCM
  have hCM1 : 1 ≤ CM := by
    have : 0 ≤ (L : ℝ) * (2 * L + 1) * W := by
      have : 0 ≤ W := by linarith
      positivity
    linarith
  set Cr : ℝ := CM * (1 / R ^ 3 + 1 / R ^ 4 + 2 / R ^ 5) with hCr
  have hCr0 : 0 < Cr := by
    refine mul_pos (by linarith) ?_
    positivity
  have hCb0 : 0 ≤ 2 * CM / R ^ 5 := by
    have : 0 ≤ CM := by linarith
    positivity
  obtain ⟨Nb, hbN⟩ := bN_large (4 * (Δ : ℝ) + 4 + 4 * E2')
  refine ⟨min (min 1 (R / 2)) (1 / (4 * Cr)), lt_min (lt_min one_pos (by linarith)) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), E1 * (Cd + 1), mul_nonneg hE1 (by linarith), Nb,
    fun c0 hc0 hcmax N hNb j a hr G hG => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hr
  have hc1 : c0 ≤ 1 := hcmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcR : c0 ≤ R / 2 := hcmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcCr : c0 * Cr ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right (hcmax.trans (min_le_right _ _)) hCr0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have hBj := hbN N hNb j hbj
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hj4Δ : 4 * Δ ≤ j := by
    have : ((4 * Δ : ℕ) : ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  have hG' : IsRegular G j := (mem_filter.1 hG).2
  have h : Ctx Δ N j a G K0 R := ⟨hG', ha1, haΔ, hj4Δ, hjN, hK0, hR, fun x hx => hmom j a ha1 haΔ hj4Δ x hx⟩
  have j0 := h.jpos
  have N0 := h.Npos
  have jN := h.jleN
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by have := h.j4; omega)
  set D : ℝ := devL L N j G with hD
  have D0 : 0 ≤ D := devL_nonneg _ _ _ _
  have hDd : D ≤ Cd * (N / j) := hdev N j G hG' h.j4 hjN
  -- the function
  set S : ℂ → ℂ := Sr L G j a 0 with hS
  have hder : ∀ r ≤ 3, ∀ x : ℂ, ‖x‖ ≤ R → HasDerivAt (Sr L G j a r) (Sr L G j a (r + 1) x) x :=
    fun r hr x hx => hasDerivAt_Sr h hx hr
  have hdiff : DiffContOnCl ℂ S (Metric.ball 0 R) := by
    refine DifferentiableOn.diffContOnCl fun x hx => ?_
    rw [closure_ball _ hR.ne', Metric.mem_closedBall, dist_zero_right] at hx
    exact (hder 0 (by norm_num) x hx).differentiableAt.differentiableWithinAt
  have hbound : ∀ x : ℂ, ‖x‖ ≤ R → ‖S x‖ ≤ CM * N := by
    intro x hx
    obtain ⟨h1, -, -⟩ := h.mom x hx
    rw [hS]
    unfold Sr
    have a1 : ‖(N : ℂ) * Lg j a 0 x‖ ≤ N := by
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
      have := Complex.norm_log_one_add_half_le_self (z := psi j a x - 1) h1
      rw [show 1 + (psi j a x - 1) = psi j a x by ring] at this
      exact this.trans (by linarith)
    have a2 : ∀ k ∈ range L, ‖((k + 1).factorial : ℂ)⁻¹
        * ∑ v ∈ range (2 * (k + 1) + 1), Ev G j a (k + 1) 0 v x‖ ≤ (2 * L + 1) * (W * N) := by
      intro k hk
      rw [mem_range] at hk
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
        (by exact_mod_cast (k + 1).factorial_pos))).trans ?_
      have a3 : ∀ v ∈ range (2 * (k + 1) + 1), ‖Ev G j a (k + 1) 0 v x‖ ≤ W * N := by
        intro v hv
        rw [mem_range] at hv
        have := Ev_det h (L := L) (n := k + 1) (r := 0) (v := v) (Nat.succ_pos k) (by omega)
          (by norm_num) (by omega) hx 0 (fun _ _ _ _ _ => Nat.zero_le _)
        simpa using this
      refine (norm_sum_le _ _).trans ((sum_le_sum a3).trans ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      exact_mod_cast (show 2 * (k + 1) + 1 ≤ 2 * L + 1 by omega)
    refine (norm_add_le _ _).trans ((add_le_add a1 ((norm_sum_le _ _).trans (sum_le_sum a2))).trans
      (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul, hCM]
    ring
  have hit : ∀ r ≤ 4, iteratedDeriv r S =ᶠ[𝓝 0] Sr L G j a r := by
    intro r
    induction r with
    | zero => intro _; rw [iteratedDeriv_zero]
    | succ r ih =>
      intro hr
      rw [iteratedDeriv_succ]
      refine (ih (by omega)).deriv.trans ?_
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hR) fun x hx => ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact (hder r (by omega) x hx.le).deriv
  have hit0 : ∀ r ≤ 4, iteratedDeriv r S 0 = Sr L G j a r 0 := fun r hr => (hit r hr).eq_of_nhds
  obtain ⟨hcau, htay⟩ := taylor5 hR hdiff (M := CM * N) (fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hbound z hz.le)
  set d : ℕ → ℝ := fun k => (Sr L G j a k 0).re with hd
  have hcoef : ∀ k ≤ 4, |d k / (k ! : ℝ)| ≤ CM * N / R ^ k := by
    intro k hk
    have := (abs_re_le_norm _).trans (hcau k)
    rwa [hit0 k hk, Complex.div_natCast_re] at this
  -- real Taylor expansion
  have htayr : ∀ x : ℝ, |x| ≤ c0 → |(S x).re - (d 0 + d 1 * x + d 2 / 2 * x ^ 2 + d 3 / 6 * x ^ 3
      + d 4 / 24 * x ^ 4)| ≤ 2 * CM / R ^ 5 * N * |x| ^ 5 := by
    intro x hx
    have hxR : ‖(x : ℂ)‖ ≤ R / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans hcR
    have h1 := (abs_re_le_norm _).trans (htay x hxR)
    have e : (∑ k ∈ range 5, iteratedDeriv k S 0 / (k ! : ℂ) * (x : ℂ) ^ k).re
        = d 0 + d 1 * x + d 2 / 2 * x ^ 2 + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4 := by
      have e1 : ∀ k ≤ 4, (iteratedDeriv k S 0 / (k ! : ℂ) * (x : ℂ) ^ k).re = d k / (k ! : ℝ) * x ^ k := by
        intro k hk
        rw [hit0 k hk, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.div_natCast_re]
      rw [Complex.re_sum]
      simp only [sum_range_succ, sum_range_zero, zero_add]
      rw [e1 0 (by norm_num), e1 1 (by norm_num), e1 2 (by norm_num), e1 3 (by norm_num),
        e1 4 le_rfl]
      norm_num [Nat.factorial]
    rw [sub_re, e] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, div_pow]
    ring
  set φ0 : ℝ → ℝ := fun x => -(N * x ^ 2 / 2) + (S x).re with hφ
  have hI0 : I0 L G j a c0 = Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0, Real.exp (φ0 x) := by
    unfold I0
    refine congrArg _ (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_)
    have hx' : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_le.2 hx
      linarith
    simp only [hφ, hS]
    rw [Strunc_eq_Sr h hx']
  have hcont : ContinuousOn φ0 (Set.Icc (-c0) c0) := by
    refine (by fun_prop : Continuous fun x : ℝ => -((N : ℝ) * x ^ 2 / 2)).continuousOn.add ?_
    refine continuous_re.comp_continuousOn (hdiff.continuousOn.comp continuous_ofReal.continuousOn
      fun x hx => ?_)
    rw [closure_ball _ hR.ne', Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs]
    have := abs_le.2 hx
    linarith
  have nre : ∀ (z : ℂ) (t b : ℝ), ‖z - (t : ℂ)‖ ≤ b → |z.re - t| ≤ b := by
    intro z t b hz
    refine le_trans ?_ hz
    rw [← Complex.ofReal_re t, ← sub_re, Complex.ofReal_re]
    exact abs_re_le_norm _
  have b1 : |d 1| ≤ E1 * (D + 1 / (j : ℝ)) := (abs_re_le_norm _).trans (S1 N j a G R h)
  have b2' : |d 2 + N| ≤ N / 4 := by
    have := nre (Sr L G j a 2 0) (-N) (E2' * (N / j))
      (by rw [Complex.ofReal_neg, Complex.ofReal_natCast, sub_neg_eq_add]; exact S2' N j a G R h)
    rw [sub_neg_eq_add] at this
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ j0]
    have h1 : 4 * E2' ≤ j := by linarith
    have := mul_le_mul_of_nonneg_right h1 N0.le
    linarith
  -- rest of order three
  have hrest : ∀ x : ℝ, |x| ≤ c0 → |φ0 x - (d 0 + d 1 * x + (d 2 - N) / 2 * x ^ 2)|
      ≤ N * x ^ 2 / 4 := by
    intro x hx
    have x1 : |x| ≤ 1 := hx.trans hc1
    have c3 := hcoef 3 (by norm_num)
    have c4 := hcoef 4 le_rfl
    norm_num [Nat.factorial] at c3 c4
    have t5 := htayr x hx
    have e : φ0 x - (d 0 + d 1 * x + (d 2 - N) / 2 * x ^ 2)
        = ((S x).re - (d 0 + d 1 * x + d 2 / 2 * x ^ 2 + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4))
          + d 3 / 6 * x ^ 3 + d 4 / 24 * x ^ 4 := by
      simp only [hφ]; ring
    rw [e]
    have a3 : |d 3 / 6 * x ^ 3| ≤ CM * N / R ^ 3 * |x| ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right c3 (by positivity)
    have a4 : |d 4 / 24 * x ^ 4| ≤ CM * N / R ^ 4 * |x| ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul c4 (pow_le_pow_of_le_one (abs_nonneg _) x1 (by norm_num)) (by positivity)
        (le_trans (by positivity) c4)
    have a5 : 2 * CM / R ^ 5 * N * |x| ^ 5 ≤ 2 * CM / R ^ 5 * N * |x| ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) x1 (by norm_num))
        (mul_nonneg hCb0 N0.le)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (t5.trans a5) a3)) a4).trans ?_)
    have e2 : 2 * CM / R ^ 5 * N * |x| ^ 3 + CM * N / R ^ 3 * |x| ^ 3 + CM * N / R ^ 4 * |x| ^ 3
        = (|x| * Cr) * (N * x ^ 2) := by
      rw [← sq_abs x, hCr]; ring
    rw [e2]
    have : |x| * Cr ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hx hCr0.le).trans hcCr
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
  have hup : ∀ x : ℝ, |x| ≤ c0 → φ0 x ≤ d 0 + d 1 * x - N * x ^ 2 / 2 := by
    intro x hx
    have h1 := (abs_le.1 (hrest x hx)).2
    have h2 := (abs_le.1 b2').2
    have := mul_le_mul_of_nonneg_right (show d 2 ≤ -(3 * N / 4) by linarith only [h2]) (sq_nonneg x)
    have : 0 ≤ (N : ℝ) * x ^ 2 := by positivity
    linarith
  have hlo : ∀ x : ℝ, |x| ≤ c0 → d 0 + d 1 * x - 3 / 2 * N * x ^ 2 ≤ φ0 x := by
    intro x hx
    have h1 := (abs_le.1 (hrest x hx)).1
    have h2 := (abs_le.1 b2').1
    have := mul_le_mul_of_nonneg_right (show -(5 * N / 4) ≤ d 2 by linarith only [h2]) (sq_nonneg x)
    have : 0 ≤ (N : ℝ) * x ^ 2 := by positivity
    linarith
  have hSx : ∀ x : ℝ, |x| ≤ c0 → (Strunc L G j a x).re = (S x).re := by
    intro x hx
    have hx' : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    rw [hS, Strunc_eq_Sr h hx']
  refine ⟨d 0, d 1, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine b1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE1
    have h1 : 1 / (j : ℝ) ≤ N / j := div_le_div_of_nonneg_right (by linarith) j0.le
    linarith
  · refine hcont.congr fun x hx => ?_
    simp only [hφ]
    rw [hSx x (abs_le.2 hx)]
  · rw [hSx x hx]
    exact hlo x hx
  · rw [hSx x hx]
    exact hup x hx

end

end BoundedDegree.Local.Core
