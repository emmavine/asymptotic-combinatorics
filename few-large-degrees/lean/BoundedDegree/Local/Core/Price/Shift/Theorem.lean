module

public import BoundedDegree.Local.Core.Price.Shift.Main

@[expose] public section

/-!
# `ShiftCore`, from the second half of `CoefCore`
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open BoundedDegree.Local.Core.Price
open BoundedDegree.Local.Boundary (GC)
open Finset Complex MeasureTheory Filter Matrix
open scoped Real Topology Classical

noncomputable section

/-- The numerical conditions for `T = Tc j^τ`, `u = uc j^(-σ)`. -/
structure Num (Δ N j K : ℕ) (T u : ℝ) : Prop where
  TR : T * R0 Δ ^ 2 ≤ j
  s1 : T * cW Δ * (j:ℝ) ^ (-rho0) ≤ 1 / 2
  s4 : 2 * T * cW Δ * (j:ℝ) ^ (-rho0) ≤ 1 / 4
  K : (N:ℝ) * (T * cW Δ * (j:ℝ) ^ (-rho0)) ^ K ≤ 1
  δk : 2 * T * (j:ℝ) ^ (-rho0) ≤ cK Δ / 4
  δu : 9 * (2 * T * (j:ℝ) ^ (-rho0)) ≤ u ^ 2
  β : j * (3 * (T * R0 Δ ^ 2 / j) ^ 2 * (u ^ 6)⁻¹) ≤ 1

lemma ev_num (Δ K : ℕ) (Tc τ uc σ : ℝ) (Tc0 : 0 ≤ Tc) (uc0 : 0 < uc) (e1 : τ - rho0 < 0)
    (e2 : 201 + (τ - rho0) * K < 0) (e3 : τ - 1 < 0) (e4 : τ - rho0 + 2 * σ < 0)
    (e5 : 2 * τ + 6 * σ - 1 < 0) :
    ∀ᶠ j : ℕ in atTop, ∀ N, bN N ≤ j →
      Num Δ N j K (Tc * (j:ℝ) ^ τ) (uc * (j:ℝ) ^ (-σ)) := by
  have κ0 := cK0 Δ
  filter_upwards [eventually_ge_atTop (2 ^ 200),
    ev_neg (Tc * R0 Δ ^ 2) e3 one_pos,
    ev_neg (Tc * cW Δ) e1 (show (0:ℝ) < 1 / 2 by norm_num),
    ev_neg (2 * Tc * cW Δ) e1 (show (0:ℝ) < 1 / 4 by norm_num),
    ev_neg ((Tc * cW Δ) ^ K) e2 one_pos,
    ev_neg (2 * Tc) e1 (show (0:ℝ) < cK Δ / 4 by positivity),
    ev_neg (18 * Tc / uc ^ 2) e4 one_pos,
    ev_neg (3 * Tc ^ 2 * R0 Δ ^ 4 / uc ^ 6) e5 one_pos] with j jb h1 h2 h3 h4 h5 h6 h7 N hN
  have jb' : (2:ℝ) ^ 200 ≤ j := by exact_mod_cast jb
  have J0 : (0:ℝ) < j := lt_of_lt_of_le (by positivity) jb'
  have m : (j:ℝ) ^ τ * (j:ℝ) ^ (-rho0) = (j:ℝ) ^ (τ - rho0) := by
    rw [← Real.rpow_add J0, ← sub_eq_add_neg]
  have pn : ∀ (e : ℝ) (n : ℕ), ((j:ℝ) ^ e) ^ n = (j:ℝ) ^ (e * n) := fun e n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul J0.le]
  have W0 : 0 ≤ cW Δ := zero_le_one.trans (cW1 Δ)
  have e1' : Tc * (j:ℝ) ^ τ * cW Δ * (j:ℝ) ^ (-rho0) = Tc * cW Δ * (j:ℝ) ^ (τ - rho0) := by
    rw [← m]; ring
  have e2' : 2 * (Tc * (j:ℝ) ^ τ) * (j:ℝ) ^ (-rho0) = 2 * Tc * (j:ℝ) ^ (τ - rho0) := by
    rw [← m]; ring
  refine { TR := ?_, s1 := by rw [e1']; exact h2, s4 := ?_, K := ?_, δk := by rw [e2']; exact h5,
           δu := ?_, β := ?_ }
  · have e : Tc * (j:ℝ) ^ τ * R0 Δ ^ 2 = Tc * R0 Δ ^ 2 * (j:ℝ) ^ (τ - 1) * j := by
      rw [Real.rpow_sub_one J0.ne']
      field_simp
    rw [e]
    exact (mul_le_mul_of_nonneg_right h1 J0.le).trans_eq (one_mul _)
  · have e : 2 * (Tc * (j:ℝ) ^ τ) * cW Δ * (j:ℝ) ^ (-rho0) = 2 * Tc * cW Δ * (j:ℝ) ^ (τ - rho0) := by
      rw [← m]; ring
    rw [e]; exact h3
  · rw [e1', mul_pow, pn]
    have Nj := Polymers.N_le jb' hN
    have a : 0 ≤ (Tc * cW Δ) ^ K * (j:ℝ) ^ ((τ - rho0) * K) := by
      have := mul_nonneg Tc0 W0
      positivity
    refine (mul_le_mul_of_nonneg_right Nj a).trans (le_of_eq_of_le ?_ h4)
    rw [Real.rpow_add J0, show ((201:ℝ)) = ((201:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring
  · have u2 : (uc * (j:ℝ) ^ (-σ)) ^ 2 = uc ^ 2 * (j:ℝ) ^ (-(2 * σ)) := by
      rw [mul_pow, pn]; congr 2; push_cast; ring
    have sp : (j:ℝ) ^ (τ - rho0) = (j:ℝ) ^ (τ - rho0 + 2 * σ) * (j:ℝ) ^ (-(2 * σ)) := by
      rw [← Real.rpow_add J0]; congr 1; ring
    have p : (0:ℝ) < uc ^ 2 * (j:ℝ) ^ (-(2 * σ)) := by
      have := Real.rpow_pos_of_pos J0 (-(2 * σ)); positivity
    have e : 9 * (2 * (Tc * (j:ℝ) ^ τ) * (j:ℝ) ^ (-rho0))
        = 18 * Tc / uc ^ 2 * (j:ℝ) ^ (τ - rho0 + 2 * σ) * (uc ^ 2 * (j:ℝ) ^ (-(2 * σ))) := by
      rw [e2', sp]; field_simp; ring
    rw [u2, e]
    exact (mul_le_mul_of_nonneg_right h6 p.le).trans_eq (one_mul _)
  · have u6 : (uc * (j:ℝ) ^ (-σ)) ^ 6 = uc ^ 6 * ((j:ℝ) ^ (6 * σ))⁻¹ := by
      rw [mul_pow, pn, ← Real.rpow_neg J0.le]; congr 2; push_cast; ring
    have t2 : ((j:ℝ) ^ τ) ^ 2 = (j:ℝ) ^ (2 * τ) := by rw [pn]; congr 1; push_cast; ring
    have sp : (j:ℝ) ^ (2 * τ + 6 * σ - 1) = (j:ℝ) ^ (2 * τ) * (j:ℝ) ^ (6 * σ) / j := by
      rw [Real.rpow_sub_one J0.ne', Real.rpow_add J0]
    refine le_of_eq_of_le ?_ h7
    have q := Real.rpow_pos_of_pos J0 (6 * σ)
    rw [u6, sp, ← t2]
    field_simp

lemma ev_small (c σ ε : ℝ) (σ0 : 0 < σ) (ε0 : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ^ (-σ) ≤ ε := ev_neg c (by linarith) ε0

set_option maxHeartbeats 1000000 in
/-- **`ShiftCore` from `CoefCore`.** -/
theorem shiftCore_of (Δ : ℕ) (hCoef : ∀ L, CoefCore L Δ) : ShiftCore Δ := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 100 ≤ tau0 * (L + 1) := ⟨1000000000000000, by norm_num [tau0]⟩
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, 201 + (tau0 - rho0) * K < 0 ∧ tau0 * (K + 1) < 1 / 4000 :=
    ⟨500000, by norm_num [tau0, rho0], by norm_num [tau0]⟩
  obtain ⟨c3, c30, hCoef⟩ := hCoef L
  have t0 : (0:ℝ) < tau0 := by unfold tau0; positivity
  have r0 : (0:ℝ) < rho0 := by unfold rho0; positivity
  have tr : tau0 - rho0 < 0 := by unfold tau0 rho0; norm_num
  have K00 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have κ0 := cK0 Δ
  have M0 := cM0 Δ
  have W1 := cW1 Δ
  have WB0 : 0 < WB Δ := zero_lt_one.trans_le (WB1 Δ)
  set A : ℝ := cM Δ * Real.exp (1 / (2 * cK Δ)) with hA
  have A0' : 0 ≤ A := by positivity
  set q1 := qq Δ K 1 with hq1
  have q11 : 1 ≤ q1 := by
    have : 0 ≤ (K:ℝ) * (2 * 1 * cW Δ) ^ K := by
      have : 0 ≤ cW Δ := zero_le_one.trans W1
      positivity
    rw [hq1]; unfold qq
    linarith
  have q10 : 0 < q1 := zero_lt_one.trans_le q11
  set u1 : ℝ := min 1 (min (cK Δ / 4) (min (1 / (72 * Real.exp 4 * A + 1)) (1 / (WB Δ * q1 + 1))))
    with hu1
  have u10 : 0 < u1 := by
    rw [hu1]
    refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) ?_))
    have := mul_pos WB0 q10
    positivity
  have u11 : u1 ≤ 1 := min_le_left _ _
  have u1k : u1 ≤ cK Δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have uk : 4 * u1 ^ 2 ≤ cK Δ := by
    have : u1 ^ 2 ≤ u1 := by rw [sq]; exact mul_le_of_le_one_left u10.le u11
    linarith
  have um : 72 * Real.exp 4 * A * u1 ≤ 1 := by
    have h : u1 ≤ 1 / (72 * Real.exp 4 * A + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have uW : WB Δ * (q1 * u1) ≤ 1 := by
    have h : u1 ≤ 1 / (WB Δ * q1 + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have p : 0 < WB Δ * q1 := mul_pos WB0 q10
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have PS00 := PS0 Δ
  have E00 := E0_nonneg Δ
  refine ⟨u1 / (4 * q1), by positivity,
    min c3 (min (1 / (2 * (KZones.PS Δ * E0 Δ + 1))) 1), lt_min c30 (lt_min (by
      have := mul_nonneg PS00 E00; positivity) one_pos), fun c0 c00 hc => ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨h3, h4, h5⟩ := hc
  obtain ⟨CC, CC0, NC, hCoef⟩ := hCoef c0 c00 h3
  -- the conditions on `j`
  have e2' : 201 + ((0:ℝ) - rho0) * K < 0 := by
    have := mul_le_mul_of_nonneg_right (show (0:ℝ) - rho0 ≤ tau0 - rho0 by linarith) K00
    linarith
  have ev1 := ev_num Δ K 1 0 u1 0 zero_le_one u10 (by linarith) e2' (by norm_num) (by linarith)
    (by norm_num)
  have ev2 := ev_num Δ K 2 tau0 1 (1 / 4000) zero_le_two one_pos tr hK1
    (by unfold tau0; norm_num) (by unfold tau0 rho0; norm_num) (by unfold tau0; norm_num)
  have σ0 : (0:ℝ) < 1 / 4000 := by norm_num
  have ev3 := ev_small 1 (1 / 4000) (min 1 (cK Δ / 4)) σ0 (lt_min one_pos (by positivity))
  have ev4 := ev_small (72 * Real.exp 4 * A) (1 / 4000) 1 σ0 one_pos
  have ev5 : ∀ᶠ j : ℕ in atTop, WB Δ * ((K:ℝ) * (4 * cW Δ) ^ K + 2) * 4
      * (j:ℝ) ^ (tau0 * (K + 1) - 1 / 4000) ≤ 1 := ev_neg _ (by linarith) one_pos
  have ev6 : ∀ᶠ j : ℕ in atTop, 2 ≤ (j:ℝ) ^ tau0 :=
    ((tendsto_rpow_atTop t0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have ev7 : ∀ᶠ j : ℕ in atTop, 64 * (j:ℝ) ^ (2 * (1 / 4000) + 1 - tau0 * (L + 1)) ≤ 1 :=
    ev_neg _ (by linarith) one_pos
  have ev8 : ∀ᶠ j : ℕ in atTop, 2 * ((j:ℝ) ^ (1 - 6 * rho0)) ≤ j := by
    have ev := ev_le 2 (c := 6 * rho0) (ε := 1) (by positivity) one_pos
    refine (ev.and (eventually_ge_atTop 1)).mono fun j hj => ?_
    have j0 : (0:ℝ) < j := by exact_mod_cast hj.2
    have e : (j:ℝ) ^ (1 - 6 * rho0) = (j:ℝ) ^ (-(6 * rho0)) * j := by
      conv_rhs => arg 2; rw [← Real.rpow_one (j:ℝ)]
      rw [← Real.rpow_add j0]; congr 1; ring
    have := mul_le_mul_of_nonneg_right hj.1 j0.le
    rw [e]; linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and
    (ev7.and (ev8.and (eventually_ge_atTop (4 * Δ + 4))))))))))
  obtain ⟨NJ, hNJ⟩ := bN_large (J:ℝ)
  set E : ℝ := CC + 1 with hE
  have E0' : 0 ≤ E := by positivity
  set C1 : ℝ := cW Δ * (q1 ^ 2 + 1) + CL (cK Δ) u1 * q1 ^ 2 with hC1
  set C2 : ℝ := cW Δ * (q1 ^ 2 + 1) + 128 / u1 ^ 2 * q1 ^ 2 with hC2
  have CL0 : 0 ≤ CL (cK Δ) u1 := by
    have L0 : 0 ≤ Real.log (8 / u1 ^ 3) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have := pow_le_one₀ (n := 3) u10.le u11
      linarith
    unfold CL; positivity
  have C10 : 0 ≤ C1 := by
    have : 0 ≤ cW Δ := zero_le_one.trans W1
    positivity
  have C20 : 0 ≤ C2 := by
    have : 0 ≤ cW Δ := zero_le_one.trans W1
    positivity
  refine ⟨E + C1 + C2, by positivity, max NC NJ, fun N hN j a hr G hG S hcl d hd x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨hNC, hNJ'⟩ := hN
  have hbj := hr.1
  have Jj : J ≤ j := by exact_mod_cast hNJ N hNJ' j hbj
  obtain ⟨n1, n2, s3, s4, s5, s6, s7, s8, j4⟩ := hJ j Jj
  have num1 := n1 N hbj
  have num2 := n2 N hbj
  rw [Real.rpow_zero, neg_zero, Real.rpow_zero, mul_one, mul_one] at num1
  have ha1 := hr.2.2.1
  have haΔ := hr.2.2.2.1
  have N00 : 0 < N := by
    have := hr.2.1
    omega
  have J0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have base : Price.Base Δ G S j a :=
    { a1 := ha1
      aΔ := haΔ
      aj := by omega
      Δj := by omega
      reg := (mem_filter.1 hG).2
      r2 := fun v hv => by
        have h1 := hcl.deg v hv
        have : (2:ℝ) * rdeg G S v ≤ j := by linarith
        exact_mod_cast this }
  have x1 : |x| ≤ 1 := hx.trans h5
  have hxs : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2 := by
    have q := mul_nonneg PS00 E00
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (KZones.PS Δ * E0 Δ + 1))).1 (hx.trans h4)
    have := abs_nonneg x
    nlinarith
  have set1 : Set0 Δ N j a K 1 u1 G S x d :=
    { b := base, x1 := x1, hx := hxs, hd := hd, N0 := N00, norm := hcl.norm, T1 := le_rfl
      TR := num1.TR, s1 := num1.s1, s4 := num1.s4, K := num1.K, u0 := u10, u1 := u11, uk := uk
      um := um, δk := num1.δk, δu := num1.δu, β := num1.β }
  set r : ℝ := (j:ℝ) ^ tau0 with hrr
  set u2 : ℝ := 1 * (j:ℝ) ^ (-(1 / 4000 : ℝ)) with hu2
  have u20 : 0 < u2 := by rw [hu2, one_mul]; exact Real.rpow_pos_of_pos J0 _
  have u21 : u2 ≤ 1 := s3.trans (min_le_left _ _)
  have u2k : u2 ≤ cK Δ / 4 := s3.trans (min_le_right _ _)
  have set2 : Set0 Δ N j a K (2 * r) u2 G S x d :=
    { b := base, x1 := x1, hx := hxs, hd := hd, N0 := N00, norm := hcl.norm, T1 := by linarith
      TR := num2.TR, s1 := num2.s1, s4 := num2.s4, K := num2.K, u0 := u20, u1 := u21
      uk := by
        have : u2 ^ 2 ≤ u2 := by rw [sq]; exact mul_le_of_le_one_left u20.le u21
        linarith
      um := by
        change 72 * Real.exp 4 * A * u2 ≤ 1
        rw [hu2, one_mul]; exact s4
      δk := num2.δk, δu := num2.δu, β := num2.β }
  have q2 : qq Δ K (2 * r) ≤ ((K:ℝ) * (4 * cW Δ) ^ K + 2) * 4 * (j:ℝ) ^ (tau0 * (K + 1)) := by
    have rK : (j:ℝ) ^ (tau0 * (K + 1)) = r ^ K * r := by
      rw [← pow_succ, hrr, ← Real.rpow_natCast, ← Real.rpow_mul J0.le]
      push_cast; rfl
    have r1 : 1 ≤ r ^ K := one_le_pow₀ (by linarith)
    have cW0 : 0 ≤ cW Δ := zero_le_one.trans W1
    have e : (2 * (2 * r) * cW Δ) ^ K = (4 * cW Δ) ^ K * r ^ K := by
      rw [← mul_pow]; congr 1; ring
    unfold qq
    rw [e, rK]
    have : (K:ℝ) * ((4 * cW Δ) ^ K * r ^ K) + 2 ≤ ((K:ℝ) * (4 * cW Δ) ^ K + 2) * r ^ K := by
      have := mul_le_mul_of_nonneg_left r1 (zero_le_two (α := ℝ))
      rw [add_mul, mul_assoc]
      linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * (2 * r) by linarith)
    refine this.trans (le_of_eq (by ring))
  have W2 : WB Δ * (qq Δ K (2 * r) * u2) ≤ 1 := by
    have e : (j:ℝ) ^ (tau0 * (K + 1) - 1 / 4000) = (j:ℝ) ^ (tau0 * (K + 1)) * u2 := by
      rw [hu2, one_mul, ← Real.rpow_add J0, ← sub_eq_add_neg]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q2 u20.le) WB0.le
    refine h1.trans (le_of_eq_of_le ?_ s5)
    rw [e]; ring
  have W11 : WB Δ * (qq Δ K 1 * u1) ≤ 1 := uW
  -- the gradient at `h = 0`, `t = 1`
  have n1' : ‖(1:ℂ)‖ ≤ (1:ℝ) := by rw [norm_one]
  have grad : ∀ w, ‖Gu G S j a x d 1 w‖ ≤ E / j := by
    intro w
    set F : ℂ → ℂ := fun t => H1 G S j a x d t w / Hc G S j a x d t 0 with hF
    have nz : ∀ t : ℂ, ‖t‖ ≤ 2 * r → Hc G S j a x d t 0 ≠ 0 := fun t ht => (basics set2 ht W2).2.1
    have sub : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 (2 * r) :=
      Metric.closedBall_subset_ball (by linarith)
    have dcl : DiffContOnCl ℂ F (Metric.ball 0 r) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (by linarith : r ≠ 0)]
      refine ((diff_H1 set2 w).mono sub).div ((diff_H0 set2).mono sub) fun t ht => nz t ?_
      rw [mem_closedBall_zero_iff] at ht
      linarith
    have F0 : F 0 = 0 := by simp only [hF, H1_zero set2, zero_div]
    have bd : ∀ t ∈ Metric.sphere (0:ℂ) r, ‖F t‖ ≤ 32 / u2 ^ 2 := by
      intro t ht
      rw [mem_sphere_zero_iff_norm] at ht
      have ht' : ‖t‖ ≤ 2 * r := by linarith
      simp only [hF, H1_eq set2 ht' W2]
      exact Gu_le set2 ht' W2 w
    have ty := taylor0 L s6 dcl F0 bd (by positivity)
    have co : ∑ n ∈ range L, ‖iteratedDeriv (n + 1) F 0‖ / ((n + 1).factorial : ℝ) ≤ CC / j := by
      have h := (hCoef N hNC j a hr G hG S hcl x hx).2 d hd w
      have e : (fun t => deriv (fun s : ℂ => Hc G S j a x d t (Pi.single w s)) 0 / Hc G S j a x d t 0)
          =ᶠ[𝓝 0] F := by
        filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < 2 * r by linarith)] with t ht
        rw [mem_ball_zero_iff] at ht
        simp only [hF]
        rw [(deriv_Hc set2 ht.le w).deriv]
      refine le_of_eq_of_le (sum_congr rfl fun n _ => ?_) h
      rw [e.iteratedDeriv_eq]
    have tail : 2 * (32 / u2 ^ 2) * (r⁻¹) ^ (L + 1) ≤ 1 / j := by
      have uu : (u2 ^ 2)⁻¹ = (j:ℝ) ^ (2 * (1 / 4000) : ℝ) := by
        rw [hu2, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul J0.le, ← Real.rpow_neg J0.le]
        congr 1; push_cast; ring
      have rr : (r⁻¹) ^ (L + 1) = (j:ℝ) ^ (-(tau0 * (L + 1))) := by
        rw [inv_pow, hrr, ← Real.rpow_natCast, ← Real.rpow_mul J0.le, ← Real.rpow_neg J0.le]
        congr 1; push_cast; ring
      have sp : (j:ℝ) ^ (2 * (1 / 4000) + 1 - tau0 * (L + 1) : ℝ)
          = (j:ℝ) ^ (2 * (1 / 4000) : ℝ) * (j:ℝ) ^ (-(tau0 * (L + 1))) * j := by
        rw [show (2 * (1 / 4000) + 1 - tau0 * (L + 1) : ℝ)
            = 2 * (1 / 4000) + -(tau0 * (L + 1)) + 1 by ring,
          Real.rpow_add J0, Real.rpow_add J0, Real.rpow_one]
      rw [le_div_iff₀ J0, div_eq_mul_inv, uu, rr]
      rw [sp] at s7
      refine le_trans (le_of_eq (by ring)) s7
    have H : F 1 = Gu G S j a x d 1 w := by
      have h1 : ‖(1:ℂ)‖ ≤ 2 * r := by rw [norm_one]; linarith
      exact H1_eq set2 h1 W2 w
    rw [← H, hE, add_div]
    exact ty.trans (add_le_add co tail)
  have b := two_bounds set1 (t := 1) n1' W11 (E := E / j) grad (div_nonneg E0' J0.le)
  have S1 : 0 ≤ (∑ _v : Fin N, (0:ℝ)) := by simp
  have fin : ∀ (hh : Fin N → ℂ) (C' : ℝ), 0 ≤ C' → C' ≤ C1 + C2 →
      E / j * (∑ v, ‖hh v‖) + C' * ∑ v, ‖hh v‖ ^ 2
        ≤ (E + C1 + C2) * ((∑ v, ‖hh v‖) / j + ∑ v, ‖hh v‖ ^ 2) := by
    intro hh C' C'0 C'le
    have a1 : 0 ≤ (∑ v, ‖hh v‖) / j := div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) J0.le
    have a2 : 0 ≤ ∑ v, ‖hh v‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have e : E / j * (∑ v, ‖hh v‖) = E * ((∑ v, ‖hh v‖) / j) := by ring
    rw [e, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) a1)
      (mul_le_mul_of_nonneg_right (by linarith) a2)
  constructor
  · intro hh
    refine (b.1 hh).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact fin hh C1 C10 (by linarith)
  · intro hh hs
    refine (b.2 hh hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact fin hh C2 C20 (by linarith)

end

end BoundedDegree.Local.Core.Shift
