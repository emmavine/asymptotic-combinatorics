module

public import BoundedDegree.Local.Core.Price.Plan
public import BoundedDegree.Local.Core.Price.Log.Base
public import BoundedDegree.Local.Core.Price.Log.LinAlg

@[expose] public section

/-!
# `logCore : LogCore Δ`
-/

namespace BoundedDegree.Local.Core.PLog

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree BoundedDegree.Local Filter Matrix
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds mem_E' P1 C1 K0 C2 C3 kap P1_pos C1_ge K0_ge C2_nonneg C3_pos kap_pos FF FF_eq FF_int norm_FF_le prod_Bv_le Bv Bv_nonneg Mf Mf_le Mf_meas represent base_le single_le Dt small_wz
open BoundedDegree.Local.Boundary (GC)
open BoundedDegree.Local.Core.Poly (BC ic bbC muuC BC_spec BC_abs_row)
open BoundedDegree.Local.Core.Price
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a Δ : ℕ} {x : ℝ}

lemma kap_pos' (Δ : ℕ) : 0 < kap Δ := by unfold kap; positivity

/-! ## The site measures -/

section
variable (b : Price.Base Δ G S j a) (x1 : |x| ≤ 1) (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2)
  {d : Fin N → ℝ → ℂ} (hd : Fam G S j a d)

lemma site_norm (v : Fin N) (φ : ℝ) (b : Price.Base Δ G S j a) (x1 : |x| ≤ 1)
    (hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2) (hd : Fam G S j a d) :
    ‖Price.site S j a x d v φ‖ ≤ P1 Δ / (2 * π) := by
  have P1' := KZones.one_le_PS Δ
  have P0 : 0 ≤ KZones.PS Δ := le_trans zero_le_one P1'
  have h1 := b.dnorm hd v φ
  have h2 : ‖cexp (x * obs S j a v φ)‖ ≤ Real.exp (R0 Δ) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul x1 (b.ole v φ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h3 := b.psi_ge x1 hx hd v
  unfold Price.site P1
  rw [norm_div, norm_mul, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h3)]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  have c : 0 ≤ KZones.PS Δ / (2 * π) * Real.exp (R0 Δ) := by positivity
  have := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 2 * KZones.PS Δ * Real.exp (R0 Δ) / (2 * π) by positivity)
  refine le_trans (le_of_eq ?_) this
  ring

include b x1 hx hd

lemma site_cont (v : Fin N) : Continuous (Price.site S j a x d v) := by
  unfold Price.site
  exact ((b.dcont hd v).mul ((continuous_const.mul (b.ocont v)).cexp)).div_const _

lemma site_one (v : Fin N) : ∫ φ, Price.site S j a x d v φ ∂arc = 1 := by
  unfold Price.site
  rw [integral_div]
  exact div_self (b.psi_ne x1 hx hd v)

lemma mV_le (v : Fin N) : ‖mV S j a x d v‖ ≤ P1 Δ * R0 Δ := by
  have P0 := (P1_pos Δ).le
  refine (b.bnd x1 _ (P1 Δ / (2 * π) * R0 Δ) fun φ => ?_).trans (le_of_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul (site_norm v φ b x1 hx hd) (b.ole v φ) (norm_nonneg _)
      (div_nonneg P0 (by positivity))
  · have := Real.pi_ne_zero
    field_simp

def siteS (v : Fin N) : Site Δ where
  ρ := Price.site S j a x d v
  η φ := obs S j a v φ - mV S j a x d v
  cρ := site_cont b x1 hx hd v
  cη := (b.ocont v).sub continuous_const
  ρle φ := site_norm v φ b x1 hx hd
  ηle φ := by
    refine (norm_sub_le _ _).trans ?_
    have := b.ole v φ
    have := mV_le b x1 hx hd v
    unfold C1; linarith
  one := site_one b x1 hx hd v
  mean := by
    have c := site_cont b x1 hx hd v
    have i1 := b.int (fun φ => Price.site S j a x d v φ * obs S j a v φ) (c.mul (b.ocont v))
    have i2 := b.int (fun φ => Price.site S j a x d v φ * mV S j a x d v) (c.mul continuous_const)
    simp only [mul_sub]
    rw [integral_sub i1 i2, integral_mul_const, site_one b x1 hx hd v, one_mul]
    exact sub_self _

end

/-! ## Large `j` -/

structure Lrg (Δ K : ℕ) (ε : ℝ) (j : ℕ) : Prop where
  big : (2:ℝ) ^ 200 ≤ j
  four : 4 * Δ + 1 ≤ j
  r2 : 2 * (j:ℝ) ^ (-(6 * rho0)) ≤ 1
  kap : 4 * (j:ℝ) ^ (-(rho0 - tau0)) ≤ PLog.kap Δ / 8
  du : 18 * (j:ℝ) ^ (-(rho0 - tau0 - 1 / 2000)) ≤ 1
  c2 : 4 * C2 Δ * (j:ℝ) ^ (-(1 / 2000 : ℝ)) ≤ 1
  TR : 2 * R0 Δ ^ 2 * (j:ℝ) ^ (-(1 - tau0)) ≤ 1
  jβ : 12 * R0 Δ ^ 4 * (j:ℝ) ^ (-(1 - 2 * tau0 - 3 / 2000)) ≤ 1
  th : 2 * K0 Δ * (j:ℝ) ^ (-(rho0 / 2 - tau0)) ≤ 1
  th2 : (j:ℝ) ^ (-(rho0 / 2)) ≤ 1 / 2
  qu : (K:ℝ) * (4 * K0 Δ) ^ (K + 1) * (j:ℝ) ^ (-(1 / 4000 - tau0 * (K + 1))) ≤ ε / 2
  u : (j:ℝ) ^ (-(1 / 4000 : ℝ)) ≤ ε / 2

lemma lrg (Δ K : ℕ) (hK : tau0 * (K + 1) < 1 / 4000) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, Lrg Δ K ε j := by
  have k0 := kap_pos' Δ
  have e1 : ∀ᶠ j : ℕ in atTop, (2:ℝ) ^ 200 ≤ j := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e2 : ∀ᶠ j : ℕ in atTop, 4 * Δ + 1 ≤ j := eventually_ge_atTop _
  have er := ev_le 2 (c := 6 * rho0) (ε := 1) (by norm_num [rho0]) one_pos
  have e3 := ev_le 4 (c := rho0 - tau0) (ε := kap Δ / 8) (by norm_num [rho0, tau0]) (by positivity)
  have e4 := ev_le 18 (c := rho0 - tau0 - 1 / 2000) (ε := 1) (by norm_num [rho0, tau0]) one_pos
  have e5 := ev_le (4 * C2 Δ) (c := 1 / 2000) (ε := 1) (by norm_num) one_pos
  have e6 := ev_le (2 * R0 Δ ^ 2) (c := 1 - tau0) (ε := 1) (by norm_num [tau0]) one_pos
  have e7 := ev_le (12 * R0 Δ ^ 4) (c := 1 - 2 * tau0 - 3 / 2000) (ε := 1) (by norm_num [tau0]) one_pos
  have e8 := ev_le (2 * K0 Δ) (c := rho0 / 2 - tau0) (ε := 1) (by norm_num [rho0, tau0]) one_pos
  have e9 := ev_le 1 (c := rho0 / 2) (ε := 1 / 2) (by norm_num [rho0]) (by norm_num)
  have e10 := ev_le ((K:ℝ) * (4 * K0 Δ) ^ (K + 1)) (c := 1 / 4000 - tau0 * (K + 1)) (ε := ε / 2)
    (by linarith) (by positivity)
  have e11 := ev_le 1 (c := 1 / 4000) (ε := ε / 2) (by norm_num) (by positivity)
  filter_upwards [e1, e2, er, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    with j h1 h2 hr h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [one_mul] at h9 h11
  exact ⟨h1, h2, hr, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## The theorem -/

set_option maxHeartbeats 2000000 in
theorem logCore (Δ : ℕ) : LogCore Δ := by
  have P1' := KZones.one_le_PS Δ
  have P0 : 0 ≤ KZones.PS Δ := le_trans zero_le_one P1'
  have E00 := E0_nonneg Δ
  set e1 : ℝ := 1 / (2 * (KZones.PS Δ * E0 Δ + 1)) with he1
  have e10 : 0 < e1 := by have := mul_nonneg P0 E00; positivity
  refine ⟨min e1 1, lt_min e10 one_pos, fun c0 _ hc => ?_⟩
  simp only [le_min_iff] at hc
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 500000 := ⟨_, rfl⟩
  have hτK : tau0 * (K + 1) < 1 / 4000 := by rw [hK]; norm_num [tau0]
  set C4 : ℝ := 4 * Real.exp 1 * C3 Δ with hC4
  have C30 := C3_pos Δ
  have C40 : 0 ≤ C4 := by positivity
  set M : ℝ := 10 * (4 * C4 * Real.exp 3 + 2 * C4 + 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) + 1) with hM
  have M0 : 0 < M := by positivity
  have K01 := K0_ge Δ
  have K00 : 0 ≤ K0 Δ := by linarith
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 (lrg Δ K hτK (ε := 1 / M) (by positivity))
  obtain ⟨N0, hN0⟩ := bN_large J0
  refine ⟨3, N0, fun N hN j a hR G hG S hcl d fam x hx => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hR
  have L := hJ0 j (by exact_mod_cast hN0 N hN j hbj)
  have hreg : IsRegular G j := (mem_filter.1 hG).2
  have j4 := L.four
  have aj : 4 * a ≤ j := by omega
  have hj : 0 < j := by omega
  have J0' : (0:ℝ) < j := by exact_mod_cast hj
  have J1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hN1 : 0 < N := by
    have : j ≤ N := le_trans hjN (Nat.sub_le _ _)
    omega
  have base : Price.Base Δ G S j a :=
    { a1 := ha1
      aΔ := haΔ
      aj := aj
      Δj := by omega
      reg := hreg
      r2 := fun v hv => by
        have h1 := hcl.deg v hv
        have e : (j:ℝ) ^ (1 - 6 * rho0) = (j:ℝ) ^ (-(6 * rho0)) * j := by
          conv_rhs => arg 2; rw [← Real.rpow_one (j:ℝ)]
          rw [← Real.rpow_add J0']; congr 1; ring
        have := mul_le_mul_of_nonneg_right L.r2 J0'.le
        have : (2:ℝ) * rdeg G S v ≤ j := by rw [e] at h1; linarith
        exact_mod_cast this }
  have x1 : |x| ≤ 1 := hx.trans hc.2
  have hxs : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2 := by
    have q := mul_nonneg P0 E00
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (KZones.PS Δ * E0 Δ + 1))).1 (hx.trans hc.1)
    have := abs_nonneg x
    nlinarith
  obtain ⟨cψ, cψ0, hψ⟩ := norm_psi_sub_one_le Δ
  have h0 : Loc0 Δ j a 0 :=
    { a1 := ha1
      aΔ := haΔ
      aj := aj
      x1 := by simp
      ψ := hψ j a ha1 haΔ aj ((0:ℝ) : ℂ) (by simpa using cψ0.le) }
  obtain ⟨σ, hσρ, hση⟩ : ∃ σ : Fin N → Site Δ, (∀ v, (σ v).ρ = Price.site S j a x d v)
      ∧ ∀ v, (σ v).η = fun φ => obs S j a v φ - mV S j a x d v :=
    ⟨fun v => siteS base x1 hxs fam v, fun _ => rfl, fun _ => rfl⟩
  set J : ℝ := (j:ℝ) with hJ
  have tp : 0 ≤ tau0 := by norm_num [tau0]
  set r : ℝ := J ^ tau0 with hr
  have r1 : 1 ≤ r := Real.one_le_rpow J1 tp
  set T : ℝ := 2 * r with hT
  have T1 : 1 ≤ T := by linarith
  have T0 : 0 ≤ T := by linarith
  set δ : ℝ := 4 * J ^ (-(rho0 - tau0)) with hδ
  have δ0 : 0 < δ := by have := Real.rpow_pos_of_pos J0' (-(rho0 - tau0)); positivity
  have δk : δ ≤ kap Δ / 8 := L.kap
  have δk' : δ ≤ kap Δ := by have := kap_pos' Δ; linarith
  set ρb : ℝ := J ^ (-rho0) with hρb
  have ρb0 : 0 ≤ ρb := Real.rpow_nonneg J0'.le _
  have δT : 2 * T * ρb = δ := by
    have e : J ^ (-(rho0 - tau0)) = r * J ^ (-rho0) := by
      rw [hr, ← Real.rpow_add J0']; congr 1; ring
    rw [hδ, hT, hρb, e]; ring
  set u : ℝ := J ^ (-(1 / 4000 : ℝ)) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos J0' _
  have u1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos J1 (by norm_num)
  have upow : ∀ n : ℕ, u ^ n = J ^ (-(1 / 4000 : ℝ) * n) := fun n => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]
  have u2 : u ^ 2 = J ^ (-(1 / 2000 : ℝ)) := by rw [upow]; norm_num
  have hu2 : 4 * C2 Δ * u ^ 2 ≤ 1 := by rw [u2]; exact L.c2
  have δu : 9 * δ ≤ 2 * u ^ 2 := by
    have e : J ^ (-(rho0 - tau0)) = J ^ (-(rho0 - tau0 - 1 / 2000)) * u ^ 2 := by
      rw [u2, ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.du (sq_nonneg u)
    rw [hδ, e]
    linarith
  have hTR : T * R0 Δ ^ 2 ≤ J := by
    have e : r = J ^ (-(1 - tau0)) * J := by
      conv_rhs => arg 2; rw [← Real.rpow_one J]
      rw [hr, ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.TR J0'.le
    rw [hT, e]
    linarith
  set β : ℝ := 3 * (T * R0 Δ ^ 2 / J) ^ 2 * (u ^ 6)⁻¹ with hβ
  have β0 : 0 ≤ β := by positivity
  have jβ : J * β ≤ 1 := by
    have e : J * β = 12 * R0 Δ ^ 4 * J ^ (-(1 - 2 * tau0 - 3 / 2000)) := by
      have u6 : (u ^ 6)⁻¹ = J ^ (3 / 2000 : ℝ) := by
        rw [upow, ← Real.rpow_neg J0'.le]; norm_num
      have r2 : r ^ 2 = J ^ (2 * tau0) := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]; congr 1; push_cast; ring
      have e2 : J ^ (-(1 - 2 * tau0 - 3 / 2000)) = J ^ (2 * tau0) * J ^ (3 / 2000 : ℝ) * J⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
      have J0'' := J0'.ne'
      rw [hβ, u6, e2, ← r2, hT]
      field_simp
      ring
    rw [e]; exact L.jβ
  set θ : ℝ := T * K0 Δ * ρb with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θρ : θ ≤ J ^ (-(rho0 / 2)) := by
    have e : r * J ^ (-rho0) = J ^ (-(rho0 / 2 - tau0)) * J ^ (-(rho0 / 2)) := by
      rw [hr, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.th (Real.rpow_nonneg J0'.le (-(rho0 / 2)))
    have e' : θ = 2 * K0 Δ * (r * J ^ (-rho0)) := by rw [hθ, hT, hρb]; ring
    rw [e', e]
    linarith
  have θ2 : θ ≤ 1 / 2 := θρ.trans L.th2
  have k1 : kap Δ ≤ 1 := by
    unfold kap
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (K0 Δ)]
  have δ1 : δ ≤ 1 := by linarith
  have NθK : (N:ℝ) * θ ^ K ≤ 1 := by
    have m1 : 201 ≤ 250 := by norm_num
    have m2 : rho0 / 2 * (K:ℝ) = ((250:ℕ) : ℝ) := by rw [hK]; norm_num [rho0]
    have := tail_le (δ := 1) J1 (N_le L.big hbj) m1 m2 θ0 θρ zero_le_one le_rfl
    simpa using this
  -- the matrices
  set B : Matrix (Fin N) (Fin N) ℂ := (BC G S j).map (algebraMap ℝ ℂ) with hB
  set V : Fin N → ℂ := fun v => (σ v).V with hV
  have Bsym : ∀ u v, B u v = B v u := fun u v => by
    have h := (BoundedDegree.Local.Core.Poly.BC_herm G S j).apply v u
    rw [star_trivial] at h
    simp only [hB, Matrix.map_apply, h]
  have Bop : OpM ρb B := by
    have h := op_spec (bbC G S j) (fun k => (muuC G S j k : ℂ)) (δ := ρb) fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact BoundedDegree.Local.Core.Poly.muuC_le hcl.norm k
    have e : (fun u v => B u v) = specMat (bbC G S j) (fun k => (muuC G S j k : ℂ)) := by
      funext u v
      simp only [hB, Matrix.map_apply, specMat]
      rw [BC_spec]
      simp
    unfold OpM
    rw [e]
    exact h
  have R : Res B V ρb (K0 Δ) T :=
    { b0 := ρb0, K1 := K01, T1 := T1, th := θ2, sym := Bsym, op := Bop
      d := fun v => (σ v).VV_le }
  have Brow : RowM 2 B := fun u => by
    have h := BC_abs_row S hreg hj hN1 u
    simpa only [hB, Matrix.map_apply, norm_algebraMap', Real.norm_eq_abs] using h
  have nb : ∀ t ∈ Metric.ball (0:ℂ) T, ‖t‖ ≤ T := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right] at ht; exact ht.le
  have opS : ∀ t : ℂ, ‖t‖ ≤ T → Op δ fun u v => Sg B V t u v := fun t ht => by
    have := R.opSg ht
    rwa [δT] at this
  -- partition functions
  set Zt : ℂ → Finset (Fin N) → ℂ := fun t A =>
    ∫ y : Fin N → ℝ × ℝ, (∏ v, (σ v).ρ (y v).1)
      * cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, Sg B V t u v * (σ u).zet (y u).1 (y u).2 * (σ v).zet (y v).1 (y v).2)
      * ∏ e ∈ (GC G S).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ A), (1 + Rf (GC G S) j a t e fun v => (y v).1)
      ∂(Measure.pi fun _ => arc.prod γ) with hZt
  have Zeq : ∀ (t : ℂ) (ht : ‖t‖ ≤ T) (A : Finset (Fin N)),
      (Dt (GC G S) j a h0 σ t T ht hTR).Z (fun u v => Sg B V t u v) A = Zt t A := by
    intro t ht A
    unfold Sys.Z Sys.T
    simp only [hZt]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Sys.f, PLog.Dt, Sys.E, Pi.zero_apply, pow_zero, prod_const_one, mul_one, prod_empty, Pi.one_apply,
      Complex.ofReal_one, one_mul]
    congr!
  have Zzero : ∀ A, Zt 0 A = 1 := by
    intro A
    have s0 : ∀ u v, Sg B V 0 u v = 0 := fun u v => by simp [Sg]
    have r0 : ∀ e φ, Rf (GC G S) j a 0 e φ = 0 := fun e φ => by
      unfold Rf yy
      split_ifs <;> simp
    simp only [hZt, s0, r0, zero_mul, sum_const_zero, mul_zero, Complex.exp_zero, mul_one, add_zero,
      prod_const_one]
    rw [integral_fintype_prod_eq_prod (fun v (s : ℝ × ℝ) => (σ v).ρ s.1) (μ := fun _ => arc.prod γ)]
    exact prod_eq_one fun v _ => (σ v).one_prod
  have Z0 : ∀ t : ℂ, ‖t‖ ≤ T → Zt t ∅ = 1 := by
    intro t ht
    simp only [hZt, sum_empty, mul_zero, Complex.exp_zero, mul_one]
    have E0' : (GC G S).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ (∅ : Finset (Fin N))) = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      have c := (mem_filter.1 he).2
      induction e using Sym2.ind with
      | _ p q => exact Finset.notMem_empty p (c p (Sym2.mem_mk_left _ _))
    simp only [E0', prod_empty, mul_one]
    rw [integral_fintype_prod_eq_prod (fun v (s : ℝ × ℝ) => (σ v).ρ s.1) (μ := fun _ => arc.prod γ)]
    exact prod_eq_one fun v _ => (σ v).one_prod
  have dS : ∀ u v, DifferentiableOn ℂ (fun t => Sg B V t u v) (Metric.ball 0 T) := R.diff
  have dR : ∀ (e : Sym2 (Fin N)) (φ : Fin N → ℝ), Differentiable ℂ fun t => Rf (GC G S) j a t e φ := by
    intro e φ
    unfold Rf yy
    split_ifs
    · fun_prop
    · exact differentiable_const _
  have dZ : ∀ A, DifferentiableOn ℂ (fun t => Zt t A) (Metric.ball 0 T) := by
    intro A
    set g : Fin N → ℝ × ℝ → ℝ := fun v s => ‖(σ v).ρ s.1‖ * Real.exp (kap Δ * ‖(σ v).zet s.1 s.2‖ ^ 2) with hg
    have gint : Integrable (fun y : Fin N → ℝ × ℝ => ∏ v, g v (y v)) (Measure.pi fun _ => arc.prod γ) := by
      have : IsFiniteMeasure arc := by unfold arc; infer_instance
      exact Integrable.fintype_prod (ι := Fin N) (μ := fun _ => arc.prod γ) (f := g) fun v => (σ v).int_dom
    set α : ℝ := 3 * (T * R0 Δ ^ 2 / j) ^ 2 with hα
    set c : ℝ := (∏ v ∈ A, (((0 : Fin N → ℕ) v).factorial * Real.exp (1 / (2 * kap Δ)) : ℝ))
      * α ^ (∅ : Finset (Sym2 (Fin N))).card
      * (1 + α) ^ ((GC G S).edgeFinset.filter fun e => ∀ w ∈ e, w ∈ A).card with hc'
    refine differentiableOn_integral _ (fun y => c * ∏ v, g v (y v)) (gint.const_mul _)
      (fun t ht => ?_) (fun y => ?_) (fun t ht y => ?_)
    · have m1 : ∀ v, Measurable fun y : Fin N → ℝ × ℝ => (σ v).ρ (y v).1 := fun v =>
        Measurable.comp (g := (σ v).ρ) (σ v).cρ.measurable (measurable_fst.comp (measurable_pi_apply v))
      have m2 : ∀ v, Measurable fun y : Fin N → ℝ × ℝ => (σ v).zet (y v).1 (y v).2 := fun v =>
        Measurable.comp (g := fun s : ℝ × ℝ => (σ v).zet s.1 s.2) (σ v).cont_zet.measurable
          (measurable_pi_apply v)
      have m3 : ∀ e, Measurable fun y : Fin N → ℝ × ℝ => Rf (GC G S) j a t e fun v => (y v).1 := fun e =>
        Measurable.comp (g := Rf (GC G S) j a t e) (meas_Rf (GC G S) j a h0 t e).measurable
          (measurable_pi_iff.2 fun v => measurable_fst.comp (measurable_pi_apply v))
      refine Measurable.aestronglyMeasurable (Measurable.mul (Measurable.mul
        (Finset.measurable_prod _ fun v _ => m1 v) (Complex.measurable_exp.comp (measurable_const.mul
          (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ =>
            (measurable_const.mul (m2 u)).mul (m2 v)))))
        (Finset.measurable_prod _ fun e _ => measurable_const.add (m3 e)))
    · refine ((DifferentiableOn.const_mul (DifferentiableOn.cexp (DifferentiableOn.const_mul
        (DifferentiableOn.fun_sum fun u _ => DifferentiableOn.fun_sum fun v _ =>
          ((dS u v).mul_const _).mul_const _) _)) _).mul ?_)
      exact DifferentiableOn.fun_finsetProd fun e _ =>
        ((dR e _).differentiableOn).const_add _
    · have h := Sys.norm_f_le' (Dt (GC G S) j a h0 σ t T (nb t ht) hTR) δ0.le δk' A 0 ∅
        (fun u v => Sg B V t u v) 1 (opS t (nb t ht)) (fun _ => ⟨zero_le_one, le_rfl⟩) y
      simp only [Sys.f, Sys.Cst, Sys.dom, Sys.E, PLog.Dt, Pi.zero_apply, pow_zero, prod_const_one,
        mul_one, prod_empty, Pi.one_apply, Complex.ofReal_one, one_mul] at h
      simp only [hc', hg, hα, Pi.zero_apply]
      convert h using 0
      congr!
  -- the determinant and the square root
  set Lf : ℂ → ℂ := fun t => Lg B V t with hLf
  have Z_univ : ∀ t : ℂ, ‖t‖ < T → Hc G S j a x d t 0 = cexp (-(Lf t) / 2) * Zt t univ := by
    intro t htT
    have ht : ‖t‖ ≤ T := htT.le
    set Ef : ℂ → (Fin N → ℝ) → ℂ := fun z φ =>
      ∫ g : Fin N → ℝ, cexp ((1 / 2) * ∑ u, ∑ v, Sg B V z u v * ((σ u).zet (φ u) (g u))
        * ((σ v).zet (φ v) (g v))) ∂(Measure.pi fun _ => γ) with hEf
    have key : ∀ φ : Fin N → ℝ, Ef t φ
        = cexp (Lf t / 2 + t / 2 * ∑ u, ∑ v, B u v * (σ u).η (φ u) * (σ v).η (φ v)) := by
      intro φ
      set η : Fin N → ℂ := fun v => (σ v).η (φ v) with hη
      set q : ℂ := ∑ u, ∑ v, B u v * η u * η v with hq
      set rf : ℂ → ℂ := fun z => Ef z φ * cexp (-(Lf z / 2 + z / 2 * q)) with hrf
      have sq : ∀ z : ℂ, ‖z‖ ≤ T → Ef z φ ^ 2 = cexp (Lf z + z * q) := by
        intro z hz
        have op8 : Op (1 / 8) fun u v => (σ u).sig * Sg B V z u v * (σ v).sig := by
          have h1 := opM_mul (mul_nonneg K00 δ0.le) K00
            (opM_mul K00 δ0.le (opM_diag K00 fun v => (σ v).sig_le)
              (show OpM δ (Sg B V z) from opS z hz))
            (opM_diag K00 fun v => (σ v).sig_le)
          have e : (fun u v => (diagonal (fun v => (σ v).sig) * Sg B V z
                * diagonal (fun v => (σ v).sig)) u v)
              = fun u v => (σ u).sig * Sg B V z u v * (σ v).sig := by
            funext u v
            rw [mul_diagonal, diagonal_mul]
          unfold OpM at h1
          rw [e] at h1
          refine op_mono (mul_nonneg (mul_nonneg K00 δ0.le) K00) ?_ h1
          have k2 : K0 Δ ^ 2 * kap Δ ≤ 1 := by
            unfold kap
            rw [mul_one_div, div_le_one (by positivity)]
            nlinarith [sq_nonneg (K0 Δ)]
          have := mul_le_mul_of_nonneg_left δk (sq_nonneg (K0 Δ))
          nlinarith
        have h := R.gauss_sq hz (fun v => (σ v).sig) η (fun v => (σ v).sig_sq) op8
        have e : Ef z φ = ∫ g : Fin N → ℝ, cexp ((1 / 2) * ∑ u, ∑ v, Sg B V z u v
            * (η u + I * (σ u).sig * g u) * (η v + I * (σ v).sig * g v)) ∂(Measure.pi fun _ => γ) := rfl
        rw [e, h, ← R.exp_Lg hz, ← Complex.exp_add]
      have r2 : ∀ z : ℂ, ‖z‖ ≤ T → rf z ^ 2 = 1 := by
        intro z hz
        simp only [hrf]
        rw [mul_pow, sq z hz, ← Complex.exp_nat_mul, ← Complex.exp_add]
        refine Eq.trans (congrArg cexp ?_) Complex.exp_zero
        push_cast; ring
      have dE : DifferentiableOn ℂ (fun z => Ef z φ) (Metric.ball 0 T) := by
        set cc : ℝ := δ * C1 Δ ^ 2 with hcc
        set dom : (Fin N → ℝ) → ℝ := fun g => ∏ v, Real.exp (cc + g v ^ 2 / 4) with hdom
        have idom : Integrable dom (Measure.pi fun _ => γ) := by
          have h1 : Integrable (fun y : ℝ => Real.exp (cc + y ^ 2 / 4)) γ := by
            have h := (int_exp_sq (c := 1 / 4) le_rfl).1.const_mul (Real.exp cc)
            refine h.congr (Eventually.of_forall fun y => ?_)
            simp only
            rw [← Real.exp_add]; congr 1; ring
          exact Integrable.fintype_prod (μ := fun _ : Fin N => γ)
            (f := fun _ (y : ℝ) => Real.exp (cc + y ^ 2 / 4)) fun _ => h1
        have cz : ∀ v, Continuous fun g : Fin N → ℝ => (σ v).zet (φ v) (g v) := fun v =>
          Continuous.comp (g := fun s : ℝ × ℝ => (σ v).zet s.1 s.2) (σ v).cont_zet
            (continuous_const.prodMk (continuous_apply v))
        refine differentiableOn_integral _ dom idom (fun z _ => ?_) (fun g => ?_) (fun z hz g => ?_)
        · refine Continuous.aestronglyMeasurable (Complex.continuous_exp.comp (continuous_const.mul ?_))
          exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
            (continuous_const.mul (cz u)).mul (cz v)
        · exact DifferentiableOn.cexp (DifferentiableOn.const_mul
            (DifferentiableOn.fun_sum fun u _ => DifferentiableOn.fun_sum fun v _ =>
              ((dS u v).mul_const _).mul_const _) _)
        · refine (Complex.norm_exp_le_exp_norm _).trans ?_
          rw [hdom]
          simp only
          rw [← Real.exp_sum]
          refine Real.exp_le_exp.2 ?_
          have h := quad_le δ0.le (opS z (nb z hz)) univ fun v => (σ v).zet (φ v) (g v)
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
          refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
          rw [← mul_assoc, mul_sum]
          refine sum_le_sum fun v _ => ?_
          have z1 := (σ v).zet_le (φ v) (g v)
          have z2 := pow_le_pow_left₀ (norm_nonneg _) z1 2
          have z3 : ‖(σ v).zet (φ v) (g v)‖ ^ 2 ≤ 2 * C1 Δ ^ 2 + 2 * K0 Δ ^ 2 * g v ^ 2 := by
            nlinarith [sq_nonneg (C1 Δ - K0 Δ * |g v|), sq_abs (g v)]
          have k8 : δ * K0 Δ ^ 2 ≤ 1 / 4 := by
            have k2 : K0 Δ ^ 2 * kap Δ ≤ 1 := by
              unfold kap
              rw [mul_one_div, div_le_one (by positivity)]
              nlinarith [sq_nonneg (K0 Δ)]
            have := mul_le_mul_of_nonneg_left δk (sq_nonneg (K0 Δ))
            nlinarith
          have a1 := mul_le_mul_of_nonneg_left z3 (show 0 ≤ 1 / 2 * δ by positivity)
          have a2 := mul_le_mul_of_nonneg_right k8 (sq_nonneg (g v))
          rw [hcc]
          linarith
      have crf : ContinuousOn rf (Metric.ball 0 T) := by
        refine dE.continuousOn.mul (ContinuousOn.cexp (ContinuousOn.neg (ContinuousOn.add ?_ ?_)))
        · exact (R.diff_Lg.continuousOn).div_const _
        · exact ((continuousOn_id.div_const _).mul continuousOn_const)
      have rf0 : rf 0 = 1 := by
        have s0 : ∀ u v, Sg B V 0 u v = 0 := fun u v => by simp [Sg]
        have L0 : Lf 0 = 0 := by simp [hLf, Lg]
        have : IsProbabilityMeasure (Measure.pi fun _ : Fin N => γ) := by
          unfold γ; infer_instance
        simp only [hrf, hEf, s0, L0, zero_mul, sum_const_zero, mul_zero, Complex.exp_zero, zero_div,
          add_zero, neg_zero, mul_one, integral_const, probReal_univ, one_smul]
      have one : rf t = 1 := by
        have conn : IsPreconnected (Metric.ball (0:ℂ) T) := (convex_ball _ _).isPreconnected
        have mt : t ∈ Metric.ball (0:ℂ) T := by rw [Metric.mem_ball, dist_zero_right]; exact htT
        have m0 : (0:ℂ) ∈ Metric.ball (0:ℂ) T := Metric.mem_ball_self (by linarith)
        rcases conn.eq_one_or_eq_neg_one_of_sq_eq crf (fun z hz => r2 z (nb z hz)) with h | h
        · exact h mt
        · have := h m0
          rw [rf0] at this
          norm_num at this
      have : Ef t φ = cexp (Lf t / 2 + t / 2 * q) := by
        have h := congrArg (fun w => w * cexp (Lf t / 2 + t / 2 * q)) one
        simp only [hrf, one_mul] at h
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h
        exact h
      exact this
    -- Fubini
    set D := Dt (GC G S) j a h0 σ t T ht hTR with hD
    set Sm : Fin N → Fin N → ℂ := fun u v => Sg B V t u v with hSm
    have eE : D.E univ = (GC G S).edgeFinset := by
      ext e
      rw [mem_E']
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => mem_univ _⟩⟩
    have integ := D.integrable_f δ0.le δk' univ 0 ∅ (opS t ht) (θ := 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have mp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => arc) (fun _ => γ)).symm
    have i2 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        D.f univ 0 Sm 1 ∅ (fun v => (p.1 v, p.2 v)))
        ((Measure.pi fun _ => arc).prod (Measure.pi fun _ => γ)) :=
      (mp.integrable_comp_of_integrable integ)
    have e1 : ∫ s, D.f univ 0 Sm 1 ∅ s ∂(Measure.pi fun _ => D.μ)
        = ∫ p : (Fin N → ℝ) × (Fin N → ℝ), D.f univ 0 Sm 1 ∅ (fun v => (p.1 v, p.2 v))
          ∂((Measure.pi fun _ => arc).prod (Measure.pi fun _ => γ)) :=
      (mp.integral_comp' (D.f univ 0 Sm 1 ∅)).symm
    rw [← Zeq t ht]
    unfold Sys.Z Sys.T Hc
    rw [← hD, ← hSm, e1, integral_prod _ i2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    set c : ℂ := (∏ v, (σ v).ρ (φ v)) * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ) with hc
    have ef : ∀ g : Fin N → ℝ, D.f univ 0 Sm 1 ∅ (fun v => (φ v, g v))
        = c * cexp ((1 / 2) * ∑ u, ∑ v, Sg B V t u v * ((σ u).zet (φ u) (g u))
            * ((σ v).zet (φ v) (g v))) := by
      intro g
      have : D.f univ 0 Sm 1 ∅ (fun v => (φ v, g v))
          = (∏ v, (σ v).ρ (φ v)) * (∏ v : Fin N, (σ v).zet (φ v) (g v) ^ (0:ℕ))
            * cexp ((1 / 2) * ∑ u, ∑ v, Sm u v * (σ u).zet (φ u) (g u) * (σ v).zet (φ v) (g v))
            * (∏ e ∈ (∅ : Finset (Sym2 (Fin N))), Rf (GC G S) j a t e φ)
            * ∏ e ∈ D.E univ, (1 + ((1:ℝ) : ℂ) * Rf (GC G S) j a t e φ) := rfl
      rw [this, eE]
      simp only [pow_zero, prod_const_one, mul_one, prod_empty, Complex.ofReal_one, one_mul, hc, hSm]
      ring
    simp only [ef]
    have eq2 : ∫ g : Fin N → ℝ, c * cexp ((1 / 2) * ∑ u, ∑ v, Sg B V t u v * ((σ u).zet (φ u) (g u))
          * ((σ v).zet (φ v) (g v))) ∂(Measure.pi fun _ => γ) = c * Ef t φ := integral_const_mul _ _
    rw [eq2, key φ, hc]
    have eB : ∑ u, ∑ v, (BC G S j u v : ℂ) * (obs S j a u (φ u) - mV S j a x d u)
          * (obs S j a v (φ v) - mV S j a x d v)
        = ∑ u, ∑ v, B u v * (σ u).η (φ u) * (σ v).η (φ v) := by
      simp only [hση]; rfl
    have eρ : ∏ v, Price.site S j a x d v (φ v) = ∏ v, (σ v).ρ (φ v) := by simp only [hσρ]
    rw [eB, eρ]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    have c1 : cexp (-(Lf t) / 2) * cexp (Lf t / 2) = 1 := by
      rw [← Complex.exp_add, show -(Lf t) / 2 + Lf t / 2 = 0 by ring, Complex.exp_zero]
    rw [Complex.exp_add]
    linear_combination (-((∏ v, (σ v).ρ (φ v))
      * cexp (t / 2 * ∑ u, ∑ v, B u v * (σ u).η (φ u) * (σ v).η (φ v))
      * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ))) * c1
  -- the gas
  have sub : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 T := Metric.closedBall_subset_ball (by linarith)
  have r0 : r ≠ 0 := by linarith
  have dcl : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 T) → DiffContOnCl ℂ f (Metric.ball 0 r) := by
    intro f hf
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ r0]
    exact hf.mono sub
  set g : ℂ → ℂ := fun t => -(Lf t) / 2 with hg
  set w : ℂ → Finset (Fin N) → ℂ := fun t C => wz (Zt t) C with hw
  have dg : DifferentiableOn ℂ g (Metric.ball 0 T) := R.diff_Lg.fun_neg.div_const _
  have g0 : g 0 = 0 := by simp [hg, hLf, Lg]
  have dw : ∀ C, DifferentiableOn ℂ (fun t => w t C) (Metric.ball 0 T) := fun C => wz_diff Zt dZ C
  have w0 : ∀ C : Finset (Fin N), C.Nonempty → w 0 C = 0 := fun C _ => wz_zero _ Zzero C
  have main : ∀ t : ℂ, ‖t‖ < T → Small (w t) univ ∧ ‖g t‖ ≤ (N:ℝ)
      ∧ Hc G S j a x d t 0 = cexp (g t) * gas (w t) univ := by
    intro t htT'
    have htT : ‖t‖ ≤ T := htT'.le
    refine ⟨?_, ?_, ?_⟩
    · set D := Dt (GC G S) j a h0 σ t T htT hTR with hD
      have loc : Loc D := fun e y z hyz =>
        Rf_dep (GC G S) j a t e _ _ fun v hv => by rw [hyz v hv]
      have gdeg : ∀ v, (GC G S).degree v ≤ j := by
        intro v
        have d : G.degree v = j := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hreg v
        refine le_trans (card_le_card fun w hw => ?_) d.le
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw.1
      set q : ℝ := (K:ℝ) * (4 * K0 Δ) ^ (K + 1) * J ^ (tau0 * (K + 1)) + 1 with hq
      have q0 : 0 ≤ q := by have := Real.rpow_nonneg J0'.le (tau0 * (K + 1)); positivity
      have row : ∀ y, ∑ v, ‖Sg B V t y v‖ ≤ q := by
        intro y
        refine (R.row htT Brow K y).trans ?_
        rw [Fintype.card_fin, δT, ← hθ]
        refine add_le_add (le_of_eq ?_) ?_
        · have e : 2 * T * K0 Δ = 4 * K0 Δ * r := by rw [hT]; ring
          have rK : r ^ (K + 1) = J ^ (tau0 * (K + 1)) := by
            rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]; push_cast; ring_nf
          rw [e, mul_pow, rK, mul_assoc]
        · rw [← mul_assoc]
          exact (mul_le_mul NθK δ1 δ0.le zero_le_one).trans_eq (one_mul _)
      set Φ : ℕ → ℝ := fun n => C4 * n.factorial * u ^ (3 - n) with hΦ
      have Φ0' : ∀ n, 0 ≤ Φ n := fun n => by simp only [hΦ]; positivity
      have Φ00 : Φ 0 = C4 * u ^ 3 := by simp [hΦ]
      have Φ11 : Φ 1 = C4 * u ^ 2 := by simp [hΦ]
      have uM : u ≤ 1 / M := by
        have a2 : u ≤ 1 / M / 2 := L.u
        have : (0:ℝ) ≤ 1 / M := by positivity
        linarith
      have qu : q * u ≤ 1 / M := by
        have e : J ^ (tau0 * (K + 1)) * u = J ^ (-(1 / 4000 - tau0 * (K + 1))) := by
          rw [hu, ← Real.rpow_add J0']; congr 1; ring
        have e' : q * u = (K:ℝ) * (4 * K0 Δ) ^ (K + 1) * J ^ (-(1 / 4000 - tau0 * (K + 1))) + u := by
          rw [hq, ← e]; ring
        rw [e']
        have a1 := L.qu
        have a2 : u ≤ 1 / M / 2 := L.u
        linarith
      have qu0 : 0 ≤ q * u := mul_nonneg q0 u0.le
      have u3 : u ^ 3 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
      have bnd : ∀ c : ℝ, 0 ≤ c → 10 * c ≤ M → c * (1 / M) ≤ 1 / 10 := by
        intro c _ hc'
        rw [mul_one_div, div_le_iff₀ M0]
        linarith
      have P1' : 0 ≤ 4 * C4 * Real.exp 3 := by positivity
      have P2' : 0 ≤ 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
      have hb : Bounds D (fun u v => Sg B V t u v) δ Φ u⁻¹ q β j := by
        refine { Φ0 := Φ0', a0 := inv_nonneg.2 u0.le, q0 := q0, β0 := β0, step := ?_, row := row,
                 deg := ?_, base := ?_, small := ?_ }
        · intro n
          have key : u ^ (3 - (n + 1)) ≤ u⁻¹ * u ^ (3 - n) := by
            rw [inv_mul_eq_div, le_div_iff₀ u0, ← pow_succ]
            exact pow_le_pow_of_le_one u0.le u1 (by omega)
          have := mul_le_mul_of_nonneg_left key
            (show 0 ≤ C4 * ((n:ℝ) + 1) * n.factorial by positivity)
          simp only [hΦ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          linarith
        · intro y
          show (univ.filter fun v => (GC G S).Adj y v).card ≤ j
          refine le_trans (le_of_eq ?_) (gdeg y)
          rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
        · intro X n Q θ' H lam hv hi
          exact base_le σ h0 htT hTR δ0 δk u0 u1 hu2 δu gdeg jβ X n hv.n0 Q hv.sym hv.op θ' hv.th H hv.hH hi
        · have e1 : 2 * q * u⁻¹ * Φ 1 * Real.exp 3 = 2 * C4 * Real.exp 3 * (q * u) := by
            rw [Φ11]
            have := u0.ne'
            field_simp
          have e2 : 2 * (j:ℝ) * β * Φ 0 * Real.exp 1 = 2 * C4 * Real.exp 1 * ((J * β) * u ^ 3) := by
            rw [Φ00, ← hJ]; ring
          rw [e1, e2]
          have a1 := mul_le_mul_of_nonneg_left qu (show 0 ≤ 2 * C4 * Real.exp 3 by positivity)
          have a2 : (J * β) * u ^ 3 ≤ 1 / M := by
            have := mul_le_mul jβ (u3.trans uM) (by positivity) zero_le_one
            rwa [one_mul] at this
          have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * C4 * Real.exp 1 by positivity)
          have e13 : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
          have a4 := mul_le_mul_of_nonneg_left e13 (show 0 ≤ 2 * C4 by positivity)
          have := bnd (2 * C4 * Real.exp 3 + 2 * C4 * Real.exp 1) (by positivity) (by rw [hM]; linarith)
          rw [add_mul] at this
          linarith
      refine small_wz D loc δ0.le δk' (fun y z => R.Sg_sym htT y z) (opS t htT)
        (fun A => Zt t A) (fun A => Zeq t htT A) (Z0 t htT) hb (fun y => ?_) ?_
      · refine (single_le σ h0 htT hTR δ0 δk u0 u1 hu2 δu _ (fun y z => R.Sg_sym htT y z)
          (opS t htT) y).trans ?_
        rw [Φ00, hC4]
        have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have := mul_le_mul_of_nonneg_right this (mul_nonneg C30.le (pow_nonneg u0.le 3))
        linarith
      · have e1 : q * u⁻¹ * Φ 1 * Φ 0 * Real.exp 4 = C4 ^ 2 * Real.exp 4 * ((q * u) * u ^ 3) := by
          rw [Φ11, Φ00]
          have := u0.ne'
          field_simp
        have e2 : (j:ℝ) * β * Φ 0 ^ 2 * Real.exp 2 = C4 ^ 2 * Real.exp 2 * ((J * β) * u ^ 6) := by
          rw [Φ00, ← hJ]; ring
        rw [e1, e2, Φ00]
        have q1 : q * u ≤ 1 := qu.trans (by
          rw [div_le_one M0, hM]; linarith)
        have a1 : (q * u) * u ^ 3 ≤ u := by
          have := mul_le_mul q1 u3 (by positivity) zero_le_one
          rwa [one_mul] at this
        have a2 : (J * β) * u ^ 6 ≤ u := by
          have := mul_le_mul jβ (pow_le_of_le_one u0.le u1 (show 6 ≠ 0 by norm_num)) (by positivity)
            zero_le_one
          rwa [one_mul] at this
        have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ C4 ^ 2 * Real.exp 4 by positivity)
        have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ C4 ^ 2 * Real.exp 2 by positivity)
        have b3 := mul_le_mul_of_nonneg_left u3 (show 0 ≤ 2 * C4 by positivity)
        have c0' : 0 ≤ 2 * C4 + 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
        have b4 := mul_le_mul_of_nonneg_left uM c0'
        have := bnd _ c0' (by rw [hM]; linarith)
        linarith
    · have h := R.norm_Lg htT
      rw [Fintype.card_fin] at h
      rw [hg]
      simp only [norm_div, norm_neg, show ‖(2:ℂ)‖ = 2 by norm_num]
      have := Nat.cast_nonneg (α := ℝ) N
      simp only [hLf]
      linarith
    · rw [gas_wz _ (Z0 t htT)]
      exact Z_univ t htT'
  set l := (univ : Finset (Fin N)).toList with hl
  have hln : l.Nodup := nodup_toList _
  have hlf : l.toFinset = univ := toList_toFinset _
  have hll : l.length = N := by rw [hl, length_toList, card_univ, Fintype.card_fin]
  have nbs : ∀ t ∈ Metric.closedBall (0 : ℂ) r, ‖t‖ < T := fun t ht => by
    have := sub ht
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hsmall : ∀ t ∈ Metric.closedBall (0 : ℂ) r, Small (w t) univ :=
    fun t ht => (main t (nbs t ht)).1
  have hsmall' : ∀ t ∈ Metric.ball (0 : ℂ) r, Small (w t) univ :=
    fun t ht => hsmall t (Metric.ball_subset_closedBall ht)
  set F : ℂ → ℂ := fun t => g t + logGas (w t) l with hF
  have gd := dcl g dg
  have wd := fun C => dcl _ (dw C)
  have hFd : DiffContOnCl ℂ F (Metric.ball 0 r) := by
    refine ⟨gd.differentiableOn.add
      (differentiableOn_logGas (fun C => (wd C).differentiableOn) hsmall' l hln hlf.subset), ?_⟩
    rw [closure_ball _ r0]
    have hcont : ∀ {f : ℂ → ℂ}, DiffContOnCl ℂ f (Metric.ball 0 r) →
        ContinuousOn f (Metric.closedBall 0 r) := fun hf => by
      have := hf.continuousOn
      rwa [closure_ball _ r0] at this
    exact (hcont gd).add (continuousOn_logGas (fun C => hcont (wd C)) hsmall l hln hlf.subset)
  have hF0 : F 0 = 0 := by rw [hF]; simp [g0, logGas_eq_zero w0]
  refine ⟨F, hFd, hF0, fun t ht => ?_⟩
  obtain ⟨hs, hgt, hWt⟩ := main t (nbs t ht)
  obtain ⟨e1, e2⟩ := logGas_spec hs l hln hlf.subset
  refine ⟨?_, ?_⟩
  · rw [hWt, hF]
    simp only
    rw [Complex.exp_add, e1, hlf]
  · rw [hll] at e2
    refine (norm_add_le _ _).trans ?_
    have := Nat.cast_nonneg (α := ℝ) N
    linarith

end

end BoundedDegree.Local.Core.PLog
