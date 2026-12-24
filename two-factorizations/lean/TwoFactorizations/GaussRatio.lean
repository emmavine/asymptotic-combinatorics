module

public import TwoFactorizations.GaussLaplace

/-!
# The Laplace estimate of `Ik`: the good balls, the errors, the ratio

Part 1 of `GaussIntegral`, in the regime `N = a^200`, `3 ≤ k ≤ 2a`, with the radius `ρ = a^(-80) = N^(-2/5)`.
-/

@[expose] public section

namespace TwoFactorizations.Gauss

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Nat

set_option maxRecDepth 20000

noncomputable section

variable {k N : ℕ} {a : ℝ}

/-! ## The sandwich -/

/-- Errors in the Laplace method. -/
def eta2 (N k : ℕ) (ρ : ℝ) : ℝ := etaE N (k * 2) (2 * ρ)
def tail2 (N k : ℕ) (ρ : ℝ) : ℝ :=
  Real.exp (-((N : ℝ) / 2 / 2 * hh (k * 2) * (2 * ρ) ^ 2)) * Real.sqrt 2 ^ (k * k)

lemma box1_bounds2 (hk : 3 ≤ k) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : 640 * ((k * 2 : ℕ) : ℝ) ^ 3 * (2 * ρ) ≤ 1) :
    Real.exp (-eta2 N k ρ) * ((1 - tail2 N k ρ) * G2 k (N / 2)) ≤ ∫ x in box1 k ρ, w2 N x ∧
      ∫ x in box1 k ρ, w2 N x ≤ Real.exp (eta2 N k ρ) * G2 k (N / 2) := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have c0 : (0 : ℝ) < N / 2 := by positivity
  set g : Mat k → ℝ := fun U => Real.exp (-(N / 2 : ℝ) * Q2 U) with hg
  have gi : Integrable g := integrable_Q2 hk c0
  have gi' : Integrable fun x : Mat k => g (x - 1) := gi.comp_sub_right 1
  have ms : MeasurableSet (box1 k ρ) :=
    (isOpen_lt (continuous_sq.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have ms' : MeasurableSet {U : Mat k | sq U < ρ ^ 2} :=
    (isOpen_lt continuous_sq continuous_const).measurableSet
  have shift : ∫ x in box1 k ρ, g (x - 1) = ∫ U in {U : Mat k | sq U < ρ ^ 2}, g U := by
    rw [← integral_indicator ms, ← integral_indicator ms',
      ← integral_sub_right_eq_self (μ := volume)
        (Set.indicator {U : Mat k | sq U < ρ ^ 2} g) (1 : Mat k)]
    rfl
  have pt : ∀ x ∈ box1 k ρ, Real.exp (-eta2 N k ρ) * g (x - 1) ≤ w2 N x ∧
      w2 N x ≤ Real.exp (eta2 N k ρ) * g (x - 1) := by
    intro x hx
    have hx' : sq (dbl x - 1) ≤ (2 * ρ) ^ 2 := by
      have h1 : sq (x - 1) < ρ ^ 2 := hx
      rw [← dbl_one, sq_dbl_sub]
      linarith
    obtain ⟨p, e⟩ := near_one (k := k * 2) (by omega) (by positivity) h hx'
    have F0 : (0 : ℝ) < (k * 2)! := by exact_mod_cast Nat.factorial_pos _
    have q0 := div_pos p F0
    have qq : Qf (dbl x - 1) = Q2 (x - 1) := rfl
    rw [qq] at e
    obtain ⟨A, hA⟩ : ∃ A, A = (sq (dbl x) - ((k * 2 : ℕ) : ℝ) ^ 2) / (2 * ((k * 2 : ℕ) : ℝ)) := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = Real.log (per (dbl x) / (k * 2)!) := ⟨_, rfl⟩
    rw [← hA, ← hL] at e
    have w : w2 N x = Real.exp (N * L + -(N : ℝ) * A) := by
      unfold w2 wt
      rw [Real.exp_add, Real.exp_nat_mul, hL, Real.exp_log q0, hA]
    have e1 := mul_le_mul_of_nonneg_left (abs_le.1 e).1 NR.le
    have e2 := mul_le_mul_of_nonneg_left (abs_le.1 e).2 NR.le
    rw [w, hg]
    unfold eta2 etaE
    constructor
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
  have split := integral_add_compl ms' gi
  have compl : {U : Mat k | sq U < ρ ^ 2}ᶜ = {U : Mat k | ρ ^ 2 ≤ sq U} := by
    ext U; simp
  have tl := tail_Q2 (k := k) hk (c := N / 2) (ρ := ρ) c0
  rw [compl, integral_Q2 hk] at split
  have inner_le : ∫ U in {U : Mat k | sq U < ρ ^ 2}, g U ≤ G2 k (N / 2) := by
    rw [← integral_Q2 hk]
    exact setIntegral_le_integral gi (Filter.Eventually.of_forall fun x => Real.exp_nonneg _)
  have inner_ge : (1 - tail2 N k ρ) * G2 k (N / 2) ≤ ∫ U in {U : Mat k | sq U < ρ ^ 2}, g U := by
    unfold tail2
    have : ∫ U in {U : Mat k | ρ ^ 2 ≤ sq U}, g U ≤
        Real.exp (-((N : ℝ) / 2 / 2 * hh (k * 2) * (2 * ρ) ^ 2)) * Real.sqrt 2 ^ (k * k) *
          G2 k (N / 2) := tl
    linarith
  have wi := integrable_w2 (k := k) hN0 (by omega)
  constructor
  · refine (mul_le_mul_of_nonneg_left (inner_ge.trans_eq shift.symm) (Real.exp_nonneg _)).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on (gi'.const_mul _).integrableOn wi.integrableOn ms
      fun x hx => (pt x hx).1
  · refine le_trans (setIntegral_mono_on wi.integrableOn (gi'.const_mul _).integrableOn ms
      fun x hx => (pt x hx).2) ?_
    rw [integral_const_mul, shift]
    exact mul_le_mul_of_nonneg_left inner_le (Real.exp_nonneg _)

lemma integral_goodSet2 {m : ℕ} (hN0 : 0 < N) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) :
    ∫ x in goodSet m ρ, w2 N x = 2 ^ (2 * m + 1) * ∫ x in box1 (m + 1) ρ, w2 N x := by
  have wi := integrable_w2 (N := N) (k := m + 1) hN0 (by omega)
  unfold goodSet
  rw [integral_biUnion_finset (good m) (fun σ _ => measurableSet_box ρ σ)
    (fun σ _ τ _ h => box_disjoint hρ1 hρ h) (fun σ _ => wi.integrableOn)]
  have : ∀ σ ∈ good m, ∫ x in box ρ σ, w2 N x = ∫ x in box1 (m + 1) ρ, w2 N x := by
    intro σ hσ
    obtain ⟨q, _, rfl⟩ := mem_image.1 hσ
    exact setIntegral_good2 hρ1 hρ _ _
  rw [sum_congr rfl this, sum_const, card_good, nsmul_eq_mul]
  push_cast
  ring

lemma not_goodSet {m : ℕ} {ρ : ℝ} {x : Mat (m + 1)} (hx : x ∉ goodSet m ρ) (e d : Fin (m + 1) → Bool) :
    x ∉ box ρ (pat e d) := by
  intro c
  refine hx (Set.mem_iUnion₂.2 ⟨pat e d, ?_, c⟩)
  refine mem_image.2 ⟨(fun i => e i == d 0, fun j => d j.succ == d 0), mem_univ _, ?_⟩
  have dd : ∀ j : Fin (m + 1), (Fin.cons true (fun j : Fin m => d j.succ == d 0) :
      Fin (m + 1) → Bool) j = (d j == d 0) := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · rw [Fin.cons_succ]
  funext ⟨i, j⟩
  simp only [pat, dd]
  cases e i <;> cases d j <;> cases d 0 <;> rfl

/-- Outside the good boxes the integral is small. -/
lemma integral_rest2 {m : ℕ} (hm : 2 ≤ m) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * (((m + 1) * 2 : ℕ) : ℝ) ^ 3 * (2 * ρ) ≤ 1) :
    |∫ x in (goodSet m ρ)ᶜ, w2 N x| ≤ restE N (m + 1) ρ := by
  have hk3 : 3 ≤ m + 1 := by omega
  rw [← integral_dom2 (k := m + 1) (N := N) (by omega) ρ]
  have wi := integrable_w2 (N := N) (k := m + 1) hN0 (by omega)
  have ri := integrable_dom2 (N := N) (k := m + 1) (by omega) ρ
  refine (abs_integral_le_integral_abs).trans (le_trans (setIntegral_mono_on wi.abs.integrableOn ri.integrableOn
    (measurableSet_goodSet m ρ).compl fun x hx => ?_)
    (setIntegral_le_integral ri (Filter.Eventually.of_forall fun x => dom2_nonneg ρ x)))
  exact abs_w2_le hk3 hN0 hρ h (not_goodSet hx)

/-- `∫ w2` against the Gaussian integral. -/
lemma J_bounds2 {m : ℕ} (hm : 2 ≤ m) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * (((m + 1) * 2 : ℕ) : ℝ) ^ 3 * (2 * ρ) ≤ 1) :
    2 ^ (2 * m + 1) * (Real.exp (-eta2 N (m + 1) ρ) *
        ((1 - tail2 N (m + 1) ρ) * G2 (m + 1) (N / 2))) - restE N (m + 1) ρ ≤ ∫ x : Mat (m + 1), w2 N x ∧
      ∫ x : Mat (m + 1), w2 N x ≤
        2 ^ (2 * m + 1) * (Real.exp (eta2 N (m + 1) ρ) * G2 (m + 1) (N / 2)) + restE N (m + 1) ρ := by
  have hk3 : 3 ≤ m + 1 := by omega
  have ρ1 : ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 640 * (((m + 1) * 2 : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (((m + 1) * 2 : ℕ) : ℝ) ^ 3 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ (m + 1) * 2))
      linarith
    have := (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ 2 * ρ) h1).trans h
    linarith
  have wi := integrable_w2 (N := N) (k := m + 1) hN0 (by omega)
  have s := integral_add_compl (measurableSet_goodSet m ρ) wi
  rw [integral_goodSet2 hN0 ρ1 hρ.le] at s
  obtain ⟨lo, hi⟩ := box1_bounds2 (k := m + 1) hk3 hN0 hρ.le h
  have r0 := abs_le.1 (integral_rest2 hm hN0 hρ h)
  have p : (0 : ℝ) ≤ 2 ^ (2 * m + 1) := by positivity
  have := mul_le_mul_of_nonneg_left lo p
  have := mul_le_mul_of_nonneg_left hi p
  constructor <;> linarith [r0.1, r0.2]

/-! ## The errors in the regime -/

lemma small2 (R : Regime N k a) : 640 * ((k * 2 : ℕ) : ℝ) ^ 3 * (2 * rho a) ≤ 1 := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  unfold rho
  rw [cast2, ← mul_assoc, ← div_eq_mul_inv, div_le_one (pow_pos a0 _)]
  have h1 : (k : ℝ) ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ (by positivity) R.ka 3
  have h2 : (81920 : ℝ) ≤ a ^ 77 :=
    le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg a0.le 3)
  rw [← pow_add] at h3
  calc 640 * ((k : ℝ) * 2) ^ 3 * 2 = 10240 * (k : ℝ) ^ 3 := by ring
    _ ≤ 10240 * (2 * a) ^ 3 := by linarith
    _ = 81920 * a ^ 3 := by ring
    _ ≤ a ^ (77 + 3) := h3

lemma eta2_le (R : Regime N k a) : eta2 N k (rho a) ≤ 20480 / a := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have s : Real.sqrt ((k * 2 : ℕ) : ℝ) ≤ k * 2 := by
    rw [cast2, Real.sqrt_le_left (by positivity)]; nlinarith
  have h1 : Real.sqrt ((k * 2 : ℕ) : ℝ) * (2 * rho a) ≤ 8 * a * rho a := by
    have := mul_le_mul_of_nonneg_right (s.trans (show (k : ℝ) * 2 ≤ 4 * a by linarith [R.ka]))
      (show (0:ℝ) ≤ 2 * rho a by linarith [R.rho0])
    linarith
  have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by linarith [R.rho0])) h1 3
  unfold eta2 etaE
  rw [R.eqN]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 40))
    (pow_nonneg a0.le _)).trans ?_
  have e : a ^ 200 * (40 * (8 * a * rho a) ^ 3) = 20480 / a ^ 37 := by
    unfold rho
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_left (by norm_num) a0 (le_self_pow₀ a1 (by norm_num))

lemma tail2_le (R : Regime N k a) : tail2 N k (rho a) ≤ Real.exp (-a) := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have s2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have main : a ^ 39 / 16 ≤ (N : ℝ) / 2 / 2 * hh (k * 2) * (2 * rho a) ^ 2 := by
    have h1 : 1 / (8 * a) ≤ hh (k * 2) := by
      refine le_trans ?_ (h2_ge R.k3)
      exact one_div_le_one_div_of_le (by positivity) (by linarith [R.ka])
    have e : a ^ 39 / 8 = a ^ 200 / 2 / 2 * (1 / (8 * a)) * (2 * rho a) ^ 2 := by
      unfold rho
      field_simp
    refine le_trans (show a ^ 39 / 16 ≤ a ^ 39 / 8 by linarith [pow_nonneg a0.le 39]) ?_
    rw [e, R.eqN]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (sq_nonneg _)
  have h39 : 80 * a ^ 2 ≤ a ^ 39 := by
    have h2 : (80 : ℝ) ≤ a ^ 37 :=
      le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
    rwa [← pow_add] at h3
  unfold tail2
  refine (mul_le_mul_of_nonneg_left (R.two_pow (Real.sqrt_nonneg _) s2)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : a ≤ a ^ 2 := le_self_pow₀ a1 (by norm_num)
  linarith

/-- The complement of the good boxes is negligible, even at the scale `exp (-2 a^20)`. -/
lemma restE_le (R : Regime N k a) : restE N k (rho a) ≤ Real.exp (-(2 * a ^ 20)) * G2 k (N / 2) := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have k0 : (0 : ℝ) < k := by positivity
  have NR : (0 : ℝ) < N := by rw [R.eqN]; positivity
  have π0 := Real.pi_pos
  have G := G2_ge R.k3 (N / 2)
  have G0 : 0 ≤ G2 k (N / 2) := by
    unfold G2
    exact mul_nonneg (inv_nonneg.2 (det_Tm2_pos R.k3).le) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (Real.pi / (N / 2)) := ⟨_, rfl⟩
  rw [← hs] at G
  have s0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by positivity)
  have e1 : Real.sqrt (2 * Real.pi * k) = Real.sqrt (k * N) * s := by
    rw [hs, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have b : Real.sqrt (k * N) ≤ Real.exp (203 * a) := by
    have h1 : (k : ℝ) * N ≤ a ^ 203 := by
      have h2 : (2 : ℝ) ≤ a ^ 2 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      rw [R.eqN]
      calc (k : ℝ) * a ^ 200 ≤ (2 * a) * a ^ 200 := mul_le_mul_of_nonneg_right R.ka (by positivity)
        _ = 2 * a ^ 201 := by ring
        _ ≤ a ^ 2 * a ^ 201 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = a ^ 203 := by ring
    have h3 : (1 : ℝ) ≤ k * N := by
      have : (1 : ℝ) ≤ N := by rw [R.eqN]; exact one_le_pow₀ a1
      nlinarith
    have h4 : Real.sqrt (k * N) ≤ k * N := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    refine h4.trans (h1.trans ?_)
    have : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    refine (pow_le_pow_left₀ a0.le this 203).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  have p : Real.sqrt (k * N) ^ (k * k) ≤ Real.exp (812 * a ^ 3) := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) b _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul R.ka R.ka (Nat.cast_nonneg k) (by positivity)
    have := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 203 * a by positivity)
    push_cast
    nlinarith
  have two := R.two_pow (b := 2) zero_le_two le_rfl
  have main : a ^ 39 / 1024 ≤ ((N : ℝ) - 1) * (rho a ^ 2 / (128 * k)) := by
    have h1 : a ^ 200 / 2 ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ a ^ 200 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      rw [R.eqN]; linarith
    have h2 : rho a ^ 2 / (512 * a) ≤ rho a ^ 2 / (128 * k) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [R.ka])
    have e : a ^ 39 / 1024 = a ^ 200 / 2 * (rho a ^ 2 / (512 * a)) := by
      unfold rho
      field_simp
      ring
    rw [e]
    exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have h39 : 2000000 * a ^ 20 ≤ a ^ 39 := by
    have h2 : (2000000 : ℝ) ≤ a ^ 19 := by
      have h3 : (100000 : ℝ) ^ 19 ≤ a ^ 19 := pow_le_pow_left₀ (by norm_num) R.big 19
      exact le_trans (by norm_num) h3
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg a0.le 20)
    rwa [← pow_add] at h3
  have h3 : a ^ 3 ≤ a ^ 20 := pow_le_pow_right₀ a1 (by norm_num)
  have h4 : a ≤ a ^ 20 := le_self_pow₀ a1 (by norm_num)
  have h5 : a ^ 2 ≤ a ^ 20 := pow_le_pow_right₀ a1 (by norm_num)
  unfold restE
  rw [e1, mul_pow]
  calc Real.exp (-((N : ℝ) - 1) * (rho a ^ 2 / (128 * k)) + k) * (Real.sqrt (k * N) ^ (k * k) * s ^ (k * k))
      ≤ Real.exp (-((N : ℝ) - 1) * (rho a ^ 2 / (128 * k)) + k) *
          (Real.exp (812 * a ^ 3) * (Real.exp (4 * a ^ 2) * G2 k (N / 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul p (G.trans (mul_le_mul_of_nonneg_right two G0))
          (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (-((N : ℝ) - 1) * (rho a ^ 2 / (128 * k)) + k + 812 * a ^ 3 + 4 * a ^ 2) * G2 k (N / 2) := by
        rw [Real.exp_add _ (4 * a ^ 2), Real.exp_add _ (812 * a ^ 3)]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) G0
        linarith [R.ka]

/-! ## The ratio -/

/-- The claimed equivalent of `I_k`. -/
def target2 (N k : ℕ) : ℝ :=
  (((2 * k).factorial : ℝ) / 2 ^ (2 * k)) ^ N * (2 * (N : ℝ) / (Real.exp 1 * k)) ^ (N * k) *
    (2 : ℝ) ^ ((k : ℝ) - 1 / 2) * ((2 * (k : ℝ) - 2) / (2 * k - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2))

lemma ratio_eq2 {m : ℕ} (hm : 2 ≤ m) (hN0 : 0 < N) :
    Ik N (m + 1) / target2 N (m + 1) =
      (∫ x : Mat (m + 1), w2 N x) / (2 ^ (2 * m + 1) * G2 (m + 1) (N / 2)) := by
  have hk3 : 3 ≤ m + 1 := by omega
  set k := m + 1 with hk
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have k0 : (0 : ℝ) < k := by positivity
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have mR : (k : ℝ) - 1 = m := by rw [hk]; push_cast; ring
  have π0 := Real.pi_pos
  have E := Ik_eq2 (k := k) hN0 (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 * (k : ℝ) - 2) / (2 * k - 1) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact div_pos (by linarith) (by linarith)
  have hr' : 4 * hh (k * 2) = 2 / k * r := by
    have k1 : (k : ℝ) * 2 - 1 ≠ 0 := by linarith
    have k2 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
    rw [hr]; unfold hh; rw [cast2]; field_simp; ring
  have F0 : (0 : ℝ) < ((k * 2)! : ℝ) / 4 ^ k := div_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  have p0 : ((2 * k).factorial : ℝ) / 2 ^ (2 * k) = ((k * 2)! : ℝ) / 4 ^ k := by
    rw [mul_comm 2 k, mul_comm k 2, pow_mul, mul_comm 2 k]; norm_num
  have p1 : (2 * (N : ℝ) / (Real.exp 1 * k)) ^ (N * k) =
      Real.sqrt (2 * N / k) ^ (k * (2 * N)) * Real.exp (-((N : ℝ) * k)) := by
    have e : 2 * (N : ℝ) / (Real.exp 1 * k) = Real.sqrt (2 * N / k) ^ 2 * Real.exp (-1) := by
      rw [Real.exp_neg, Real.sq_sqrt (by positivity)]; field_simp
    rw [e, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    congr 2
    · ring
    · push_cast; ring
  have p2 : (2 : ℝ) ^ ((k : ℝ) - 1 / 2) = Real.sqrt 2 ^ (2 * m + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [show (k : ℝ) = m + 1 by rw [← mR]; ring]
    push_cast; ring
  have p3 : r ^ (-(((k : ℝ) - 1) ^ 2 / 2)) = (Real.sqrt r ^ (m * m))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)), ← Real.rpow_mul r0.le, ← Real.rpow_neg r0.le, mR]
    congr 1
    push_cast; ring
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sqrt 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = Real.sqrt r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt N := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt Real.pi := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact Real.sqrt_pos.2 (by norm_num)
  have y0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 k0
  have z0 : 0 < z := by rw [hz]; exact Real.sqrt_pos.2 r0
  have u0 : 0 < u := by rw [hu]; exact Real.sqrt_pos.2 NR
  have v0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.2 π0
  have x2 : x * x = 2 := by rw [hx]; exact Real.mul_self_sqrt (by norm_num)
  have s1 : Real.sqrt (2 * N / k) = x * u / y := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hx, hu, hy]
  have s2 : Real.sqrt (2 * Real.pi) = x * v := by rw [Real.sqrt_mul (by norm_num), hx, hv]
  have s3 : Real.sqrt (4 / k) = x * x / y := by
    rw [Real.sqrt_div (by norm_num), hy, x2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s4 : Real.sqrt (4 * hh (k * 2)) = x / y * z := by
    rw [hr', Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), hx, hy, hz]
  have s5 : Real.sqrt (Real.pi / (N / 2)) = x * v / u := by
    rw [show Real.pi / ((N : ℝ) / 2) = 2 * Real.pi / N by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num), hx, hv, hu]
  have G : G2 k (N / 2) = ((x * x / y) ^ (2 * m + 1) * (x / y * z) ^ (m * m))⁻¹ * (x * v / u) ^ (k * k) := by
    unfold G2
    rw [det_Tm2 hk3, s3, s4, s5]
    have e1 : 2 * k - 1 = 2 * m + 1 := by omega
    have e2 : k - 1 = m := by omega
    rw [e1, e2]
  have kk : k * k = m * m + (2 * m + 1) := by rw [hk]; ring
  have two : (2 : ℝ) ^ (2 * m + 1) = (x * x) ^ (2 * m + 1) := by rw [x2]
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ x : Mat k, w2 N x := ⟨_, rfl⟩
  rw [← hJ] at E ⊢
  rw [s2, pow_add, s1] at E
  obtain ⟨P, hP⟩ : ∃ P, P = (x * u / y) ^ (k * (2 * N)) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (((k * 2)! : ℝ) / 4 ^ k) ^ N := ⟨_, rfl⟩
  have Φ0 : 0 < Φ := by rw [hΦ]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-((N : ℝ) * k)) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  rw [← hP, ← hΦ, ← hX] at E
  have I : Ik N k = P * (x * u / y) ^ (k * k) * X * Φ * J / (x * v) ^ (k * k) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact E
  unfold target2
  rw [p0, p1, p2, ← hr, p3, G, two, I, s1, ← hP, ← hΦ, ← hX, ← hx, ← hz, kk]
  simp only [div_pow, mul_pow, pow_add]
  field_simp

end

end TwoFactorizations.Gauss
