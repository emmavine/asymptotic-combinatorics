module

public import LatinSeq.Gauss.Representation

@[expose] public section

/-!
# Scaling, and the bound for a set of pairs of families

`sum_gaussW_eq`: the sum of the weights over a set of pairs is a constant times an integral over the positive orthant,
at the scale where the maximum is the all-ones matrix. `master`: a bound on the polynomial near the all-ones matrix
gives a bound on the integral; elsewhere `per_le_far` is enough.
-/

namespace LatinSeq.Gauss

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate (Mat tp per Gc rho Regime wt box1 restDom etaE)
open OneFactorizations.GaussEstimate renaming sq → fsq
open scoped Classical Nat Pointwise

set_option maxRecDepth 20000

noncomputable section

variable {n m k N : ℕ} {a : ℝ}

/-! ## Scaling -/

/-- The open positive orthant. -/
def orth (k : ℕ) : Set (Mat k) := Set.univ.pi fun _ => Set.Ioi 0

lemma smul_orth {c : ℝ} (hc : 0 < c) : c • orth k = orth k := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ p _
    exact mul_pos hc (hy p (Set.mem_univ _))
  · intro hx
    refine ⟨c⁻¹ • x, fun p _ => mul_pos (inv_pos.2 hc) (hx p (Set.mem_univ _)), ?_⟩
    simp only
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

lemma measurableSet_orth : MeasurableSet (orth k) := MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- The scaled integrand. -/
def hW (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) (y : Mat k) : ℝ :=
  (∏ p, y p) * (Wtab A y / (k ! : ℝ) ^ (2 * n)) *
    Real.exp (-((2 * n : ℕ) : ℝ) * ((fsq y - (k : ℝ) ^ 2) / (2 * k)))

/-- The constant of the scaling. -/
def Kc (n k : ℕ) : ℝ :=
  2 ^ (k * k) * ((n : ℝ) / k) ^ (n * k + k * k) * Real.exp (-((n : ℝ) * k)) * (k ! : ℝ) ^ (2 * n)

lemma mono_smul (c : ℝ) (y : Mat k) (π ρ : Fin n → Perm (Fin k)) :
    mono (c • y) π ρ = c ^ (2 * (n * k)) * mono y π ρ := by
  have t : ∀ σ, tp (c • y) σ = c ^ k * tp y σ := by
    intro σ
    unfold tp
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [mono_eq, mono_eq]
  simp only [t]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  ring

lemma Wtab_smul (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) (c : ℝ) (y : Mat k) :
    Wtab A (c • y) = c ^ (2 * (n * k)) * Wtab A y := by
  unfold Wtab
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mono_smul]
  split_ifs <;> simp

lemma rad_smul (c : ℝ) (y : Mat k) :
    rad (c • y) = 2 ^ (k * k) * c ^ (k * k) * (∏ p, y p) * Real.exp (-(c ^ 2 * fsq y)) := by
  unfold rad
  have e : ∀ p : Fin k × Fin k, 2 * (c • y) p * Real.exp (-(c • y) p ^ 2) =
      2 * c * (y p * Real.exp (-(c ^ 2 * y p ^ 2))) := by
    intro p
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_pow]; ring
  rw [prod_congr rfl fun p _ => e p, prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← mul_sum, mul_pow]
  unfold fsq
  ring

theorem sum_gaussW_eq (hn : 0 < n) (hk : 0 < k)
    (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) :
    ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), (if A π ρ then gaussW π ρ else 0) =
      Kc n k * ∫ y, hW A y ∂posM k := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have F0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  set c := Real.sqrt (n / k) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (div_pos nR kR)
  have c2 : c ^ 2 = n / k := Real.sq_sqrt (div_pos nR kR).le
  rw [sum_gaussW, posM_eq]
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Mat k)) (fun x => rad x * Wtab A x) (orth k) c0
  rw [smul_orth c0, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h
  have h' : ∫ x in orth k, rad x * Wtab A x = c ^ (k * k) * ∫ x in orth k, rad (c • x) * Wtab A (c • x) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos c0 _).ne', one_mul]
  have p : ∀ y : Mat k, rad (c • y) * Wtab A (c • y) =
      2 ^ (k * k) * c ^ (k * k) * c ^ (2 * (n * k)) * Real.exp (-((n : ℝ) * k)) * (k ! : ℝ) ^ (2 * n) * hW A y := by
    intro y
    have ex : Real.exp (-(c ^ 2 * fsq y)) = Real.exp (-((n : ℝ) * k)) *
        Real.exp (-((2 * n : ℕ) : ℝ) * ((fsq y - (k : ℝ) ^ 2) / (2 * k))) := by
      rw [c2, ← Real.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [rad_smul, Wtab_smul, ex, hW]
    field_simp
  change ∫ x in orth k, rad x * Wtab A x = _
  rw [h']
  simp only [p]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  unfold Kc
  rw [← c2, ← pow_mul]
  ring

/-! ## The bound -/

lemma prod_le_far (hk : 0 < k) {y : Mat k} (hy : ∀ p, 0 ≤ y p) :
    ∏ p, y p ≤ Real.exp (2 * (k : ℝ) ^ 3) * Real.exp (1 / (8 * k) * fsq y) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have one : ∀ p, y p ≤ Real.exp (1 / (8 * k) * y p ^ 2 + 2 * k) := by
    intro p
    have h1 : y p ≤ 1 / (8 * k) * y p ^ 2 + 2 * k := by
      have e : 1 / (8 * (k : ℝ)) * y p ^ 2 + 2 * k - y p = (y p - 4 * k) ^ 2 / (8 * k) := by field_simp; ring
      have : 0 ≤ (y p - 4 * k) ^ 2 / (8 * k) := by positivity
      linarith
    have := Real.add_one_le_exp (1 / (8 * (k : ℝ)) * y p ^ 2 + 2 * k)
    linarith
  refine (prod_le_prod₀ (fun p _ => hy p) fun p _ => one p).trans_eq ?_
  rw [← Real.exp_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, ← Real.exp_add, add_comm]
  congr 1
  unfold fsq
  push_cast
  ring

lemma prod_le_near {y : Mat k} {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : ∀ p, 0 ≤ y p) (h : ∀ p, |y p - 1| ≤ ρ) :
    ∏ p, y p ≤ Real.exp ((k : ℝ) ^ 2 * ρ) := by
  have one : ∀ p, y p ≤ Real.exp ρ := fun p => by
    have := (abs_le.1 (h p)).2
    have := Real.add_one_le_exp ρ
    linarith
  refine (prod_le_prod₀ (fun p _ => hy p) fun p _ => one p).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma near_num (R : Regime N k a) (hN : Even N) {B : ℝ} (hB : 0 ≤ B) :
    Real.exp ((k : ℝ) ^ 2 * rho a) * B * ∫ y in box1 k (rho a), wt N y ≤
      Gc k ((N : ℝ) / 2) * (B * Real.exp (321 / a)) := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have k0 : (0 : ℝ) < k := by linarith [R.kR]
  have ρ0 := R.rho0
  have G0 := OneFactorizations.GaussEstimate.Gc_pos R
  have b := (OneFactorizations.GaussEstimate.box1_bounds R.k3 hN R.N0 ρ0.le R.small).2
  have b' := b.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 R.eta) G0.le)
  have e1 : (k : ℝ) ^ 2 * rho a ≤ 1 / a := by
    have h1 : (k : ℝ) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ k0.le R.ka 2
    have h2 : rho a * (4 * a ^ 3) ≤ 1 := by
      unfold rho
      rw [inv_mul_le_iff₀ (pow_pos a0 _), mul_one]
      have h3 : (4 : ℝ) ≤ a ^ 77 := le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 3)
      rwa [← pow_add] at h4
    rw [le_div_iff₀ a0]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ρ0.le) a0.le) ?_
    refine le_trans (le_of_eq ?_) h2
    ring
  have e2 : Real.exp ((k : ℝ) ^ 2 * rho a) * Real.exp (320 / a) ≤ Real.exp (321 / a) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 321 / a = 1 / a + 320 / a := by ring
    linarith
  calc Real.exp ((k : ℝ) ^ 2 * rho a) * B * ∫ y in box1 k (rho a), wt N y
      ≤ Real.exp ((k : ℝ) ^ 2 * rho a) * B * (Real.exp (320 / a) * Gc k ((N : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left b' (mul_nonneg (Real.exp_nonneg _) hB)
    _ = Gc k ((N : ℝ) / 2) * (B * (Real.exp ((k : ℝ) ^ 2 * rho a) * Real.exp (320 / a))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hB) G0.le

/-- The constant of the far part. -/
def Dc (N k : ℕ) (ρ : ℝ) : ℝ :=
  Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * k)) + k / 2) * Real.exp (2 * (k : ℝ) ^ 3)

lemma far_num (R : Regime N k a) :
    Dc N k (rho a) * Real.sqrt (Real.pi / (1 / (8 * k))) ^ (k * k) ≤
      Gc k ((N : ℝ) / 2) * Real.exp (-(3 / 2 * a ^ 20)) := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have k0 : (0 : ℝ) < k := by linarith [R.kR]
  have G0 := OneFactorizations.GaussEstimate.Gc_pos R
  have r := R.rest
  have s : Real.sqrt (Real.pi / (1 / (8 * (k : ℝ)))) = Real.sqrt 2 * Real.sqrt (4 * Real.pi * k) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    field_simp
    ring
  have s2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have t := R.two_pow (Real.sqrt_nonneg 2) s2
  have k3' : 2 * (k : ℝ) ^ 3 ≤ 16 * a ^ 3 := by
    have h := pow_le_pow_left₀ k0.le R.ka 3
    rw [mul_pow] at h
    linarith
  have big : 16 * a ^ 3 + 4 * a ^ 2 ≤ 1 / 2 * a ^ 20 := by
    have h2 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ a1 (by norm_num)
    have h3 : (40 : ℝ) ≤ a ^ 17 := le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
    have h4 : 40 * a ^ 3 ≤ a ^ 20 := by
      have := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 3)
      rwa [← pow_add] at this
    linarith
  rw [s, mul_pow]
  unfold Dc
  set X := Real.exp (-((N : ℝ) - 1) * (rho a ^ 2 / (256 * k)) + k / 2)
  set Y := Real.sqrt (4 * Real.pi * k) ^ (k * k)
  calc X * Real.exp (2 * (k : ℝ) ^ 3) * (Real.sqrt 2 ^ (k * k) * Y)
      = Real.exp (2 * (k : ℝ) ^ 3) * Real.sqrt 2 ^ (k * k) * (X * Y) := by ring
    _ ≤ Real.exp (16 * a ^ 3) * Real.exp (4 * a ^ 2) * (Real.exp (-(2 * a ^ 20)) * Gc k ((N : ℝ) / 2)) := by
        refine mul_le_mul (mul_le_mul (Real.exp_le_exp.2 k3') t (by positivity) (Real.exp_nonneg _)) r
          (by positivity) (by positivity)
    _ = Gc k ((N : ℝ) / 2) * Real.exp (16 * a ^ 3 + 4 * a ^ 2 + -(2 * a ^ 20)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) G0.le

lemma pt_near (hN0 : 0 < 2 * n) (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) {B ρ : ℝ} {y : Mat k}
    (ρ0 : 0 ≤ ρ) (y0 : ∀ p, 0 ≤ y p) (hy1 : ∀ p, |y p - 1| ≤ ρ) (w : Wtab A y ≤ B * per y ^ (2 * n)) :
    hW A y ≤ Real.exp ((k : ℝ) ^ 2 * ρ) * B * wt (2 * n) y := by
  unfold hW wt
  rw [div_pow]
  have w' : Wtab A y / (k ! : ℝ) ^ (2 * n) ≤ B * (per y ^ (2 * n) / (k ! : ℝ) ^ (2 * n)) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right w (by positivity)
  have c := mul_le_mul (prod_le_near ρ0 y0 hy1) w' (div_nonneg (Wtab_nonneg A y0) (by positivity))
    (Real.exp_nonneg _)
  have c' := mul_le_mul_of_nonneg_right c
    (Real.exp_nonneg (-((2 * n : ℕ) : ℝ) * ((fsq y - (k : ℝ) ^ 2) / (2 * k))))
  refine c'.trans_eq ?_
  ring

lemma pt_far (hN0 : 0 < 2 * n) (k3 : 3 ≤ k) (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) {ρ : ℝ}
    {y : Mat k} (ρ0 : 0 < ρ) (hs : 640 * (k : ℝ) ^ 3 * ρ ≤ 1) (y0 : ∀ p, 0 ≤ y p) (hf : ρ ^ 2 ≤ fsq (y - 1)) :
    hW A y ≤ Dc (2 * n) k ρ * Real.exp (-(1 / (8 * k)) * fsq y) := by
  have hN : Even (2 * n) := even_two_mul n
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have P0 : 0 ≤ ∏ p, y p := prod_nonneg fun p _ => y0 p
  have p0 : 0 ≤ per y := sum_nonneg fun σ _ => prod_nonneg fun i _ => y0 _
  have h1 := OneFactorizations.GaussEstimate.per_le_far k3 y0 ρ0 hs hf
  have h2 := OneFactorizations.GaussEstimate.per_le_quarter k3 y0
  have h3 := OneFactorizations.GaussEstimate.wt_le_restDom k3 hN hN0 (x := y) (ρ := ρ)
    (by rw [abs_of_nonneg p0]; exact h1) (by rw [abs_of_nonneg p0]; exact h2)
  have h4 : hW A y ≤ (∏ p, y p) * wt (2 * n) y := by
    unfold hW wt
    rw [div_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Wtab_le_per A y0) (by positivity)) (Real.exp_nonneg _)) P0
  have h5 := mul_le_mul (prod_le_far (by omega) y0) h3
    (OneFactorizations.GaussEstimate.wt_nonneg hN y) (by positivity)
  refine h4.trans (h5.trans_eq ?_)
  unfold restDom Dc
  set X := Real.exp (-(((2 * n : ℕ) : ℝ) - 1) * (ρ ^ 2 / (256 * k)) + k / 2)
  have e : Real.exp (1 / (8 * k) * fsq y) * Real.exp (-(1 / (4 * k)) * fsq y) =
      Real.exp (-(1 / (8 * k)) * fsq y) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [← e]
  ring

theorem master (R : Regime (2 * n) k a) (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ y : Mat k, (∀ p, 0 ≤ y p) → (∀ p, |y p - 1| ≤ rho a) → Wtab A y ≤ B * per y ^ (2 * n)) :
    ∫ y, hW A y ∂posM k ≤
      Gc k (((2 * n : ℕ) : ℝ) / 2) * (B * Real.exp (321 / a) + Real.exp (-(3 / 2 * a ^ 20))) := by
  have hN : Even (2 * n) := even_two_mul n
  have nm := near_num R hN hB
  have fm := far_num R
  have ρ0 := R.rho0
  have small := R.small
  have N0 := R.N0
  have k3 := R.k3
  have k0 : (0 : ℝ) < k := by linarith [R.kR]
  rw [mul_add]
  refine le_trans ?_ (add_le_add nm fm)
  clear nm fm
  generalize rho a = ρ at *
  set N := 2 * n with hNn
  set E := Real.exp ((k : ℝ) ^ 2 * ρ) with hE
  have ms : MeasurableSet (box1 k ρ) :=
    (isOpen_lt (OneFactorizations.GaussEstimate.continuous_sq.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have wi := OneFactorizations.GaussEstimate.integrable_wt (k := k) hN N0 (by omega)
  have i1 : Integrable fun y : Mat k => E * B * (box1 k ρ).indicator (wt N) y := (wi.indicator ms).const_mul _
  have i2 : Integrable fun y : Mat k => Dc N k ρ * Real.exp (-(1 / (8 * k)) * fsq y) :=
    (OneFactorizations.GaussEstimate.integrable_exp_sq (k := k) (b := 1 / (8 * k)) (by positivity)).const_mul _
  have D0 : 0 ≤ Dc N k ρ := by unfold Dc; positivity
  have g1 : ∀ y, 0 ≤ E * B * (box1 k ρ).indicator (wt N) y := fun y =>
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) hB) (Set.indicator_nonneg
      (fun x _ => OneFactorizations.GaussEstimate.wt_nonneg hN x) y)
  have g2 : ∀ y : Mat k, 0 ≤ Dc N k ρ * Real.exp (-(1 / (8 * k)) * fsq y) := fun y =>
    mul_nonneg D0 (Real.exp_nonneg _)
  have pt : ∀ y ∈ orth k, hW A y ≤
      E * B * (box1 k ρ).indicator (wt N) y + Dc N k ρ * Real.exp (-(1 / (8 * k)) * fsq y) := by
    intro y hy
    have y0 : ∀ p, 0 ≤ y p := fun p => (hy p (Set.mem_univ _)).le
    by_cases hb : y ∈ box1 k ρ
    · have hy1 : ∀ p, |y p - 1| ≤ ρ := by
        intro p
        have h1 : (y p - 1) ^ 2 < ρ ^ 2 :=
          lt_of_le_of_lt (single_le_sum (f := fun p => (y - 1) p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)) hb
        exact (abs_lt_of_sq_lt_sq h1 ρ0.le).le
      have := pt_near N0 A ρ0.le y0 hy1 (h y y0 hy1)
      rw [Set.indicator_of_mem hb]
      exact this.trans (le_add_of_nonneg_right (g2 y))
    · exact (pt_far N0 k3 A ρ0 small y0 (not_lt.1 hb)).trans (le_add_of_nonneg_left (g1 y))
  rw [posM_eq]
  refine le_trans (integral_mono_of_nonneg ?_ (i1.add i2).integrableOn ?_)
    ((setIntegral_le_integral (i1.add i2) (Filter.Eventually.of_forall fun y => add_nonneg (g1 y) (g2 y))).trans_eq ?_)
  · refine (ae_restrict_mem measurableSet_orth).mono fun y hy => ?_
    have y0 : ∀ p, 0 ≤ y p := fun p => (hy p (Set.mem_univ _)).le
    exact mul_nonneg (mul_nonneg (prod_nonneg fun p _ => y0 p)
      (div_nonneg (Wtab_nonneg A y0) (by positivity))) (Real.exp_nonneg _)
  · exact (ae_restrict_mem measurableSet_orth).mono pt
  · change ∫ y, (E * B * (box1 k ρ).indicator (wt N) y + Dc N k ρ * Real.exp (-(1 / (8 * k)) * fsq y)) = _
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_indicator ms,
      OneFactorizations.GaussEstimate.integral_exp_sq]

end

end LatinSeq.Gauss
