module

public import OneFactorizations.GaussEstimate.Laplace

@[expose] public section

/-!
# The exceptional set, and the Gaussian estimate
-/

namespace OneFactorizations.GaussEstimate

open Finset Equiv MeasureTheory Filter
open scoped Nat Topology Classical

set_option maxRecDepth 20000

noncomputable section

variable {k N m : ℕ} {a : ℝ}

/-! ## Part 1 in a regime -/

lemma Gc_pos (R : Regime N k a) : 0 < Gc k (N / 2) := by
  have NR : (0 : ℝ) < N := by rw [R.eqN]; exact pow_pos R.a0 _
  refine lt_of_lt_of_le (pow_pos (Real.sqrt_pos.2 ?_) _) (Gc_ge R.k3 _)
  exact div_pos Real.pi_pos (by positivity)

lemma Regime.N0 (R : Regime N k a) : 0 < N := by
  have : (0 : ℝ) < N := by rw [R.eqN]; exact pow_pos R.a0 _
  exact_mod_cast this

lemma rest_le (R : Regime N (m + 1) a) (hN : Even N) :
    ∫ x in (goodSet m (rho a))ᶜ, wt N x ≤
      Real.exp (-(2 * a ^ 20)) * Gc (m + 1) (N / 2) := by
  have hm : 2 ≤ m := by have := R.k3; omega
  exact (integral_rest hm hN R.N0 R.rho0 R.small).trans R.rest

lemma ratio_bounds (R : Regime N (m + 1) a) (hN : Even N) :
    Real.exp (-(320 / a)) * (1 - Real.exp (-a)) ≤ Ik N (m + 1) / target N (m + 1) ∧
      Ik N (m + 1) / target N (m + 1) ≤ Real.exp (320 / a) + Real.exp (-(2 * a ^ 20)) := by
  have hm : 2 ≤ m := by have := R.k3; omega
  have G0 := Gc_pos R
  have P : (0 : ℝ) < 2 ^ (2 * m + 1) := by positivity
  rw [ratio_eq hm hN R.N0]
  obtain ⟨lo, hi⟩ := J_bounds hm hN R.N0 R.rho0 R.small
  have r := rest_le R hN
  have e := R.eta
  have t := R.tail
  have t1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [R.a0])
  have t0 : 0 ≤ tailE N (m + 1) (rho a) := mul_nonneg (Real.exp_nonneg _) (by positivity)
  constructor
  · rw [le_div_iff₀ (mul_pos P G0)]
    refine le_trans ?_ lo
    have h1 : Real.exp (-(320 / a)) * (1 - Real.exp (-a)) ≤
        Real.exp (-etaE N (m + 1) (rho a)) * (1 - tailE N (m + 1) (rho a)) :=
      mul_le_mul (Real.exp_le_exp.2 (neg_le_neg e)) (by linarith) (by linarith)
        (Real.exp_nonneg _)
    have := mul_le_mul_of_nonneg_right h1 (mul_pos P G0).le
    refine this.trans_eq (by ring)
  · rw [div_le_iff₀ (mul_pos P G0)]
    have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 e) (mul_pos P G0).le
    have h2 : Real.exp (-(2 * a ^ 20)) * Gc (m + 1) (N / 2) ≤
        Real.exp (-(2 * a ^ 20)) * (2 ^ (2 * m + 1) * Gc (m + 1) (N / 2)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left G0.le (one_le_pow₀ one_le_two))
        (Real.exp_nonneg _)
    refine hi.trans ?_
    rw [add_mul]
    refine add_le_add (le_trans (le_of_eq (by ring)) h1) (r.trans h2)

/-! ## Concentration under the product law -/

lemma sum_pi_prod (f : Perm (Fin k) → ℝ) :
    ∑ π : Fin N → Perm (Fin k), ∏ v, f (π v) = (∑ σ, f σ) ^ N := by
  rw [← Fin.prod_const, Fintype.prod_sum]

lemma chernoff {y : Mat k} (y0 : ∀ p, 0 ≤ y p) (E : Finset (Perm (Fin k))) {q Δ lam dev : ℝ}
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (l0 : 0 ≤ lam) (l1 : lam ≤ 1)
    (hp : |∑ σ ∈ E, tp y σ - q * per y| ≤ Δ * per y) :
    ∑ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) =>
        dev < |((univ.filter fun v => π v ∈ E).card : ℝ) - N * q|), ∏ v, tp y (π v) ≤
      2 * Real.exp (-(lam * dev) + N * (lam * Δ + lam ^ 2)) * per y ^ N := by
  have t0 : ∀ σ, 0 ≤ tp y σ := fun σ => prod_nonneg fun i _ => y0 _
  have p0 : 0 ≤ per y := sum_nonneg fun σ _ => t0 σ
  set ind : Perm (Fin k) → ℝ := fun σ => if σ ∈ E then 1 else 0 with hind
  have one : ∀ s : ℝ, |s| = lam →
      ∑ σ, tp y σ * Real.exp (s * (ind σ - q)) ≤ per y * Real.exp (lam * Δ + lam ^ 2) := by
    intro s hs
    have h1 : ∀ σ, Real.exp (s * (ind σ - q)) ≤ 1 + s * (ind σ - q) + lam ^ 2 := by
      intro σ
      have b : |ind σ - q| ≤ 1 := by
        rw [abs_le]; simp only [hind]; split_ifs <;> constructor <;> linarith
      have z : |s * (ind σ - q)| ≤ lam := by
        rw [abs_mul, hs]; exact mul_le_of_le_one_right l0 b
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (z.trans l1))).2
      have z2 : (s * (ind σ - q)) ^ 2 ≤ lam ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z 2
      linarith
    have h2 := sum_le_sum (s := univ) fun σ _ => mul_le_mul_of_nonneg_left (h1 σ) (t0 σ)
    refine h2.trans ?_
    have e : ∑ σ, tp y σ * (1 + s * (ind σ - q) + lam ^ 2) =
        per y * (1 + lam ^ 2) + s * (∑ σ ∈ E, tp y σ - q * per y) := by
      have e1 : ∑ σ ∈ E, tp y σ = ∑ σ, tp y σ * ind σ := by
        simp only [hind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      rw [e1]
      unfold per
      rw [sum_mul, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun σ _ => by ring
    rw [e]
    have h3 : s * (∑ σ ∈ E, tp y σ - q * per y) ≤ lam * (Δ * per y) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs]
      exact mul_le_mul_of_nonneg_left hp l0
    have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (lam * Δ + lam ^ 2)) p0
    nlinarith
  have mgf : ∀ s : ℝ, |s| = lam →
      ∑ π : Fin N → Perm (Fin k), (∏ v, tp y (π v)) *
        Real.exp (s * (((univ.filter fun v => π v ∈ E).card : ℝ) - N * q)) ≤
      per y ^ N * Real.exp (N * (lam * Δ + lam ^ 2)) := by
    intro s hs
    have e : ∀ π : Fin N → Perm (Fin k), (∏ v, tp y (π v)) *
        Real.exp (s * (((univ.filter fun v => π v ∈ E).card : ℝ) - N * q)) =
        ∏ v, (tp y (π v) * Real.exp (s * (ind (π v) - q))) := by
      intro π
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sum_sub_distrib]
      congr 3
      simp only [hind, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_congr rfl fun π _ => e π,
      sum_pi_prod (fun σ => tp y σ * Real.exp (s * (ind σ - q))), Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun σ _ => mul_nonneg (t0 σ) (Real.exp_nonneg _))
      (one s hs) N
  have pt : ∀ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) =>
        dev < |((univ.filter fun v => π v ∈ E).card : ℝ) - N * q|),
      ∏ v, tp y (π v) ≤ Real.exp (-(lam * dev)) *
        ((∏ v, tp y (π v)) *
            Real.exp (lam * (((univ.filter fun v => π v ∈ E).card : ℝ) - N * q)) +
          (∏ v, tp y (π v)) *
            Real.exp (-lam * (((univ.filter fun v => π v ∈ E).card : ℝ) - N * q))) := by
    intro π hπ
    have hd := (mem_filter.1 hπ).2
    have P0 : 0 ≤ ∏ v, tp y (π v) := prod_nonneg fun v _ => t0 _
    set z := ((univ.filter fun v => π v ∈ E).card : ℝ) - N * q with hz
    have : 1 ≤ Real.exp (-(lam * dev)) * (Real.exp (lam * z) + Real.exp (-lam * z)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      have l := mul_le_mul_of_nonneg_left hd.le l0
      rcases le_total 0 z with c | c
      · rw [abs_of_nonneg c] at l
        exact le_add_of_le_of_nonneg (Real.one_le_exp (by linarith)) (Real.exp_nonneg _)
      · rw [abs_of_nonpos c] at l
        exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.one_le_exp (by linarith))
    refine (le_mul_of_one_le_right P0 this).trans_eq (by ring)
  have nonneg : ∀ s : ℝ, ∀ π : Fin N → Perm (Fin k), 0 ≤ (∏ v, tp y (π v)) *
      Real.exp (s * (((univ.filter fun v => π v ∈ E).card : ℝ) - N * q)) := fun s π =>
    mul_nonneg (prod_nonneg fun v _ => t0 _) (Real.exp_nonneg _)
  refine (sum_le_sum pt).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun π _ _ =>
    mul_nonneg (Real.exp_nonneg _) (add_nonneg (nonneg lam π) (nonneg (-lam) π))).trans ?_
  rw [← mul_sum, sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mgf lam (abs_of_nonneg l0))
    (mgf (-lam) (by rw [abs_neg, abs_of_nonneg l0]))) (Real.exp_nonneg _)).trans_eq ?_
  rw [Real.exp_add]
  ring

/-- Near the all-ones matrix the weights are almost uniform. -/
lemma weights_near {y : Mat k} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (k : ℝ) * ρ ≤ 1 / 4)
    (hy : ∀ p, |y p - 1| ≤ ρ) (hk : 1 ≤ k) (E : Finset (Perm (Fin k))) {q : ℝ} (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (hE : (E.card : ℝ) = q * k !) :
    |∑ σ ∈ E, tp y σ - q * per y| ≤ 8 * k * ρ * per y := by
  have ρ1 : ρ ≤ 1 / 4 := (le_mul_of_one_le_left hρ (by exact_mod_cast hk)).trans h
  have kρ0 : 0 ≤ (k : ℝ) * ρ := by positivity
  have t : ∀ σ, |tp y σ - 1| ≤ 2 * k * ρ := by
    intro σ
    have lo : (1 - ρ) ^ k ≤ tp y σ := by
      unfold tp
      rw [show (1 - ρ) ^ k = ∏ _i : Fin k, (1 - ρ) by
        rw [prod_const, card_univ, Fintype.card_fin]]
      exact prod_le_prod₀ (fun _ _ => by linarith) fun i _ => by
        have := (abs_le.1 (hy (i, σ i))).1; linarith
    have hi : tp y σ ≤ (1 + ρ) ^ k := by
      unfold tp
      rw [show (1 + ρ) ^ k = ∏ _i : Fin k, (1 + ρ) by
        rw [prod_const, card_univ, Fintype.card_fin]]
      exact prod_le_prod₀ (fun i _ => by
        have := (abs_le.1 (hy (i, σ i))).1; linarith) fun i _ => by
        have := (abs_le.1 (hy (i, σ i))).2; linarith
    have b := one_add_mul_le_pow (a := -ρ) (by linarith) k
    rw [← sub_eq_add_neg] at b
    have u : (1 + ρ) ^ k ≤ Real.exp (k * ρ) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ρ]) k
    have v := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := k * ρ)
      (by rw [abs_of_nonneg kρ0]; linarith))).2
    have w : ((k : ℝ) * ρ) ^ 2 ≤ k * ρ := by
      rw [pow_two]; exact mul_le_of_le_one_left kρ0 (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have cardU : ((univ : Finset (Perm (Fin k))).card : ℝ) = k ! := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have dev : ∀ s : Finset (Perm (Fin k)),
      |∑ σ ∈ s, tp y σ - s.card| ≤ s.card * (2 * k * ρ) := by
    intro s
    have e : ∑ σ ∈ s, tp y σ - s.card = ∑ σ ∈ s, (tp y σ - 1) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun σ _ => t σ).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have d1 := dev E
  have d2 := dev univ
  rw [cardU] at d2
  rw [hE] at d1
  change |∑ σ, tp y σ - (k ! : ℝ)| ≤ _ at d2
  have pe : per y = ∑ σ, tp y σ := rfl
  rw [← pe] at d2
  have plo : (k ! : ℝ) / 2 ≤ per y := by
    have h1 := (abs_le.1 d2).1
    have h2 := mul_le_mul_of_nonneg_left h F0.le
    nlinarith
  have d3 := mul_le_mul_of_nonneg_left d2 q0
  have e : ∑ σ ∈ E, tp y σ - q * per y =
      (∑ σ ∈ E, tp y σ - q * k !) - q * (per y - k !) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg q0]
  have h1 : q * ((k ! : ℝ) * (2 * k * ρ)) ≤ (k ! : ℝ) * (2 * k * ρ) :=
    mul_le_of_le_one_left (by positivity) q1
  have h2 := mul_le_mul_of_nonneg_left plo (show 0 ≤ 8 * (k : ℝ) * ρ by positivity)
  nlinarith

/-! ## The exceptional set -/

/-- One deviation event, in the regime. -/
lemma event (R : Regime N k a) {y : Mat k} (hy : ∀ p, |y p - 1| ≤ rho a)
    (E : Finset (Perm (Fin k))) {D : ℝ} (D1 : 1 ≤ D) (D2 : D ≤ k ^ 2)
    (hE : (E.card : ℝ) = D⁻¹ * k !) :
    ∑ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) =>
        (a ^ 20)⁻¹ * (N / D) < |((univ.filter fun v => π v ∈ E).card : ℝ) - N / D|),
      ∏ v, tp y (π v) ≤ 2 * Real.exp (-(a ^ 150)) * per y ^ N := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have ρ0 := R.rho0
  have k0 : (0 : ℝ) < k := by positivity
  have D0 : 0 < D := lt_of_lt_of_le one_pos D1
  have NR : (0 : ℝ) < N := by rw [R.eqN]; positivity
  have kρ : (k : ℝ) * rho a ≤ 1 / 4 := by
    have h1 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 ρ0.le
    have := R.small
    linarith
  have y0 : ∀ p, 0 ≤ y p := by
    intro p
    have h1 := (abs_le.1 (hy p)).1
    have h2 : rho a ≤ 1 / 4 := (le_mul_of_one_le_left ρ0.le (by linarith)).trans kρ
    linarith
  have q1 : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ D1
  have hp := weights_near ρ0.le kρ hy (by have := R.k3; omega) E (inv_nonneg.2 D0.le) q1 hE
  set dev := (a ^ 20)⁻¹ * (N / D) with hdev
  have dev0 : 0 < dev := mul_pos (inv_pos.2 (pow_pos a0 _)) (div_pos NR D0)
  have devN : dev ≤ N := by
    have h1 : (a ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ a1)
    have h2 : (N : ℝ) / D ≤ N := div_le_self NR.le D1
    exact (mul_le_of_le_one_left (div_nonneg NR.le D0.le) h1).trans h2
  set lam := dev / (4 * N) with hlam
  have lam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]; linarith
  have h := chernoff (N := N) y0 E (q := D⁻¹) (Δ := 8 * k * rho a) (lam := lam) (dev := dev)
    (inv_nonneg.2 D0.le) q1 (div_nonneg dev0.le (by positivity)) lam1 hp
  rw [← div_eq_mul_inv] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 ?_) zero_le_two) (pow_nonneg (sum_nonneg fun σ _ =>
      prod_nonneg fun i _ => y0 _) _))
  have D4 : D ≤ (2 * a) ^ 2 := D2.trans (pow_le_pow_left₀ k0.le R.ka 2)
  have small : 32 * (N : ℝ) * k * rho a ≤ dev := by
    have h1 : 32 * (k : ℝ) * D * rho a * a ^ 20 ≤ 1 := by
      have h2 : (k : ℝ) * D ≤ (2 * a) * (2 * a) ^ 2 :=
        mul_le_mul R.ka D4 D0.le (by positivity)
      have h3 : (256 : ℝ) ≤ a ^ 57 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      have e : rho a * a ^ 20 = (a ^ 60)⁻¹ := by
        unfold rho; field_simp
      have : 32 * (k : ℝ) * D * rho a * a ^ 20 = 32 * ((k : ℝ) * D) * (a ^ 60)⁻¹ := by
        rw [← e]; ring
      rw [this, ← div_eq_mul_inv, div_le_one (pow_pos a0 _)]
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 3)
      rw [← pow_add] at h4
      calc 32 * ((k : ℝ) * D) ≤ 32 * ((2 * a) * (2 * a) ^ 2) := by linarith
        _ = 256 * a ^ 3 := by ring
        _ ≤ a ^ (57 + 3) := h4
    have e : dev = (N : ℝ) / (a ^ 20 * D) := by
      rw [hdev]; field_simp
    rw [e, le_div_iff₀ (mul_pos (pow_pos a0 _) D0)]
    have := mul_le_mul_of_nonneg_left h1 NR.le
    nlinarith
  have expo : -(lam * dev) + N * (lam * (8 * k * rho a) + lam ^ 2) ≤ -(dev ^ 2 / (8 * N)) := by
    have e : -(lam * dev) + N * (lam * (8 * k * rho a) + lam ^ 2) =
        -(3 * dev ^ 2 / (16 * N)) + 2 * dev * k * rho a := by
      rw [hlam]; field_simp; ring
    have s : 2 * dev * k * rho a ≤ dev ^ 2 / (16 * N) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left small dev0.le
      nlinarith
    have : -(3 * dev ^ 2 / (16 * N)) + dev ^ 2 / (16 * N) = -(dev ^ 2 / (8 * N)) := by ring
    linarith
  refine expo.trans (neg_le_neg ?_)
  have big : a ^ 150 ≤ dev ^ 2 / (8 * N) := by
    have e : dev ^ 2 / (8 * N) = a ^ 160 / (8 * D ^ 2) := by
      rw [hdev, R.eqN]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : D ^ 2 ≤ ((2 * a) ^ 2) ^ 2 := pow_le_pow_left₀ D0.le D4 2
    have h2 : (128 : ℝ) ≤ a ^ 6 :=
      le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg a0.le 154)
    rw [← pow_add] at h3
    calc a ^ 150 * (8 * D ^ 2) ≤ a ^ 150 * (8 * ((2 * a) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg a0.le _)
      _ = a ^ 154 * 128 := by ring
      _ ≤ a ^ (154 + 6) := h3
  exact big

/-- The exceptional permutation products. -/
def Aex (C : ℝ) (N k : ℕ) (y : Mat k) : ℝ :=
  ∑ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) => Atypical C π), ∏ v, tp y (π v)

lemma Aex_near (R : Regime N k a) {y : Mat k} (hy : ∀ p, |y p - 1| ≤ rho a)
    (hC : (N : ℝ) ^ (-(1 / 10 : ℝ)) = (a ^ 20)⁻¹) :
    Aex 1 N k y ≤ 4 * (k : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * per y ^ N := by
  have a0 := R.a0
  have kR := R.kR
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have y0 : ∀ p, 0 ≤ y p := by
    intro p
    have h1 := (abs_le.1 (hy p)).1
    have h2 : rho a ≤ 1 := by
      unfold rho
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans (by norm_num) R.big))
    linarith
  have P0 : ∀ π : Fin N → Perm (Fin k), 0 ≤ ∏ v, tp y (π v) :=
    fun π => prod_nonneg fun v _ => prod_nonneg fun i _ => y0 _
  set B := 2 * Real.exp (-(a ^ 150)) * per y ^ N with hB
  have B0 : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))
    (pow_nonneg (sum_nonneg fun σ _ => prod_nonneg fun i _ => y0 _) _)
  set S := (univ : Finset ((Fin k × Fin k) × (Fin k × Fin k))).filter
    fun s => s.1.1 ≠ s.1.2 ∧ s.2.1 ≠ s.2.2 with hS
  set d1 : ℝ := (N : ℝ) / k with hd1
  set d2 : ℝ := (N : ℝ) / (k * (k - 1)) with hd2
  set P1 : Fin k × Fin k → (Fin N → Perm (Fin k)) → Prop := fun c π =>
    (a ^ 20)⁻¹ * d1 < |((cell π c.1 c.2).card : ℝ) - d1| with hP1
  set P2 : (Fin k × Fin k) × (Fin k × Fin k) → (Fin N → Perm (Fin k)) → Prop := fun s π =>
    (a ^ 20)⁻¹ * d2 < |((cell π s.1.1 s.2.1 ∩ cell π s.1.2 s.2.2).card : ℝ) - d2| with hP2
  have union : Aex 1 N k y ≤
      ∑ c : Fin k × Fin k, ∑ π ∈ univ.filter (P1 c), ∏ v, tp y (π v) +
      ∑ s ∈ S, ∑ π ∈ univ.filter (P2 s), ∏ v, tp y (π v) := by
    unfold Aex
    rw [sum_filter]
    simp only [sum_filter (s := (univ : Finset (Fin N → Perm (Fin k))))]
    rw [sum_comm, sum_comm (s := S), ← sum_add_distrib]
    refine sum_le_sum fun π _ => ?_
    have n1 : ∀ c, 0 ≤ if P1 c π then ∏ v, tp y (π v) else 0 := fun c => by
      split_ifs; exacts [P0 π, le_rfl]
    have n2 : ∀ s, 0 ≤ if P2 s π then ∏ v, tp y (π v) else 0 := fun s => by
      split_ifs; exacts [P0 π, le_rfl]
    have N1 := sum_nonneg (s := univ) fun c _ => n1 c
    have N2 := sum_nonneg (s := S) fun s _ => n2 s
    split_ifs with h
    swap
    · exact add_nonneg N1 N2
    rcases h with ⟨i, j, h⟩ | ⟨i, i', j, j', hi, hj, h⟩
    · rw [one_mul, hC] at h
      have : (∏ v, tp y (π v)) ≤ ∑ c, if P1 c π then ∏ v, tp y (π v) else 0 := by
        refine le_trans (le_of_eq ?_) (single_le_sum (fun c _ => n1 c) (mem_univ (i, j)))
        exact (ite_eq_left h).symm
      linarith
    · rw [one_mul, hC] at h
      have : (∏ v, tp y (π v)) ≤ ∑ s ∈ S, if P2 s π then ∏ v, tp y (π v) else 0 := by
        have mem : ((i, i'), (j, j')) ∈ S := mem_filter.2 ⟨mem_univ _, hi, hj⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (fun s _ => n2 s) mem)
        exact (ite_eq_left h).symm
      linarith
  have e1 : ∀ c : Fin k × Fin k, ∑ π ∈ univ.filter (P1 c), ∏ v, tp y (π v) ≤ B := by
    rintro ⟨i, j⟩
    have card : ((univ.filter fun σ : Perm (Fin k) => σ i = j).card : ℝ) = (k : ℝ)⁻¹ * k ! := by
      rw [eq_inv_mul_iff_mul_eq₀ (by positivity), mul_comm]
      exact_mod_cast card_one_value i j
    have h := event R hy _ (D := k) (by linarith)
      (le_self_pow₀ (by linarith) two_ne_zero) card
    refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
    refine filter_congr fun π _ => ?_
    have : (univ.filter fun v => π v ∈ univ.filter fun σ : Perm (Fin k) => σ i = j) =
        cell π i j := by
      unfold cell; exact filter_congr fun v _ => by simp
    rw [this]
  have e2 : ∀ s ∈ S, ∑ π ∈ univ.filter (P2 s), ∏ v, tp y (π v) ≤ B := by
    rintro ⟨⟨i, i'⟩, ⟨j, j'⟩⟩ hs
    obtain ⟨-, hi, hj⟩ := mem_filter.1 hs
    have k1 : (0 : ℝ) < k - 1 := by linarith
    have card : ((univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j').card : ℝ) =
        ((k : ℝ) * (k - 1))⁻¹ * k ! := by
      rw [eq_inv_mul_iff_mul_eq₀ (mul_pos (by positivity) k1).ne', mul_comm]
      have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := R.k3; omega)]; simp
      rw [← h1]
      exact_mod_cast card_two_values hi hj
    have h := event R hy _ (D := (k : ℝ) * (k - 1)) (by nlinarith) (by nlinarith) card
    refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
    refine filter_congr fun π _ => ?_
    have : (univ.filter fun v => π v ∈
          univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j') =
        cell π i j ∩ cell π i' j' := by
      unfold cell
      rw [← filter_and]
      exact filter_congr fun v _ => by simp
    rw [this]
  have cS : (S.card : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := card_filter_le (univ : Finset ((Fin k × Fin k) × (Fin k × Fin k)))
      (fun s => s.1.1 ≠ s.1.2 ∧ s.2.1 ≠ s.2.2)
    rw [← hS, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
    have h : S.card ≤ k ^ 4 := this.trans_eq (by ring)
    exact_mod_cast h
  have s1 := sum_le_sum (s := univ) fun c _ => e1 c
  have s2 := sum_le_sum e2
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at s1
  rw [sum_const, nsmul_eq_mul] at s2
  have h2 : (k : ℝ) ^ 2 ≤ k ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 B0
  have h4 := mul_le_mul_of_nonneg_right cS B0
  have e : 4 * (k : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * per y ^ N = 2 * ((k : ℝ) ^ 4 * B) := by
    rw [hB]; ring
  rw [e]
  push_cast at s1
  rw [← pow_two] at s1
  linarith

/-! ## Integration -/

lemma abs_eq_flip (x : Mat k) : (fun p => |x p|) = sg (fun p => decide (0 < x p)) * x := by
  funext p
  change |x p| = sg (fun p => decide (0 < x p)) p * x p
  unfold sg
  by_cases c : 0 < x p
  · rw [abs_of_pos c]; simp [c]
  · rw [abs_of_nonpos (not_lt.1 c)]; simp [c]

lemma integrable_wt_abs (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) :
    Integrable (fun x : Mat k => wt N (fun p => |x p|)) := by
  have wi := integrable_wt (k := k) hN hN0 hk
  have h : Integrable (fun x : Mat k => ∑ σ : Fin k × Fin k → Bool, wt N (sg σ * x)) :=
    integrable_finsetSum _ fun σ _ =>
      (measurePreserving_flip σ).integrable_comp_of_integrable wi
  refine h.mono' ((continuous_wt.comp (continuous_pi fun p =>
    (continuous_apply p).abs)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg hN _), abs_eq_flip]
  exact single_le_sum (f := fun σ => wt N (sg σ * x)) (fun σ _ => wt_nonneg hN _) (mem_univ _)

/-- The exceptional integrand. -/
def wA (N : ℕ) (x : Mat k) : ℝ :=
  Aex 1 N k (fun p => |x p|) / (k ! : ℝ) ^ N *
    Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k)))

lemma wA_le (x : Mat k) : wA N x ≤ wt N (fun p => |x p|) := by
  unfold wA wt
  rw [sq_abs', div_pow]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (Real.exp_nonneg _)
  unfold Aex
  rw [per_pow]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun π _ _ =>
    prod_nonneg fun v _ => prod_nonneg fun i _ => abs_nonneg _

lemma wA_nonneg (x : Mat k) : 0 ≤ wA N x :=
  mul_nonneg (div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
    prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) (Real.exp_nonneg _)

lemma integrable_wA (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) : Integrable (wA (k := k) N) := by
  refine (integrable_wt_abs (k := k) hN hN0 hk).mono' ?_ (Eventually.of_forall fun x => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine (Continuous.div_const ?_ _).mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_sq.sub continuous_const).div_const _)))
    refine continuous_finsetSum _ fun π _ => continuous_finsetProd _ fun v _ => ?_
    exact (continuous_tp _).comp (continuous_pi fun p => (continuous_apply p).abs)
  · rw [Real.norm_eq_abs, abs_of_nonneg (wA_nonneg x)]
    exact wA_le x

lemma integral_wA_le (R : Regime N k a) (hN : Even N)
    (hC : (N : ℝ) ^ (-(1 / 10 : ℝ)) = (a ^ 20)⁻¹) :
    ∫ x : Mat k, wA N x ≤
      4 * (k : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * 2 ^ (k * k) * (∫ x : Mat k, wt N x) +
        Real.exp (-(2 * a ^ 20)) * Gc k (N / 2) := by
  have a0 := R.a0
  have kR := R.kR
  have k3 := R.k3
  have k0 : 0 < k := by omega
  have ρ0 := R.rho0
  have ρ1 : rho a ≤ 1 := by
    unfold rho
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans (by norm_num) R.big))
  set δ := 4 * (k : ℝ) ^ 4 * Real.exp (-(a ^ 150)) with hδ
  have δ0 : 0 ≤ δ := by positivity
  set near : Set (Mat k) := ⋃ σ ∈ (univ : Finset (Fin k × Fin k → Bool)), box (rho a) σ
    with hnear
  have ms : MeasurableSet near :=
    Finset.measurableSet_biUnion _ fun σ _ => measurableSet_box _ σ
  have wAi := integrable_wA (k := k) hN R.N0 k0
  have wai := integrable_wt_abs (k := k) hN R.N0 k0
  have wi := integrable_wt (k := k) hN R.N0 k0
  have ri := integrable_restDom (N := N) (k := k) k0 (rho a)
  have near_y : ∀ x ∈ near, ∀ p, |(|x p|) - 1| ≤ rho a := by
    intro x hx p
    obtain ⟨σ, _, hσ⟩ := Set.mem_iUnion₂.1 hx
    have h1 : (x p - sg σ p) ^ 2 < rho a ^ 2 :=
      lt_of_le_of_lt (single_le_sum (f := fun p => (x - sg σ) p ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ p)) hσ
    have h2 := (abs_lt_of_sq_lt_sq h1 ρ0.le).le
    refine le_trans ?_ h2
    have := abs_abs_sub_abs_le_abs_sub (x p) (sg σ p)
    rwa [abs_sg] at this
  have far : ∀ x ∈ nearᶜ, rho a ^ 2 ≤ sq ((fun p => |x p|) - 1) := by
    intro x hx
    by_contra c
    rw [not_le] at c
    set σ : Fin k × Fin k → Bool := fun p => decide (0 < x p) with hσ
    refine hx (Set.mem_iUnion₂.2 ⟨σ, mem_univ _, ?_⟩)
    have h := sq_flip σ (fun p => |x p|)
    have e : sg σ * (fun p => |x p|) = x := by
      rw [abs_eq_flip x]; exact (flipE σ).left_inv x
    rw [e] at h
    change sq (x - sg σ) < rho a ^ 2
    rw [h]; exact c
  have hn : ∫ x in near, wA N x ≤ δ * 2 ^ (k * k) * ∫ x : Mat k, wt N x := by
    have h1 : ∫ x in near, wA N x ≤ ∫ x in near, δ * wt N (fun p => |x p|) := by
      refine setIntegral_mono_on wAi.integrableOn (wai.const_mul _).integrableOn ms
        fun x hx => ?_
      have h := Aex_near (N := N) R (y := fun p => |x p|) (near_y x hx) hC
      rw [← hδ] at h
      unfold wA wt
      rw [sq_abs', div_pow, ← mul_assoc, mul_div_assoc' δ]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h
        (pow_nonneg (Nat.cast_nonneg _) _))
        (Real.exp_nonneg _)
    have h2 : ∫ x in near, wt N (fun p => |x p|) =
        2 ^ (k * k) * ∫ x in box1 k (rho a), wt N x := by
      rw [hnear, integral_biUnion_finset univ (fun σ _ => measurableSet_box _ σ)
        (fun σ _ τ _ h => box_disjoint ρ1 ρ0.le h) (fun σ _ => wai.integrableOn),
        sum_congr rfl fun σ _ => setIntegral_box ρ1 ρ0.le σ (wt N), sum_const, card_univ,
        Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring
    have h3 : ∫ x in box1 k (rho a), wt N x ≤ ∫ x : Mat k, wt N x :=
      setIntegral_le_integral wi (Eventually.of_forall fun x => wt_nonneg hN x)
    refine h1.trans ?_
    rw [integral_const_mul, h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (mul_nonneg δ0 (by positivity))
  have hf : ∫ x in nearᶜ, wA N x ≤ Real.exp (-(2 * a ^ 20)) * Gc k (N / 2) := by
    refine le_trans ?_ R.rest
    rw [← integral_restDom (k := k) (N := N) (rho a)]
    refine le_trans (setIntegral_mono_on wAi.integrableOn ri.integrableOn ms.compl fun x hx => ?_)
      (setIntegral_le_integral ri (Eventually.of_forall fun x =>
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
    have y0 : ∀ p : Fin k × Fin k, 0 ≤ |x p| := fun p => abs_nonneg _
    have p0 : 0 ≤ per (fun p => |x p|) :=
      sum_nonneg fun σ _ => prod_nonneg fun i _ => abs_nonneg _
    have h1 := per_le_far k3 y0 ρ0 R.small (far x hx)
    have h2 := per_le_quarter k3 y0
    have e : restDom N k (rho a) x = restDom N k (rho a) (fun p => |x p|) := by
      unfold restDom; rw [sq_abs']
    rw [e]
    refine (wA_le x).trans (wt_le_restDom k3 hN R.N0 ?_ ?_)
    · rw [abs_of_nonneg p0]; exact h1
    · rw [abs_of_nonneg p0]; exact h2
  rw [← integral_add_compl ms wAi]
  exact add_le_add hn hf

lemma sum_gaussW_le (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) :
    ∑ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) => Atypical 1 π), gaussW π ≤
      Ik N k * ((∫ x : Mat k, wA N x) / ∫ x : Mat k, wt N x) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have F0 : (0 : ℝ) < (k ! : ℝ) ^ N := by
    have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    positivity
  have s1 : 0 < Real.sqrt (2 * Real.pi) ^ (k * k) := by
    have := Real.pi_pos
    exact pow_pos (Real.sqrt_pos.2 (by positivity)) _
  set S := univ.filter (fun π : Fin N → Perm (Fin k) => Atypical 1 π) with hS
  set c := Real.sqrt (N / k) ^ (k * N + k * k) * Real.exp (-((N : ℝ) * k / 2)) with hc
  have c0 : 0 < c := mul_pos (pow_pos (Real.sqrt_pos.2 (div_pos NR kR)) _) (Real.exp_pos _)
  -- integral representation of the exceptional sum
  have gwpos : ∀ x : Mat k, 0 ≤ gw x := fun x => Real.exp_nonneg _
  have e1 : Real.sqrt (2 * Real.pi) ^ (k * k) * ∑ π ∈ S, gaussW π =
      ∫ x : Mat k, ∑ π ∈ S, (∏ v, tp x (π v)) * gw x := by
    rw [integral_finsetSum _ fun π _ => integrable_prod_tp π, mul_sum]
    exact sum_congr rfl fun π _ => (integral_prod_tp π).symm
  have homog : ∀ (t : ℝ) (x : Mat k), Aex 1 N k (fun p => |(t • x) p|) =
      |t| ^ (k * N) * Aex 1 N k (fun p => |x p|) := by
    intro t x
    have e : (fun p => |(t • x) p|) = |t| • fun p => |x p| := by
      funext p; simp [abs_mul]
    rw [e]
    unfold Aex
    rw [mul_sum]
    refine sum_congr rfl fun π _ => ?_
    have h : ∀ σ : Perm (Fin k), tp (|t| • fun p => |x p|) σ =
        |t| ^ k * tp (fun p => |x p|) σ := by
      intro σ
      unfold tp
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    simp only [h]
    rw [prod_mul_distrib, Fin.prod_const, pow_mul]
  have even : Even (k * N) := hN.mul_left k
  have scale := integral_scale hN hN0 hk (fun x => Aex 1 N k (fun p => |x p|))
    (fun t x => by rw [homog, even.pow_abs])
  have le : ∫ x : Mat k, ∑ π ∈ S, (∏ v, tp x (π v)) * gw x ≤
      ∫ x : Mat k, Aex 1 N k (fun p => |x p|) * gw x := by
    have i1 : Integrable (fun x : Mat k => ∑ π ∈ S, (∏ v, tp x (π v)) * gw x) :=
      integrable_finsetSum _ fun π _ => integrable_prod_tp π
    have i2 : Integrable (fun x : Mat k => Aex 1 N k (fun p => |x p|) * gw x) := by
      unfold Aex
      simp only [sum_mul]
      refine integrable_finsetSum _ fun π _ => ?_
      refine (integrable_prod_tp π).abs.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [abs_mul, abs_of_nonneg (gwpos x), abs_prod]
      congr 1
      exact prod_congr rfl fun v _ => abs_prod _ _
    refine integral_mono i1 i2 fun x => ?_
    unfold Aex
    rw [sum_mul, ← hS]
    refine sum_le_sum fun π _ => mul_le_mul_of_nonneg_right ?_ (gwpos x)
    refine (le_abs_self _).trans_eq ?_
    rw [abs_prod]
    exact prod_congr rfl fun v _ => abs_prod _ _
  have e2 : ∫ x : Mat k, Aex 1 N k (fun p => |x p|) *
        Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k))) =
      (k ! : ℝ) ^ N * ∫ x : Mat k, wA N x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold wA
    dsimp only
    rw [← mul_assoc, mul_div_cancel₀ _ F0.ne']
  have I := Ik_eq (k := k) hN hN0 hk
  rw [← hc] at I scale
  rw [e2] at scale
  have J0 : 0 ≤ ∫ x : Mat k, wt N x := integral_nonneg fun x => wt_nonneg hN x
  have A := e1.le.trans (le.trans_eq scale)
  rcases J0.lt_or_eq with J0 | J0
  · have B : Real.sqrt (2 * Real.pi) ^ (k * k) *
        (Ik N k * ((∫ x : Mat k, wA N x) / ∫ x : Mat k, wt N x)) =
        c * ((k ! : ℝ) ^ N * ∫ x : Mat k, wA N x) := by
      rw [← mul_assoc, I]
      field_simp
    rw [← B] at A
    exact le_of_mul_le_mul_left A s1
  · -- impossible: the total mass is positive
    exfalso
    have wi := integrable_wt (k := k) hN hN0 hk
    have z := (integral_eq_zero_iff_of_nonneg (fun x => wt_nonneg hN x) wi).1 J0.symm
    have z' : wt (k := k) N = 0 := (continuous_wt.ae_eq_iff_eq volume continuous_zero).1 z
    have := congrFun z' (fun _ => 1)
    have p : per (fun _ : Fin k × Fin k => (1 : ℝ)) = k ! := by
      unfold per tp
      simp only [prod_const_one, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have f0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    unfold wt at this
    rw [p, div_self f0, one_pow, one_mul] at this
    exact (Real.exp_pos _).ne' this

lemma exceptional (R : Regime N k a) (hN : Even N)
    (hC : (N : ℝ) ^ (-(1 / 10 : ℝ)) = (a ^ 20)⁻¹) :
    ∑ π ∈ univ.filter (fun π : Fin N → Perm (Fin k) => Atypical 1 π), gaussW π ≤
      Real.exp (-(a ^ 20)) * Ik N k := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have k3 := R.k3
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  set k := m + 1 with hk
  have G0 := Gc_pos R
  set J := ∫ x : Mat k, wt N x with hJ
  have half : 1 / 2 ≤ Real.exp (-etaE N k (rho a)) * (1 - tailE N k (rho a)) := by
    have e1 : etaE N k (rho a) ≤ 1 / 4 := by
      refine R.eta.trans ?_
      rw [div_le_iff₀ a0]; linarith [R.big]
    have e2 : tailE N k (rho a) ≤ 1 / 4 := by
      refine R.tail.trans ?_
      have h1 : 4 ≤ Real.exp a := by linarith [Real.add_one_le_exp a, R.big]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1
    have e3 : 3 / 4 ≤ Real.exp (-etaE N k (rho a)) := by
      linarith [Real.add_one_le_exp (-etaE N k (rho a))]
    have := mul_le_mul e3 (show 3 / 4 ≤ 1 - tailE N k (rho a) by linarith) (by norm_num)
      (Real.exp_nonneg _)
    linarith
  have JG : Gc k (N / 2) ≤ J := by
    obtain ⟨lo, -⟩ := J_bounds hm hN R.N0 R.rho0 R.small
    rw [← hk, ← hJ] at lo
    refine le_trans ?_ lo
    have two : (2 : ℝ) ≤ 2 ^ (2 * m + 1) := le_self_pow₀ one_le_two (by omega)
    have := mul_le_mul two (mul_le_mul_of_nonneg_right half G0.le)
      (mul_nonneg (by norm_num) G0.le) (by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
  have J0 : 0 < J := lt_of_lt_of_le G0 JG
  have num := integral_wA_le R hN hC
  rw [← hJ] at num
  have coef : 4 * (k : ℝ) ^ 4 * Real.exp (-(a ^ 150)) * 2 ^ (k * k) ≤
      Real.exp (-(2 * a ^ 20)) := by
    have h1 : 4 * (k : ℝ) ^ 4 ≤ Real.exp (5 * a) := by
      have h2 : (64 : ℝ) ≤ a := le_trans (by norm_num) R.big
      have h3 : 4 * (k : ℝ) ^ 4 ≤ a ^ 5 := by
        have h4 := pow_le_pow_left₀ (Nat.cast_nonneg k) R.ka 4
        have h5 := mul_le_mul_of_nonneg_right h2 (pow_nonneg a0.le 4)
        rw [← pow_succ'] at h5
        rw [mul_pow] at h4
        norm_num only at h4 h5
        linarith only [h4, h5]
      refine h3.trans ?_
      have : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      refine (pow_le_pow_left₀ a0.le this 5).trans_eq ?_
      rw [← Real.exp_nat_mul]; norm_num
    have h2 := R.two_pow (b := 2) zero_le_two le_rfl
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) h2
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (100 : ℝ) ≤ a := le_trans (by norm_num) R.big
    have h4 : a ≤ a ^ 20 := le_self_pow₀ a1 (by norm_num)
    have h5 : a ^ 2 ≤ a ^ 20 := pow_le_pow_right₀ a1 (by norm_num)
    have h6 : 11 * a ^ 20 ≤ a ^ 150 := by
      have h7 : (11 : ℝ) ≤ a ^ 130 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      have h8 := mul_le_mul_of_nonneg_right h7 (pow_nonneg a0.le 20)
      rwa [← pow_add] at h8
    linarith
  have ratio : (∫ x : Mat k, wA N x) / J ≤ Real.exp (-(a ^ 20)) := by
    rw [div_le_iff₀ J0]
    have h1 := mul_le_mul_of_nonneg_right coef J0.le
    have h2 := mul_le_mul_of_nonneg_left JG (Real.exp_nonneg (-(2 * a ^ 20)))
    have h3 : 2 * Real.exp (-(2 * a ^ 20)) ≤ Real.exp (-(a ^ 20)) := by
      have h4 : 2 ≤ Real.exp (a ^ 20) := by
        have : (1 : ℝ) ≤ a ^ 20 := one_le_pow₀ a1
        linarith [Real.add_one_le_exp (a ^ 20)]
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg (-(2 * a ^ 20)))
      rwa [← Real.exp_add, show a ^ 20 + -(2 * a ^ 20) = -(a ^ 20) by ring] at h5
    have h6 := mul_le_mul_of_nonneg_right h3 J0.le
    linarith
  have I0 : 0 ≤ Ik N k := by
    refine sum_nonneg fun π _ => ?_
    rw [gaussW_eq_prod]
    refine prod_nonneg fun p _ => ?_
    unfold mom
    split_ifs
    · positivity
    · exact le_rfl
  rw [mul_comm (Real.exp (-(a ^ 20)))]
  exact (sum_gaussW_le hN R.N0 (by omega)).trans (mul_le_mul_of_nonneg_left ratio I0)

/-! ## The theorem -/

theorem stepGauss : StepGauss := by
  set A : ℕ → ℝ := fun n => ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) with hA
  have Atop : Tendsto A atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 200)).comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id))
  have pw : ∀ (n r : ℕ), A n ^ r = ((2 * n : ℕ) : ℝ) ^ ((r : ℝ) / 200) := by
    intro n r
    rw [hA]
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have regime : ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → Regime (2 * n) k (A n) := by
    filter_upwards [Atop.eventually_ge_atTop 100000] with n hn k k3 kb
    refine ⟨hn, ?_, k3, ?_⟩
    · rw [pw]; norm_num
    · have h1 : (bsize n : ℝ) ≤ A n := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h2 : (k : ℝ) ≤ ((2 * bsize n : ℕ) : ℝ) := by exact_mod_cast kb
      push_cast at h2
      linarith
  have ev : ∀ n : ℕ, Even (2 * n) := fun n => even_two_mul n
  constructor
  · intro ε hε
    have t1 : Tendsto (fun x : ℝ => Real.exp (-(320 / x)) * (1 - Real.exp (-x))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => 320 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        tendsto_id
      have h2 := (Real.continuous_exp.tendsto _).comp h1.neg
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub (1:ℝ)
      simpa using h2.mul h3
    have t2 : Tendsto (fun x : ℝ => Real.exp (320 / x) + Real.exp (-(2 * x ^ 20)))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => 320 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        tendsto_id
      have h2 := (Real.continuous_exp.tendsto _).comp h1
      have h3 : Tendsto (fun x : ℝ => 2 * x ^ 20) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).const_mul_atTop two_pos
      have h4 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h3
      simpa using h2.add h4
    filter_upwards [regime,
      (t1.comp Atop).eventually_const_le (show 1 - ε < 1 by linarith),
      (t2.comp Atop).eventually_le_const (show 1 < 1 + ε by linarith)] with n R lo hi k k3 kb
    have R' := R k k3 kb
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l, u⟩ := ratio_bounds R' (ev n)
    simp only [Function.comp] at lo hi
    change |Ik (2 * n) (m + 1) / target (2 * n) (m + 1) - 1| ≤ ε
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨1, ?_⟩
    filter_upwards [regime] with n R k k3 kb
    have R' := R k k3 kb
    have h20 : A n ^ 20 = ((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
      rw [pw]; norm_num
    have hC : ((2 * n : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) = (A n ^ 20)⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), h20]
    have := exceptional R' (ev n) hC
    rwa [h20] at this

end

end OneFactorizations.GaussEstimate
