module

public import TwoFactorizations.ZeroDiscDet

/-!
# `clusterStep : ClusterStep`
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter Matrix Metric OneFactorizations.ClusterExpansion
open OneFactorizations (regs Ymat)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-! ## The site functions -/

lemma lam_bounds {x : ℂ} (hx : 2 ≤ ‖x‖) : ‖lam x‖ ≤ 1 ∧ 1 / 4 ≤ ‖lam x‖ ∧ lam x ∈ Complex.slitPlane := by
  have hxi : ‖x⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, one_div]; exact inv_anti₀ two_pos hx
  refine ⟨?_, ?_, ?_⟩
  · unfold lam
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    have := norm_add_le (1 : ℂ) x⁻¹
    rw [norm_one] at this
    linarith
  · unfold lam
    rw [norm_div, Complex.norm_two, le_div_iff₀ two_pos]
    have := norm_sub_norm_le (1 : ℂ) (-x⁻¹)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  · refine Complex.mem_slitPlane_of_norm_lt_one (z := x⁻¹) (lt_of_le_of_lt hxi (by norm_num))
      |> fun h => ?_
    have h1 := Complex.mem_slitPlane_iff.1 h
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h2 := (abs_le.1 (Complex.abs_re_le_norm x⁻¹)).1
    unfold lam
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith

lemma root_bounds {x : ℂ} (hx : 2 ≤ ‖x‖) : (lam x ^ (1 / 2 : ℂ)) ^ 2 = lam x ∧ 1 / 2 ≤ ‖lam x ^ (1 / 2 : ℂ)‖ ∧
    lam x ^ (1 / 2 : ℂ) ≠ 0 := by
  have h2 : (lam x ^ (1 / 2 : ℂ)) ^ 2 = lam x := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have h3 : 1 / 2 ≤ ‖lam x ^ (1 / 2 : ℂ)‖ := by
    have h : ‖lam x ^ (1 / 2 : ℂ)‖ ^ 2 = ‖lam x‖ := by rw [← norm_pow, h2]
    nlinarith [norm_nonneg (lam x ^ (1 / 2 : ℂ)), (lam_bounds hx).2.1]
  refine ⟨h2, h3, fun h => ?_⟩
  rw [h, norm_zero] at h3
  norm_num at h3

lemma gev_div {x : ℂ} (hx : 2 ≤ ‖x‖) {g : ℕ → ℂ} (hg : Gev 3 4 g) :
    Gev 3 8 fun m => g m / (lam x ^ (1 / 2 : ℂ)) ^ m := by
  intro m
  rw [norm_div, norm_pow]
  have h1 : (1 / 2 : ℝ) ^ m ≤ ‖lam x ^ (1 / 2 : ℂ)‖ ^ m :=
    pow_le_pow_left₀ (by norm_num) (root_bounds hx).2.1 m
  refine (div_le_div₀ ((norm_nonneg _).trans (hg m)) (hg m) (by positivity) h1).trans_eq ?_
  have e : (8 : ℝ) ^ m = 4 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  rw [e, div_pow, one_pow]
  field_simp

lemma gev_hh2 {x : ℂ} (hx : 2 ≤ ‖x‖) : Gev 3 8 (hh2 x) :=
  gev_div hx ((hseq_bound (lam_bounds hx).1).mono (by norm_num) (by norm_num) zero_le_one (by norm_num))

lemma gev_uu {x : ℂ} (hx : 2 ≤ ‖x‖) : Gev 3 8 (uu x) := by
  refine gev_div hx ?_
  rw [useq_eq]
  have hc : ‖(1 - x⁻¹) / 4‖ ≤ 1 := by
    have hxi : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
    rw [norm_div, RCLike.norm_ofNat, div_le_iff₀ (by norm_num)]
    have := norm_sub_le (1 : ℂ) x⁻¹
    rw [norm_one] at this
    linarith
  have h := ((hseq_bound (lam_bounds hx).1).mono le_rfl (show (2 : ℝ) ≤ 2 from le_rfl) zero_le_one
    zero_le_two).conv_quad one_le_two hc
  exact h.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma uu_low (x : ℂ) : uu x 0 = 1 ∧ uu x 1 = 0 ∧ uu x 2 = 0 := by
  have h1 : useq x 1 = 0 := by simp [useq, hseq]
  have h2 : useq x 2 = 0 := by
    simp only [useq, hseq, lam]
    push_cast
    ring
  refine ⟨by simp [uu, useq], ?_, ?_⟩
  · rw [uu, h1, zero_div]
  · rw [uu, h2, zero_div]

section Sums

variable {f : ℕ → ℂ} {ρ : ℝ} (hf : Gev 3 8 f) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 64)
include hf hρ0 hρ

lemma gev_term (m : ℕ) : ‖f m‖ * beta ρ m * 2 ^ m ≤ 3 * (16 * ρ) ^ m := by
  have hs : 0 < Real.sqrt m.factorial := Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf m) (beta_nonneg hρ0 _))
    (by positivity)).trans_eq ?_
  unfold beta
  rw [show (16 : ℝ) * ρ = 8 * ρ * 2 by ring, mul_pow, mul_pow]
  field_simp

lemma sum_geo {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) {c q : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (h : ∀ m, g m ≤ c * q ^ m) : Summable g ∧ ∑' m, g m ≤ 2 * c := by
  have _ := hf
  have hq1 : q < 1 := lt_of_le_of_lt hq (by norm_num)
  have h1 := (summable_geometric_of_lt_one hq0 hq1).mul_left c
  have h2 : Summable g := h1.of_nonneg_of_le hg h
  refine ⟨h2, (h2.tsum_le_tsum h h1).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [inv_le_comm₀ (by linarith) two_pos]
  linarith

lemma nn (g : ℕ → ℂ) (m : ℕ) : 0 ≤ ‖g m‖ * beta ρ m * 2 ^ m := by
  have _ := hf
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) (by positivity)

lemma sum_f : (Summable fun m => ‖f m‖ * beta ρ m * 2 ^ m) ∧ ∑' m, ‖f m‖ * beta ρ m * 2 ^ m ≤ 6 := by
  have h := sum_geo hf hρ0 hρ (nn hf hρ0 hρ f) (c := 3) (q := 16 * ρ) (by norm_num) (by positivity)
    (by linarith) (gev_term hf hρ0 hρ)
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

lemma sum_sub (h0 : f 0 = 1) (h1 : f 1 = 0) (h2 : f 2 = 0) :
    ∑' m, ‖f m - (Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m ≤ 24576 * ρ ^ 3 := by
  set g : ℕ → ℝ := fun m => ‖f m - (Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m with hg
  have hg3 : ∀ m, g (m + 3) = ‖f (m + 3)‖ * beta ρ (m + 3) * 2 ^ (m + 3) := fun m => by
    simp only [hg]
    rw [Pi.single_eq_of_ne (by omega), sub_zero]
  have hb : ∀ m, g (m + 3) ≤ (3 * (16 * ρ) ^ 3) * (16 * ρ) ^ m := fun m => by
    rw [hg3]
    refine (gev_term hf hρ0 hρ (m + 3)).trans_eq ?_
    rw [pow_add]; ring
  have h := sum_geo hf hρ0 hρ (g := fun m => g (m + 3)) (fun m => by rw [hg3]; exact nn hf hρ0 hρ f _)
    (c := 3 * (16 * ρ) ^ 3) (q := 16 * ρ) (by positivity) (by positivity) (by linarith) hb
  have hs : Summable g := (summable_nat_add_iff 3).1 h.1
  have e : ∑ m ∈ range 3, g m = 0 := by
    simp [sum_range_succ, hg, h0, h1, h2]
  rw [← hs.sum_add_tsum_nat_add 3, e, zero_add]
  exact h.2.trans_eq (by ring)

lemma der_term (m : ℕ) : ‖der f m‖ * beta ρ m * 2 ^ m ≤ 24 * (32 * ρ) ^ m := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt m.factorial := Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)
  have hs1 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 hm
  have h1 : ‖der f m‖ ≤ ((m : ℝ) + 1) * (3 * 8 ^ (m + 1) / Real.sqrt (m + 1).factorial) := by
    unfold der
    rw [norm_mul]
    refine mul_le_mul (le_of_eq ?_) (hf (m + 1)) (norm_nonneg _) hm.le
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    push_cast; ring
  have h2 : Real.sqrt (m + 1).factorial = Real.sqrt ((m : ℝ) + 1) * Real.sqrt m.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Real.sqrt_mul hm.le]
  have h3 : Real.sqrt ((m : ℝ) + 1) ≤ 2 ^ m := by
    rw [Real.sqrt_le_left (by positivity)]
    have h4 : m + 1 ≤ (2 ^ m) ^ 2 := by
      have h5 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      exact h5.trans (Nat.le_self_pow two_ne_zero _)
    exact_mod_cast h4
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (beta_nonneg hρ0 _))
    (by positivity)).trans ?_
  have e : ((m : ℝ) + 1) * (3 * 8 ^ (m + 1) / Real.sqrt (m + 1).factorial) * beta ρ m * 2 ^ m =
      24 * (16 * ρ) ^ m * Real.sqrt ((m : ℝ) + 1) := by
    unfold beta
    rw [h2, show (16 : ℝ) * ρ = 8 * ρ * 2 by ring, mul_pow, mul_pow, pow_succ]
    field_simp
    rw [Real.sq_sqrt hm.le]
    ring
  rw [e, show (32 : ℝ) * ρ = 16 * ρ * 2 by ring, mul_pow (16 * ρ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma sum_der : (Summable fun m => ‖der f m‖ * beta ρ m * 2 ^ m) ∧ ∑' m, ‖der f m‖ * beta ρ m * 2 ^ m ≤ 48 := by
  have h := sum_geo hf hρ0 hρ (nn hf hρ0 hρ (der f)) (c := 24) (q := 32 * ρ) (by norm_num) (by positivity)
    (by linarith) (der_term hf hρ0 hρ)
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

lemma sum_der_small (h1 : f 1 = 0) (h2 : f 2 = 0) : ∑' m, ‖der f m‖ * beta ρ m * 2 ^ m ≤ 49152 * ρ ^ 2 := by
  set g : ℕ → ℝ := fun m => ‖der f m‖ * beta ρ m * 2 ^ m with hg
  have hb : ∀ m, g (m + 2) ≤ (24 * (32 * ρ) ^ 2) * (32 * ρ) ^ m := fun m => by
    refine (der_term hf hρ0 hρ (m + 2)).trans_eq ?_
    rw [pow_add]; ring
  have h := sum_geo hf hρ0 hρ (g := fun m => g (m + 2)) (fun m => nn hf hρ0 hρ (der f) _)
    (c := 24 * (32 * ρ) ^ 2) (q := 32 * ρ) (by positivity) (by positivity) (by linarith) hb
  have hs : Summable g := (summable_nat_add_iff 2).1 h.1
  have e : ∑ m ∈ range 2, g m = 0 := by
    simp [sum_range_succ, hg, der, h1, h2, one_add_one_eq_two]
  rw [← hs.sum_add_tsum_nat_add 2, e, zero_add]
  exact h.2.trans_eq (by ring)

lemma adm_derder : Adm ρ (der (der f)) := by
  have h := sum_geo hf hρ0 hρ (g := fun m => ‖der (der f) m‖ * beta ρ m)
    (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) (c := 384) (q := 16 * ρ) (by norm_num)
    (by positivity) (by linarith) ?_
  · exact h.1
  intro m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hs : 0 < Real.sqrt m.factorial := Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)
  set P : ℝ := ((m : ℝ) + 1) * ((m : ℝ) + 2) with hP
  have hP0 : 0 < P := mul_pos hm1 hm2
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  have h1 : ‖der (der f) m‖ ≤ P * (3 * 8 ^ (m + 2) / Real.sqrt (m + 2).factorial) := by
    have e : der (der f) m = (((m + 1) * (m + 2) : ℕ) : ℂ) * f (m + 2) := by
      unfold der
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_natCast]
    refine mul_le_mul (le_of_eq ?_) (hf (m + 2)) (norm_nonneg _) hP0.le
    rw [hP]; push_cast; ring
  have h2 : Real.sqrt (m + 2).factorial = Real.sqrt P * Real.sqrt m.factorial := by
    have e : (((m + 2).factorial : ℕ) : ℝ) = P * m.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, hP]; push_cast; ring
    rw [e, Real.sqrt_mul hP0.le]
  have h3 : Real.sqrt P ≤ 2 * 2 ^ m := by
    rw [Real.sqrt_le_left (by positivity)]
    have h4 : (m + 1) * (m + 2) ≤ (2 * 2 ^ m) ^ 2 := by
      have h5 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have h6 : m + 2 ≤ 2 * 2 ^ m := by omega
      calc (m + 1) * (m + 2) ≤ (2 * 2 ^ m) * (2 * 2 ^ m) := Nat.mul_le_mul (by omega) h6
        _ = (2 * 2 ^ m) ^ 2 := (pow_two _).symm
    rw [hP]
    exact_mod_cast h4
  refine (mul_le_mul_of_nonneg_right h1 (beta_nonneg hρ0 _)).trans ?_
  have e : P * (3 * 8 ^ (m + 2) / Real.sqrt (m + 2).factorial) * beta ρ m =
      192 * (8 * ρ) ^ m * Real.sqrt P := by
    unfold beta
    rw [h2, mul_pow, pow_add]
    field_simp
    rw [Real.sq_sqrt hP0.le]
    ring
  rw [e, show (16 : ℝ) * ρ = 8 * ρ * 2 by ring, mul_pow (8 * ρ)]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)

end Sums

/-! ## Holomorphy in `x` -/

lemma diff_hseq {l : ℂ → ℂ} {x : ℂ} (hl : DifferentiableAt ℂ l x) (m : ℕ) :
    DifferentiableAt ℂ (fun y => hseq (l y) m) x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp only [hseq]; exact differentiableAt_const _
    | 1 => simp only [hseq]; exact differentiableAt_const _
    | m + 2 =>
      simp only [hseq]
      exact ((ih (m + 1) (by omega)).neg.add (hl.mul (ih m (by omega)))).div_const _

lemma diff_lam {x : ℂ} (hx : x ≠ 0) : DifferentiableAt ℂ lam x := by
  unfold lam
  exact ((differentiableAt_const (1 : ℂ)).add (differentiableAt_inv hx)).div_const 2

lemma diff_site {x : ℂ} (hx : 2 ≤ ‖x‖) (m : ℕ) :
    DifferentiableAt ℂ (fun y => uu y m) x ∧ DifferentiableAt ℂ (fun y => hh2 y m) x := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  have hl := diff_lam hx0
  have hr : DifferentiableAt ℂ (fun y => (lam y ^ (1 / 2 : ℂ)) ^ m) x :=
    (hl.cpow (differentiableAt_const _) (lam_bounds hx).2.2).pow m
  have hr0 := pow_ne_zero m (root_bounds hx).2.2
  have huse : DifferentiableAt ℂ (fun y => useq y m) x := by
    have hi : DifferentiableAt ℂ (fun y : ℂ => (1 - y⁻¹) / 4) x :=
      ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_inv hx0)).div_const 4
    match m with
    | 0 => simp only [useq]; exact differentiableAt_const _
    | 1 => simp only [useq]; exact (diff_hseq hl 1).add (diff_hseq hl 0)
    | m + 2 =>
      simp only [useq]
      exact ((diff_hseq hl _).add (diff_hseq hl _)).add (hi.mul (diff_hseq hl _))
  exact ⟨huse.div hr hr0, (diff_hseq hl m).div hr hr0⟩

/-- A two-field expectation with holomorphic covariance and site functions. -/
lemma E_diff (Γ : ℂ → Fin N → Fin N → ℂ) (hsym : ∀ x a b, Γ x a b = Γ x b a) (φ : ℂ → Fin N → ℕ → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hd : ∀ a b, DifferentiableOn ℂ (fun x => Γ x a b) U)
    (hφd : ∀ a m, DifferentiableOn ℂ (fun x => φ x a m) U) {δ ρ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ x ∈ U, Bd (Γ x) δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (hρ0 : 0 ≤ ρ)
    (M : Fin N → ℕ → ℂ) (hM : ∀ a, Adm ρ (M a)) (hle : ∀ x ∈ U, ∀ a m, ‖φ x a m‖ ≤ ‖M a m‖) :
    DifferentiableOn ℂ (fun x => E (Γ x) (φ x)) U := by
  unfold E
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_weights hρ0 hM) (fun p => ?_) hU
    fun p x hx => ?_
  · exact (DifferentiableOn.fun_finsetProd fun a _ => hφd a (p a)).mul (haf_diff Γ hsym hd p)
  · refine (norm_term_le hδ (hbd x hx) hρ (φ x) p).trans (prod_le_prod₀ (fun a _ =>
      mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) fun a _ => ?_)
    exact mul_le_mul_of_nonneg_right (hle x hx a _) (beta_nonneg hρ0 _)

lemma diff_cf {x : ℂ} (h : x - 1 ≠ 0) : DifferentiableAt ℂ (fun y : ℂ => 2 * (y + 1) / (y - 1) ^ 2) x :=
  by
  have h1 : DifferentiableAt ℂ (fun y : ℂ => 2 * (y + 1)) x := by fun_prop
  have h2 : DifferentiableAt ℂ (fun y : ℂ => (y - 1) ^ 2) x := by fun_prop
  exact h1.div h2 (pow_ne_zero 2 h)

/-! ## The assembly at fixed `n` -/

set_option maxHeartbeats 2000000 in
lemma cluster_core (Ym' : Matrix (Fin N) (Fin N) ℂ) (hYsym : Ym'ᵀ = Ym') (G : SimpleGraph (Fin N)) (p : ℝ)
    (t : ℂ) (hYm : ∀ a b, Ym' a b = (Ymat G p a b : ℂ)) (hN : 12 ≤ N) (T w ρ L : ℝ) (K : ℕ) (hT : 1 ≤ T)
    (ht : ‖t‖ ≤ T) (hYn : T * ‖Ym'‖ * 17 ≤ w * N) (hw0 : 0 < w) (hw1 : w ≤ 1 / 2)
    (hYrow : ∀ a, ∑ b, ‖Ym' a b‖ ≤ 2 * N) (Lz : ℝ) (hLz0 : 0 ≤ Lz)
    (hCrow : ∀ x : ℂ, (N : ℝ) / 3 < ‖x‖ → ∀ a, ∑ b, ‖Cmat G p t x a b‖ ≤ Lz)
    (hρ : ρ = Real.sqrt (6 * w)) (hρ1 : ρ ≤ 1 / 64)
    (hL : (∑ i ∈ range K, (32 * T) ^ (i + 1)) + Real.sqrt N * w ^ K * (2 * w) ≤ L)
    (hc1 : 196608 * L * ρ ≤ 1) (hc2 : 2304 * L * Lz ≤ ρ) (hc3 : 72 * Lz ≤ 1 / 4) :
    ∃ F : ℂ → ℂ, ∀ x : ℂ, (N : ℝ) / 2 ≤ ‖x‖ → DifferentiableAt ℂ F x ∧
      Rfun G p t x = Complex.exp (F x) ∧ ‖F x‖ ≤ N * (w + 3 / 2 * (24576 * ρ ^ 3 + 72 * Lz)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN12 : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.2 (by linarith)
  set δ := 2 * w with hδd
  have hδ : 0 < δ := by positivity
  have hρδ : Real.sqrt (Real.exp 1 * δ) ≤ ρ := by
    rw [hρ]
    refine Real.sqrt_le_sqrt ?_
    have := Real.exp_one_lt_d9
    rw [hδd]
    nlinarith
  set U : Set ℂ := {x | (N : ℝ) / 3 < ‖x‖} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU4 : ∀ x ∈ U, 4 ≤ ‖x‖ := fun x hx => by
    have : (N : ℝ) / 3 < ‖x‖ := hx
    linarith
  have hx1 : ∀ x ∈ U, x - 1 ≠ 0 := fun x hx h => by
    have h1 : x = 1 := sub_eq_zero.1 h
    have := hU4 x hx
    rw [h1, norm_one] at this
    linarith
  have hx0 : ∀ x ∈ U, x ≠ 0 := fun x hx h => by
    have := hU4 x hx
    rw [h, norm_zero] at this
    linarith
  set cf : ℂ → ℂ := fun x => 2 * (x + 1) / (x - 1) ^ 2 with hcf
  have hcfn : ∀ x ∈ U, ‖cf x‖ ≤ 16 / N := by
    intro x hx
    have h3 : (N : ℝ) / 3 < ‖x‖ := hx
    have h4 := hU4 x hx
    have h1 : ‖x + 1‖ ≤ ‖x‖ + 1 := by simpa using norm_add_le x 1
    have h2 : ‖x‖ - 1 ≤ ‖x - 1‖ := by simpa using norm_sub_norm_le x 1
    rw [hcf]
    dsimp only
    rw [norm_div, norm_mul, norm_pow, Complex.norm_two]
    have h5 : (0 : ℝ) < ‖x‖ - 1 := by linarith
    have h6 : (‖x‖ - 1) ^ 2 ≤ ‖x - 1‖ ^ 2 := pow_le_pow_left₀ h5.le h2 2
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h6) hN0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (by norm_num))
    have h7 : (N : ℝ) ≤ 3 * ‖x‖ := by linarith
    have h8 := mul_le_mul h7 h1 (norm_nonneg _) (by positivity)
    nlinarith [h8, mul_nonneg h5.le (sub_nonneg.2 h4)]
  set B : Matrix (Fin N) (Fin N) ℂ := t • Ym' with hB
  have hWm : ∀ x, Wmat G p t x = cf x • B := by
    intro x
    ext a b
    simp only [Wmat, of_apply, hB, hcf, Matrix.smul_apply, smul_eq_mul, hYm]
    ring
  have hBsym : Bᵀ = B := by rw [hB, Matrix.transpose_smul, hYsym]
  set R : ℝ := 17 / N with hR
  have hR0 : 0 < R := by positivity
  set β0 : ℝ := w / R with hβ0
  have hRβ : w = R * β0 := by rw [hβ0]; field_simp
  have hBn : ‖B‖ ≤ β0 := by
    rw [hB, norm_smul]
    refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
    rw [hβ0, hR, div_div_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 17)]
    have : 0 ≤ T * ‖Ym'‖ := mul_nonneg (by linarith) (norm_nonneg _)
    linarith
  have hβ00 : 0 ≤ β0 := (norm_nonneg _).trans hBn
  -- the determinant factor
  obtain ⟨k, hkd, hk⟩ := det_log B hBsym β0 hBn R w ρ hR0 hRβ hw0 hw1 hρ (by linarith)
  have hcfR : ∀ x ∈ U, cf x ∈ ball (0 : ℂ) R := fun x hx => by
    rw [mem_ball_zero_iff, hR]
    refine (hcfn x hx).trans_lt ?_
    exact (div_lt_div_iff_of_pos_right hN0).2 (by norm_num)
  -- the covariance
  have hWn : ∀ x ∈ U, ‖Wmat G p t x‖ ≤ w := fun x hx => by
    rw [hWm, norm_smul]
    refine (mul_le_mul (hcfn x hx) hBn (norm_nonneg _) (by positivity)).trans ?_
    have e : 16 / (N : ℝ) * β0 = 16 / 17 * w := by
      rw [hRβ, hR]; field_simp
    rw [e]
    linarith
  have hunit : ∀ x ∈ U, IsUnit (1 + Wmat G p t x) := fun x hx => by
    have h : ‖-(Wmat G p t x)‖ < 1 := by rw [norm_neg]; linarith [hWn x hx]
    have := isUnit_one_sub_of_norm_lt_one h
    rwa [sub_neg_eq_add] at this
  set Tm : ℂ → Matrix (Fin N) (Fin N) ℂ := fun x => Ring.inverse (1 + Wmat G p t x) * Wmat G p t x with hTm
  have hTeq : ∀ x ∈ U, (1 + Wmat G p t x) * Tm x = Wmat G p t x := fun x hx =>
    Ring.mul_inverse_cancel_left _ _ (hunit x hx)
  have hfix : ∀ x ∈ U, Tm x = Wmat G p t x + (-Wmat G p t x) * Tm x := fun x hx => by
    have := hTeq x hx
    rw [add_mul, one_mul] at this
    rw [neg_mul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq this
  have hTn : ∀ x ∈ U, ‖Tm x‖ ≤ δ := fun x hx => by
    have h2 : ‖Tm x‖ ≤ w + w * ‖Tm x‖ := by
      conv_lhs => rw [hfix x hx]
      refine (norm_add_le _ _).trans (add_le_add (hWn x hx) ((norm_mul_le _ _).trans ?_))
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right (hWn x hx) (norm_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right hw1 (norm_nonneg (Tm x))
    rw [hδd]
    linarith
  have hWt : ∀ x, (Wmat G p t x)ᵀ = Wmat G p t x := fun x => by
    rw [hWm, Matrix.transpose_smul, hBsym]
  have hTsym : ∀ x ∈ U, (Tm x)ᵀ = Tm x := fun x hx => by
    set Wm := Wmat G p t x with hWmd
    have h2 : (Tm x)ᵀ * (1 + Wm) = Wm := by
      have hs1 : (1 + Wm)ᵀ = 1 + Wm := by rw [Matrix.transpose_add, Matrix.transpose_one, hWt]
      calc (Tm x)ᵀ * (1 + Wm) = (Tm x)ᵀ * (1 + Wm)ᵀ := by rw [hs1]
        _ = ((1 + Wm) * Tm x)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = Wm := by rw [hTeq x hx, hWt]
    have h3 : (1 + Wm) * Wm = Wm * (1 + Wm) := by rw [add_mul, mul_add, one_mul, mul_one]
    have h4 : Tm x * (1 + Wm) = Wm := by
      apply (hunit x hx).mul_left_cancel
      rw [← mul_assoc, hTeq x hx, h3]
    exact (hunit x hx).mul_right_cancel (h2.trans h4.symm)
  have hGsym : ∀ x a b, Gam G p t x a b = Gam G p t x b a := fun x a b => by
    unfold Gam; rw [add_comm]
  have hGam : ∀ x ∈ U, Gam G p t x = fun a b => Tm x a b := fun x hx => by
    funext a b
    have : Tm x b a = Tm x a b := congrFun (congrFun (hTsym x hx) a) b
    unfold Gam
    change (Tm x a b + Tm x b a) / 2 = Tm x a b
    rw [this, add_self_div_two]
  have hGbd : ∀ x ∈ U, Bd (Gam G p t x) δ := fun x hx => by
    rw [hGam x hx]; exact bd_of_norm _ (hTn x hx)
  have hGrow : ∀ x ∈ U, ∀ c, ∑ d, ‖Gam G p t x c d‖ ≤ L := by
    intro x hx c
    rw [hGam x hx]
    set Ω := Wmat G p t x with hΩ
    have hΩrow : ∀ a, ∑ b, ‖Ω a b‖ ≤ 32 * T := fun a => by
      have e : ∀ b, ‖Ω a b‖ = ‖cf x‖ * ‖t‖ * ‖Ym' a b‖ := fun b => by
        rw [hΩ, hWm, hB]
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      simp only [e, ← mul_sum]
      refine (mul_le_mul (mul_le_mul (hcfn x hx) ht (norm_nonneg _) (by positivity)) (hYrow a)
        (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (by positivity) (by linarith))).trans_eq ?_
      field_simp
      ring
    have hΩrow' : ∀ a, ∑ b, ‖(-Ω) a b‖ ≤ 32 * T := fun a => by
      simpa only [Matrix.neg_apply, norm_neg] using hΩrow a
    have hex := expand Ω (Tm x) (hfix x hx) K
    have hentry : ∀ d, ‖Tm x c d‖ ≤ (∑ i ∈ range K, ‖((-Ω) ^ i * Ω) c d‖) + ‖((-Ω) ^ K * Tm x) c d‖ := by
      intro d
      conv_lhs => rw [hex]
      rw [Matrix.add_apply, Matrix.sum_apply]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    refine (sum_le_sum fun d _ => hentry d).trans (le_trans ?_ hL)
    rw [sum_add_distrib, sum_comm]
    refine add_le_add (sum_le_sum fun i _ => row_pow _ _ (by positivity) hΩrow' hΩrow i c) ?_
    refine (row_le_norm _ c).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h1 : ‖(-Ω) ^ K * Tm x‖ ≤ ‖(-Ω) ^ K‖ * ‖Tm x‖ := norm_mul_le _ _
    have h2 : ‖(-Ω) ^ K‖ ≤ w ^ K := by
      rcases Nat.eq_zero_or_pos K with h0 | h0
      · subst h0
        rw [pow_zero, pow_zero]
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        exact norm_one.le
      · refine (norm_pow_le' _ h0).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ K)
        rw [norm_neg]; exact hWn x hx
    exact h1.trans (mul_le_mul h2 (hTn x hx) (norm_nonneg _) (pow_nonneg hw0.le _))
  -- the Gram data of the second field
  have hCsym : ∀ x a b, Cmat G p t x a b = Cmat G p t x b a := fun x a b => by
    unfold Cmat
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), OneFactorizations.ClusterExpansion.Ymat_symm G p a b]
  have hCd : ∀ x a, Cmat G p t x a a = 0 := fun x a => by
    unfold Cmat
    rw [if_pos rfl]
  have hρ64 : ρ ^ 3 ≤ (1 / 64) ^ 3 := pow_le_pow_left₀ hρ0.le hρ1 3
  have hL0 : 0 ≤ L := le_trans (add_nonneg (sum_nonneg fun _ _ => by positivity)
    (by positivity)) hL
  -- the data of the cluster estimate
  have hx2 : ∀ x ∈ U, 2 ≤ ‖x‖ := fun x hx => le_trans (by norm_num) (hU4 x hx)
  set S : ∀ x ∈ U, Setup2 N := fun x hx =>
    { Γ := Gam G p t x
      u := uu x
      δ := δ
      ρ := ρ
      L := L
      B := 49152 * ρ ^ 2
      θ := 24576 * ρ ^ 3
      symm := hGsym x
      bd := hGbd x hx
      δ_pos := hδ
      ρ_ge := hρδ
      ρ_pos := hρ0
      row := hGrow x hx
      u_zero := (uu_low x).1
      u_sum := (sum_f (gev_uu (hx2 x hx)) hρ0.le hρ1).1
      b_sum := (sum_der (gev_uu (hx2 x hx)) hρ0.le hρ1).1
      b_adm := adm_derder (gev_uu (hx2 x hx)) hρ0.le hρ1
      u_small := sum_sub (gev_uu (hx2 x hx)) hρ0.le hρ1 (uu_low x).1 (uu_low x).2.1 (uu_low x).2.2
      θ_le := by norm_num at hρ64 ⊢; linarith
      b_small := sum_der_small (gev_uu (hx2 x hx)) hρ0.le hρ1 (uu_low x).2.1 (uu_low x).2.2
      LB := by
        have := mul_le_mul_of_nonneg_right hc1 hρ0.le
        have h0 : 0 ≤ L * ρ ^ 2 := by positivity
        linear_combination this + 98304 * h0
      C := Cmat G p t x
      h := hh2 x
      Lz := Lz
      H := 6
      H' := 48
      C_symm := hCsym x
      C_diag := hCd x
      C_row := hCrow x hx
      Lz_pos := hLz0
      h_sum := (sum_f (gev_hh2 (hx2 x hx)) hρ0.le hρ1).1
      h_le := (sum_f (gev_hh2 (hx2 x hx)) hρ0.le hρ1).2
      dh_sum := (sum_der (gev_hh2 (hx2 x hx)) hρ0.le hρ1).1
      dh_le := (sum_der (gev_hh2 (hx2 x hx)) hρ0.le hρ1).2
      dh_adm := adm_derder (gev_hh2 (hx2 x hx)) hρ0.le hρ1
      small := by norm_num at hρ64 ⊢; linarith
      small' := by
        have h1 := mul_le_mul_of_nonneg_right hc1 hρ0.le
        have h0 : 0 ≤ L * ρ ^ 2 := by positivity
        linear_combination h1 / 2 + hc2 / 2 } with hS
  set X : Finset (Fin N) → ℂ → ℂ := fun V x => ∑ A ∈ V.powerset,
    haf (Cmat G p t x) (ind A) * E (Gam G p t x) (phiT (uu x) (hh2 x) V A 0) with hX
  have hXS : ∀ x (hx : x ∈ U) V, (S x hx).X V = X V x := fun x hx V => rfl
  have hXne : ∀ x ∈ U, ∀ V, X V x ≠ 0 := fun x hx V => hXS x hx V ▸ (S x hx).X_ne_zero V
  have hXr : ∀ x ∈ U, ∀ V : Finset (Fin N), ∀ a ∈ V,
      ‖X V x - X (V.erase a) x‖ ≤ (24576 * ρ ^ 3 + 72 * Lz) * ‖X (V.erase a) x‖ := by
    intro x hx V a ha
    have h := (S x hx).X_ratio V a ha
    rw [hXS x hx, hXS x hx] at h
    refine h.trans_eq ?_
    change (24576 * ρ ^ 3 + 2 * Lz * 6 ^ 2) * _ = _
    ring
  -- holomorphy
  have hxd : ∀ a b, DifferentiableOn ℂ (fun x => Gam G p t x a b) U := by
    have hWd : DifferentiableOn ℂ (fun x => Wmat G p t x) U := by
      intro x hx
      refine DifferentiableAt.differentiableWithinAt ?_
      have hc : DifferentiableAt ℂ cf x := diff_cf (hx1 x hx)
      rw [show (fun x => Wmat G p t x) = fun x => cf x • B from funext hWm]
      exact hc.smul_const B
    have hTd : ∀ a b, DifferentiableOn ℂ (fun x => Tm x a b) U := by
      intro a b x hx
      refine DifferentiableAt.differentiableWithinAt ?_
      have hW' : DifferentiableAt ℂ (fun x => Wmat G p t x) x := hWd.differentiableAt (hUo.mem_nhds hx)
      have hA : DifferentiableAt ℂ (fun x => 1 + Wmat G p t x) x := hW'.const_add 1
      have hinv : DifferentiableAt ℂ (fun x => Ring.inverse (1 + Wmat G p t x)) x := by
        have hi : DifferentiableAt ℂ Ring.inverse (1 + Wmat G p t x) :=
          differentiableAt_inverse (𝕜 := ℂ) (hunit x hx)
        exact DifferentiableAt.comp (f := fun x => 1 + Wmat G p t x) x hi hA
      have h : DifferentiableAt ℂ Tm x := hinv.mul hW'
      exact ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.differentiableAt).comp x h
    intro a b
    exact (hTd a b).congr fun x hx => by rw [hGam x hx]
  have hCdiff : ∀ a b, DifferentiableOn ℂ (fun x => Cmat G p t x a b) U := by
    intro a b x hx
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold Cmat
    split_ifs
    · exact differentiableAt_const _
    · have h2 : DifferentiableAt ℂ (fun y : ℂ => (y - 1) ^ 2) x := by fun_prop
      have h3 : DifferentiableAt ℂ (fun y : ℂ => (2 : ℂ) / (y - 1) ^ 2) x :=
        (differentiableAt_const (2 : ℂ)).div h2 (pow_ne_zero 2 (hx1 x hx))
      exact h3.neg.mul_const _
  set f0 : ℕ → ℂ := fun m => ((3 * 8 ^ m / Real.sqrt m.factorial : ℝ) : ℂ) with hf0
  have hf0n : ∀ m, ‖f0 m‖ = 3 * 8 ^ m / Real.sqrt m.factorial := fun m => by
    rw [hf0]; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hf0g : Gev 3 8 f0 := fun m => (hf0n m).le
  have hXd : ∀ V, DifferentiableOn ℂ (X V) U := by
    intro V
    refine DifferentiableOn.fun_sum fun A _ => (haf_diff _ hCsym hCdiff _).mul ?_
    have hadm0 : Adm ρ f0 := (sum_f hf0g hρ0.le hρ1).1.of_nonneg_of_le
      (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _)) fun m =>
        le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _)) (one_le_pow₀ one_le_two)
    refine E_diff (fun x => Gam G p t x) hGsym (fun x => phiT (uu x) (hh2 x) V A 0) hUo hxd
      (fun a m x hx => ?_) hδ hGbd hρδ hρ0.le
      (fun a => if a ∈ A then f0 else if a ∈ V then f0 else Pi.single 0 1) (fun a => ?_)
      fun x hx a m => ?_
    · refine DifferentiableAt.differentiableWithinAt ?_
      unfold phiT
      split_ifs
      exacts [(diff_site (hx2 x hx) m).2, (diff_site (hx2 x hx) m).1, differentiableAt_const _]
    · split_ifs
      exacts [hadm0, hadm0, Adm_single _ _]
    · unfold phiT
      split_ifs
      · exact (gev_hh2 (hx2 x hx) m).trans_eq (hf0n m).symm
      · exact (gev_uu (hx2 x hx) m).trans_eq (hf0n m).symm
      · exact le_rfl
  -- the logarithm, one site at a time
  set V : ℕ → Finset (Fin N) := fun i => univ.filter fun a => a.val < i with hV
  set ℓ : ℕ → ℂ → ℂ := fun i x => Complex.log (X (V (i + 1)) x / X (V i) x) with hℓ
  have hratio : ∀ x ∈ U, ∀ i ∈ range N,
      ‖X (V (i + 1)) x / X (V i) x - 1‖ ≤ 24576 * ρ ^ 3 + 72 * Lz := by
    intro x hx i hi
    rw [mem_range] at hi
    have hmem : (⟨i, hi⟩ : Fin N) ∈ V (i + 1) := by simp [hV]
    have he : (V (i + 1)).erase ⟨i, hi⟩ = V i := by
      ext a
      simp only [hV, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
      omega
    have h := hXr x hx _ _ hmem
    rw [he] at h
    have h0 := hXne x hx (V i)
    rw [div_sub_one h0, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
    exact h
  have hsmall : 24576 * ρ ^ 3 + 72 * Lz ≤ 1 / 2 := by norm_num at hρ64 ⊢; linarith
  have hprod : ∀ x ∈ U, ∀ m, m ≤ N → Complex.exp (∑ i ∈ range m, ℓ i x) = X (V m) x := by
    intro x hx m
    induction m with
    | zero =>
      intro _
      have : V 0 = ∅ := by simp [hV]
      rw [sum_range_zero, Complex.exp_zero, this]
      have h1 : E (Gam G p t x) (phiT (uu x) (hh2 x) ∅ ∅ 0) = 1 := by
        unfold E
        rw [tsum_eq_single 0]
        · simp [phiT, haf_zero]
        · intro n hn
          obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
          have : phiT (uu x) (hh2 x) ∅ ∅ 0 a (n a) = 0 := by
            simp only [phiT, Finset.notMem_empty, if_false]
            exact Pi.single_eq_of_ne ha _
          rw [prod_eq_zero (mem_univ a) this, zero_mul]
      have h2 : haf (Cmat G p t x) (ind (∅ : Finset (Fin N))) = 1 := by
        have : ind (∅ : Finset (Fin N)) = 0 := by funext y; simp [ind]
        rw [this, haf_zero]
      simp only [hX, powerset_empty, sum_singleton, h1, h2, one_mul]
    | succ m ih =>
      intro hm
      rw [sum_range_succ, Complex.exp_add, ih (by omega), hℓ]
      dsimp only
      rw [Complex.exp_log (div_ne_zero (hXne x hx _) (hXne x hx _)), mul_div_cancel₀ _ (hXne x hx _)]
  refine ⟨fun x => k (cf x) + ∑ i ∈ range N, ℓ i x, fun x hx => ?_⟩
  have hxU : x ∈ U := by
    change (N : ℝ) / 3 < ‖x‖
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hc : DifferentiableAt ℂ cf x := diff_cf (hx1 x hxU)
    refine ((hkd _ (hcfR x hxU)).comp x hc).add (DifferentiableAt.fun_sum fun i hi => ?_)
    have hd : ∀ A, DifferentiableAt ℂ (X A) x := fun A => (hXd A).differentiableAt (hUo.mem_nhds hxU)
    refine ((hd _).div (hd _) (hXne x hxU _)).clog ?_
    have h := Complex.mem_slitPlane_of_norm_lt_one (z := X (V (i + 1)) x / X (V i) x - 1)
      (lt_of_le_of_lt (hratio x hxU i hi) (lt_of_le_of_lt hsmall (by norm_num)))
    rwa [add_sub_cancel] at h
  · have hVN : V N = univ := by
      ext a; simp [hV]
    rw [Complex.exp_add, ← (hk _ (hcfR x hxU)).1, hprod x hxU N le_rfl, hVN]
    have e : (fun a b => Wmat G p t x a b) = fun a b => cf x * B a b := by
      funext a b
      rw [hWm]; rfl
    unfold Rfun
    rw [e]
    rfl
  · have h1 : ∀ i ∈ range N, ‖ℓ i x‖ ≤ 3 / 2 * (24576 * ρ ^ 3 + 72 * Lz) := by
      intro i hi
      have h := hratio x hxU i hi
      have h2 := Complex.norm_log_one_add_half_le_self (h.trans hsmall)
      rw [add_sub_cancel] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    refine (norm_add_le _ _).trans ?_
    have h3 := (norm_sum_le (range N) fun i => ℓ i x).trans (sum_le_sum h1)
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    refine (add_le_add (hk _ (hcfR x hxU)).2 h3).trans_eq ?_
    ring

/-! ## The bounds on the data -/

lemma Cmat_row {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hn : 12 ≤ n) {G : SimpleGraph (Fin (2 * n + 1))}
    (hG : G ∈ regs (2 * n + 1) (2 * j)) (t x : ℂ) (T : ℝ) (hT : 1 ≤ T) (ht : ‖t‖ ≤ T)
    (hx : ((2 * n + 1 : ℕ) : ℝ) / 3 < ‖x‖) (a : Fin (2 * n + 1)) :
    ∑ b, ‖Cmat G (pdens n j) t x a b‖ ≤ 192 * T ^ 2 / j := by
  set M : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hM
  have hM25 : 25 ≤ M := by rw [hM]; exact_mod_cast (by omega : 25 ≤ 2 * n + 1)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hMn : M = 2 * n + 1 := by rw [hM]; push_cast; ring
  have hc : ‖(2 : ℂ) / (x - 1) ^ 2‖ ≤ 32 / M ^ 2 := by
    have h1 : ‖x‖ - 1 ≤ ‖x - 1‖ := by simpa using norm_sub_norm_le x 1
    have h2 : M / 4 ≤ ‖x - 1‖ := by linarith
    have h3 : (M / 4) ^ 2 ≤ ‖x - 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [norm_div, norm_pow, Complex.norm_two]
    refine (div_le_div_of_nonneg_left zero_le_two (by positivity) h3).trans_eq ?_
    field_simp
    ring
  set e : ℝ := 2 * T * n / j with he
  have hTn : T * 1 ≤ T * (n / j) := mul_le_mul_of_nonneg_left ((one_le_div hj0).2 hjn') (by linarith)
  have hee : ∀ b, ‖1 + t * (Ymat G (pdens n j) a b : ℂ)‖ ^ 2 ≤
      (if G.Adj a b then e ^ 2 else 0) + (2 * T) ^ 2 := by
    intro b
    have key : ∀ y : ℝ, ∀ c : ℝ, |y| ≤ c → 1 + T * c ≤ e → ‖1 + t * (y : ℂ)‖ ≤ e := by
      intro y c hy h
      refine (norm_add_le _ _).trans (le_trans ?_ h)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul ht hy (abs_nonneg _) (by linarith))
    have small : ∀ y : ℝ, |y| ≤ 1 → ‖1 + t * (y : ℂ)‖ ≤ 2 * T := by
      intro y hy
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul ht hy (abs_nonneg _) (by linarith : (0 : ℝ) ≤ T)
      linarith
    by_cases h : G.Adj a b
    · rw [if_pos h]
      have hab : a ≠ b := G.ne_of_adj h
      have hy : Ymat G (pdens n j) a b = n / j - 1 := by
        unfold Ymat pdens
        rw [if_neg hab, if_pos h, inv_div]
      have h1 : (1 : ℝ) ≤ n / j := (one_le_div hj0).2 hjn'
      have h2 : ‖1 + t * (Ymat G (pdens n j) a b : ℂ)‖ ≤ e := by
        refine key _ (n / j - 1) (by rw [hy, abs_of_nonneg (by linarith)]) ?_
        have e2 : e = 2 * (T * (n / j)) := by rw [he]; ring
        rw [e2]
        linarith
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h0 : 0 ≤ (2 * T) ^ 2 := sq_nonneg _
      linarith
    · rw [if_neg h, zero_add]
      refine pow_le_pow_left₀ (norm_nonneg _) (small _ ?_) 2
      unfold Ymat
      split_ifs <;> simp
  have hterm : ∀ b, ‖Cmat G (pdens n j) t x a b‖ ≤
      32 / M ^ 2 * ((if G.Adj a b then e ^ 2 else 0) + (2 * T) ^ 2) := by
    intro b
    unfold Cmat
    by_cases hab : a = b
    · rw [if_pos hab, norm_zero]
      exact mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> positivity) (by positivity))
    · rw [if_neg hab, norm_mul, norm_neg, norm_pow]
      exact mul_le_mul hc (hee b) (by positivity) (by positivity)
  have hdeg : (univ.filter (G.Adj a)).card = 2 * j := by
    have := (mem_regs.1 hG) a
    convert this
  refine (sum_le_sum fun b _ => hterm b).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, hdeg,
    card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← hM]
  have h1 : ((2 * j : ℕ) : ℝ) * e ^ 2 ≤ 2 * T ^ 2 * M ^ 2 / j := by
    have e1 : ((2 * j : ℕ) : ℝ) * e ^ 2 = 8 * T ^ 2 * n ^ 2 / j := by
      rw [he]; push_cast; field_simp; ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hj0.le
    have h : (2 * (n : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * T ^ 2 by positivity)
    linear_combination this
  have h2 : M * (2 * T) ^ 2 ≤ 4 * T ^ 2 * M ^ 2 / j := by
    rw [le_div_iff₀ hj0]
    have h : (j : ℝ) ≤ M := by linarith
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 * T ^ 2 * M by positivity)
    linear_combination this
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq ?_
  field_simp
  ring

lemma Y_row {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) {G : SimpleGraph (Fin (2 * n + 1))}
    (hG : G ∈ regs (2 * n + 1) (2 * j)) (a : Fin (2 * n + 1)) :
    ∑ b, ‖Ym G (pdens n j) a b‖ ≤ 2 * ((2 * n + 1 : ℕ) : ℝ) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hr : (1 : ℝ) ≤ n / j := (one_le_div hj0).2 hjn'
  have hdeg : (univ.filter (G.Adj a)).card = 2 * j := by
    have := (mem_regs.1 hG) a
    convert this
  have h1 : ∀ b, ‖Ym G (pdens n j) a b‖ ≤ (if G.Adj a b then (n : ℝ) / j - 2 else 0) + 1 := by
    intro b
    simp only [Ym, of_apply, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : G.Adj a b
    · have hy : Ymat G (pdens n j) a b = n / j - 1 := by
        unfold Ymat pdens
        rw [if_neg (G.ne_of_adj h), if_pos h, inv_div]
      rw [if_pos h, hy, abs_of_nonneg (by linarith)]
      linarith
    · rw [if_neg h, zero_add]
      unfold Ymat
      split_ifs <;> simp
  refine (sum_le_sum fun b _ => h1 b).trans ?_
  rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, hdeg, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have e : ((2 * j : ℕ) : ℝ) * ((n : ℝ) / j - 2) = 2 * n - 4 * j := by
    push_cast; field_simp; ring
  rw [e]
  push_cast
  linarith

set_option maxHeartbeats 1000000 in
theorem clusterStep : ClusterStep := by
  intro δ hδ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 500 := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = K * 32 ^ K := ⟨_, rfl⟩
  have hpow : ∀ a : ℝ, a < 0 → ∀ c : ℝ, ∀ s > (0 : ℝ), ∀ᶠ y : ℝ in atTop, c * y ^ a ≤ s := by
    intro a ha c s hs
    have h := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).const_mul c
    rw [neg_neg, mul_zero] at h
    exact h.eventually_le_const hs
  have hbig : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧
      34 * y ^ (etaZ - 1 / 3) ≤ 1 / 2 ∧
      Real.sqrt 204 * y ^ ((etaZ - 1 / 3) / 2) ≤ 1 / 64 ∧
      196608 * Real.sqrt 204 * y ^ (1 / 20 + (etaZ - 1 / 3) / 2) ≤ 1 ∧
      2304 * 192 / Real.sqrt 204 * y ^ (1 / 20 + (2 * etaZ - 1) - (etaZ - 1 / 3) / 2) ≤ 1 ∧
      72 * 192 * y ^ (2 * etaZ - 1) ≤ 1 / 4 ∧
      C0 + 1 ≤ y ^ (1 / 40 : ℝ) ∧
      2 ^ 101 * 34 ^ 501 * y ^ (100 + (etaZ - 1 / 3) * 501) ≤ 1 ∧
      34 * y ^ (etaZ - 1 / 3) ≤ δ / 2 ∧
      36864 * Real.sqrt 204 ^ 3 * y ^ ((etaZ - 1 / 3) / 2 * 3) ≤ δ / 4 ∧
      108 * 192 * y ^ (2 * etaZ - 1) ≤ δ / 4 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hpow (etaZ - 1 / 3) (by norm_num [etaZ]) 34 (1 / 2) (by norm_num),
      hpow ((etaZ - 1 / 3) / 2) (by norm_num [etaZ]) (Real.sqrt 204) (1 / 64) (by norm_num),
      hpow (1 / 20 + (etaZ - 1 / 3) / 2) (by norm_num [etaZ]) (196608 * Real.sqrt 204) 1 one_pos,
      hpow (1 / 20 + (2 * etaZ - 1) - (etaZ - 1 / 3) / 2) (by norm_num [etaZ])
        (2304 * 192 / Real.sqrt 204) 1 one_pos,
      hpow (2 * etaZ - 1) (by norm_num [etaZ]) (72 * 192) (1 / 4) (by norm_num),
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_ge_atTop (C0 + 1),
      hpow (100 + (etaZ - 1 / 3) * 501) (by norm_num [etaZ]) (2 ^ 101 * 34 ^ 501) 1 one_pos,
      hpow (etaZ - 1 / 3) (by norm_num [etaZ]) 34 (δ / 2) (by positivity),
      hpow ((etaZ - 1 / 3) / 2 * 3) (by norm_num [etaZ]) (36864 * Real.sqrt 204 ^ 3) (δ / 4) (by positivity),
      hpow (2 * etaZ - 1) (by norm_num [etaZ]) (108 * 192) (δ / 4) (by positivity)]
      with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨y0, hy0⟩ := eventually_atTop.1 hbig
  have hb : ∀ᶠ n in atTop, y0 ≤ (bsize n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_bsize).eventually_ge_atTop y0
  filter_upwards [hb, eventually_ge_atTop 12] with n hbn hn12 j hj hjn G hG hNB t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hy0 (j : ℝ) (hbn.trans (by exact_mod_cast hj))
  set y : ℝ := (j : ℝ) with hy
  have hy0' : 0 < y := lt_of_lt_of_le one_pos h1
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := hy0'
    exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * n + 1 := ⟨_, rfl⟩
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set T : ℝ := y ^ etaZ with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow h1 (by norm_num [etaZ])
  set w : ℝ := 34 * y ^ (etaZ - 1 / 3) with hw
  have hw0 : 0 < w := mul_pos (by norm_num) (Real.rpow_pos_of_pos hy0' _)
  set ρ : ℝ := Real.sqrt (6 * w) with hρ
  have hρy : ρ = Real.sqrt 204 * y ^ ((etaZ - 1 / 3) / 2) := by
    have e : 6 * w = 204 * y ^ (etaZ - 1 / 3) := by rw [hw]; ring
    rw [hρ, e, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (y ^ (etaZ - 1 / 3)),
      ← Real.rpow_mul hy0'.le, mul_one_div]
  set L : ℝ := y ^ (1 / 20 : ℝ) with hL
  set Lz : ℝ := 192 * y ^ (2 * etaZ - 1) with hLz
  have hLz0 : 0 ≤ Lz := mul_nonneg (by norm_num) (Real.rpow_nonneg hy0'.le _)
  have hsq : (0 : ℝ) < Real.sqrt 204 := Real.sqrt_pos.2 (by norm_num)
  have hc1 : 196608 * L * ρ ≤ 1 := by
    have e : 196608 * L * ρ = 196608 * Real.sqrt 204 * y ^ (1 / 20 + (etaZ - 1 / 3) / 2) := by
      rw [hL, hρy, Real.rpow_add hy0']; ring
    rw [e]; exact h4
  have hc2 : 2304 * L * Lz ≤ ρ := by
    have hρ0 : 0 < ρ := by
      rw [hρy]; exact mul_pos hsq (Real.rpow_pos_of_pos hy0' _)
    have key : y ^ (1 / 20 + (2 * etaZ - 1) - (etaZ - 1 / 3) / 2) * y ^ ((etaZ - 1 / 3) / 2) =
        y ^ (1 / 20 : ℝ) * y ^ (2 * etaZ - 1) := by
      rw [← Real.rpow_add hy0', ← Real.rpow_add hy0']
      refine congrArg (fun z : ℝ => y ^ z) ?_
      ring
    have e : 2304 * L * Lz = (2304 * 192 / Real.sqrt 204 *
        y ^ (1 / 20 + (2 * etaZ - 1) - (etaZ - 1 / 3) / 2)) * ρ := by
      calc 2304 * L * Lz = 2304 * 192 * (y ^ (1 / 20 : ℝ) * y ^ (2 * etaZ - 1)) := by rw [hL, hLz]; ring
        _ = 2304 * 192 * (y ^ (1 / 20 + (2 * etaZ - 1) - (etaZ - 1 / 3) / 2) *
            y ^ ((etaZ - 1 / 3) / 2)) := by rw [key]
        _ = _ := by rw [hρy]; field_simp
    rw [e]
    exact mul_le_of_le_one_left hρ0.le h5
  have hc3 : 72 * Lz ≤ 1 / 4 := by
    rw [hLz, ← mul_assoc]; exact h6
  -- the size of `N`
  have hNy : Real.sqrt (M : ℝ) ≤ 2 ^ 100 * y ^ (100 : ℕ) := by
    have h12 : (M : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * y := by
      have h13 := Nat.lt_floor_add_one ((M : ℝ) ^ ((1 : ℝ) / 200))
      have h14 : (bsize n : ℝ) ≤ y := by rw [hy]; exact_mod_cast hj
      have h15 : (M : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := by rw [bsize, ← hM]; exact h13
      linarith
    have h16 := pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) h12 200
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le] at h16
    norm_num only at h16
    rw [Real.rpow_one] at h16
    rw [Real.sqrt_le_left (by positivity)]
    refine h16.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hrowL : (∑ i ∈ range K, (32 * T) ^ (i + 1)) + Real.sqrt M * w ^ K * (2 * w) ≤ L := by
    have h32 : 1 ≤ 32 * T := by linarith
    have hs1 : ∑ i ∈ range K, (32 * T) ^ (i + 1) ≤ C0 * y ^ (1 / 40 : ℝ) := by
      have h13 : ∑ i ∈ range K, (32 * T) ^ (i + 1) ≤ K * (32 * T) ^ K := by
        refine (sum_le_sum fun i hi => pow_le_pow_right₀ h32 (mem_range.1 hi)).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]
      have h14 : T ^ K ≤ y ^ (1 / 40 : ℝ) := by
        rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hy0'.le]
        refine Real.rpow_le_rpow_of_exponent_le h1 ?_
        rw [hK]; norm_num [etaZ]
      refine h13.trans ?_
      rw [mul_pow, hC0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h14 (by positivity)
    have hs2 : Real.sqrt M * w ^ K * (2 * w) ≤ 1 := by
      have h13 : Real.sqrt M * w ^ K * (2 * w) ≤ 2 ^ 100 * y ^ (100 : ℕ) * w ^ K * (2 * w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNy (pow_nonneg hw0.le _)) (by positivity)
      have h14 : y ^ (100 : ℕ) * (y ^ (etaZ - 1 / 3)) ^ 501 = y ^ (100 + (etaZ - 1 / 3) * 501) := by
        rw [← Real.rpow_natCast y 100, ← Real.rpow_natCast (y ^ (etaZ - 1 / 3)) 501,
          ← Real.rpow_mul hy0'.le, ← Real.rpow_add hy0']
        norm_num only
      have h15 : 2 ^ 100 * y ^ (100 : ℕ) * w ^ K * (2 * w) =
          2 ^ 101 * 34 ^ 501 * (y ^ (100 : ℕ) * (y ^ (etaZ - 1 / 3)) ^ 501) := by
        have e : w ^ K * (2 * w) = 2 * w ^ 501 := by
          rw [show (501 : ℕ) = K + 1 by omega, pow_succ w K]; ring
        have e' : w ^ 501 = 34 ^ 501 * (y ^ (etaZ - 1 / 3)) ^ 501 := by rw [hw, mul_pow]
        rw [mul_assoc (2 ^ 100 * y ^ (100 : ℕ)), e, e', show (101 : ℕ) = 100 + 1 from rfl, pow_succ (2 : ℝ) 100]
        ring
      refine h13.trans ?_
      rw [h15, h14]
      exact h8
    have h17 : C0 * y ^ (1 / 40 : ℝ) + 1 ≤ L := by
      have h18 : 1 ≤ y ^ (1 / 40 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      have h19 : L = y ^ (1 / 40 : ℝ) * y ^ (1 / 40 : ℝ) := by
        rw [hL, ← Real.rpow_add hy0']; norm_num
      have h20 := mul_le_mul_of_nonneg_right h7 (zero_le_one.trans h18)
      rw [h19]
      linarith
    linarith
  have hYsym : (Ym G (pdens n j))ᵀ = Ym G (pdens n j) := by
    ext a b
    simp only [Matrix.transpose_apply, Ym, of_apply, OneFactorizations.ClusterExpansion.Ymat_symm G _ a b]
  have hYn : T * ‖Ym G (pdens n j)‖ * 17 ≤ w * M := by
    have h12 : ‖Ym G (pdens n j)‖ ≤ 2 * y ^ (-(1 / 3 : ℝ)) * (M : ℝ) := by
      rw [hM, hy]; exact norm_Ym G hNB
    have e : w * M = T * (2 * y ^ (-(1 / 3 : ℝ)) * M) * 17 := by
      have e1 : y ^ (etaZ - 1 / 3) = T * y ^ (-(1 / 3 : ℝ)) := by
        rw [hT, ← Real.rpow_add hy0', ← sub_eq_add_neg]
      rw [hw, e1]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ T by linarith)
    have h0 : 0 ≤ T * ‖Ym G (pdens n j)‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have h13 : 0 ≤ T * (2 * y ^ (-(1 / 3 : ℝ)) * M) := h0.trans this
    linarith
  subst hM
  obtain ⟨F, hF⟩ := cluster_core (Ym G (pdens n j)) hYsym G (pdens n j) t (fun a b => rfl)
    (show 12 ≤ 2 * n + 1 by omega) T w ρ L K hT1 ht hYn hw0 h2 (Y_row hj0 hjn hG) Lz hLz0
    (fun x hx a => by
      refine (Cmat_row hj0 hjn hn12 hG t x T hT1 ht hx a).trans_eq ?_
      rw [hLz, ← hy, Real.rpow_sub hy0', Real.rpow_one, hT, ← Real.rpow_natCast (y ^ etaZ) 2,
        ← Real.rpow_mul hy0'.le, mul_comm etaZ]
      norm_num
      ring)
    hρ (hρy ▸ h3) hrowL hc1 hc2 hc3
  refine ⟨F, fun x hx => ?_⟩
  obtain ⟨hd, he, hn'⟩ := hF x hx
  refine ⟨hd, he, hn'.trans ?_⟩
  rw [mul_comm δ]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have e3 : ρ ^ 3 = Real.sqrt 204 ^ 3 * y ^ ((etaZ - 1 / 3) / 2 * 3) := by
    rw [hρy, mul_pow, ← Real.rpow_natCast (y ^ ((etaZ - 1 / 3) / 2)) 3, ← Real.rpow_mul hy0'.le]
    norm_num only
  have h12 : 36864 * ρ ^ 3 ≤ δ / 4 := by rw [e3, ← mul_assoc]; exact h10
  have h13 : 108 * Lz ≤ δ / 4 := by rw [hLz, ← mul_assoc]; exact h11
  linarith

end

end TwoFactorizations
