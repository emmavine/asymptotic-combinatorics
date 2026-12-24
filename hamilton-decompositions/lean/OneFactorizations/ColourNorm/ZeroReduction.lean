module

public import OneFactorizations.Steps

@[expose] public section

/-!
# Reduction of `ZeroFree` to non-vanishing

The approximation of `log W(1)` by its Taylor polynomial is a consequence of the zero-free disc alone: `W` has degree at
most `N` and all its roots lie outside the disc.
-/

namespace OneFactorizations

open Finset Filter Polynomial
open scoped Classical Topology

noncomputable section

/-- The non-vanishing part of `ZeroFree`. -/
def ZeroFreeDisc : Prop :=
  ∃ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ G ∈ regs (2 * n) j, NormBound n j G →
      ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0

theorem natDegree_Wpoly_le {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) :
    (Wpoly G p).natDegree ≤ N := by
  unfold Wpoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans ?_
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · simpa using card_filter_le (univ : Finset (Fin N)) _

theorem eval_zero_Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ)
    (h : (Wpoly G p).eval 0 ≠ 0) : (Wpoly G p).eval 0 = 1 := by
  have e : (Wpoly G p).eval 0 = ((matchings N).card : ℝ)⁻¹ * (matchings N).card := by
    simp [Wpoly, eval_finsetSum, eval_prod]
  rw [e] at h ⊢
  exact inv_mul_cancel₀ fun hc => h (by rw [hc]; simp)

theorem hasSum_log_norm (w : ℂ) (t : ℝ) (h : ‖w * t‖ < 1) :
    HasSum (fun i : ℕ => -(w ^ i).re / (i : ℝ) * t ^ i) (Real.log ‖1 - w * t‖) := by
  have h1 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h)
  have h2 := h1.neg
  rw [Complex.neg_re, neg_neg, Complex.log_re] at h2
  have e : (fun i : ℕ => -(w ^ i).re / (i : ℝ) * t ^ i) =
      fun i : ℕ => -(((w * t) ^ i / i).re) := by
    funext i
    rw [mul_pow, ← Complex.ofReal_pow, Complex.div_natCast_re, Complex.re_mul_ofReal]
    ring
  rw [e]
  exact h2

/-- Taylor coefficients of `t ↦ ∑_w log |1 - w t|`. -/
def coeffs (s : Multiset ℂ) (i : ℕ) : ℝ := (s.map fun w : ℂ => -(w ^ i).re / (i : ℝ)).sum

theorem hasSum_coeffs (s : Multiset ℂ) (t : ℝ) (h : ∀ w ∈ s, ‖w * t‖ < 1) :
    HasSum (fun i => coeffs s i * t ^ i) ((s.map fun w : ℂ => Real.log ‖1 - w * t‖).sum) := by
  induction s using Multiset.induction with
  | empty => simp [coeffs, hasSum_zero]
  | cons a s ih =>
    have := (hasSum_log_norm a t (h a (Multiset.mem_cons_self _ _))).add
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))
    simpa [coeffs, add_mul] using this

theorem abs_coeffs_le (s : Multiset ℂ) (ρ : ℝ) (_hρ : 0 ≤ ρ) (h : ∀ w ∈ s, ‖w‖ ≤ ρ) (i : ℕ) :
    |coeffs s i| ≤ s.card * ρ ^ i := by
  induction s using Multiset.induction with
  | empty => simp [coeffs]
  | cons a s ih =>
    have h1 : |-(a ^ i).re / (i : ℝ)| ≤ ρ ^ i := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · simp [hi]
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [abs_div, abs_neg, Nat.abs_cast]
      refine (div_le_self (abs_nonneg _) hi1).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self _ _)) i
    have h2 := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have e : coeffs (a ::ₘ s) i = -(a ^ i).re / (i : ℝ) + coeffs s i := by simp [coeffs]
    rw [e, Multiset.card_cons]
    push_cast
    linarith [abs_add_le (-(a ^ i).re / (i : ℝ)) (coeffs s i)]

theorem iteratedDeriv_of_hasSum (f : ℝ → ℝ) (a : ℕ → ℝ) (B : ℝ) (ha : ∀ i, |a i| ≤ B)
    (hf : ∀ t : ℝ, |t| < 1 → HasSum (fun i => a i * t ^ i) (f t)) (i : ℕ) :
    iteratedDeriv i f 0 / i.factorial = a i := by
  have h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 1 := by
    refine ⟨?_, one_pos, fun {y} hy => ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_bound _ B (r := 1) fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
        Real.norm_eq_abs]
      exact ha n
    · rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs] at hy
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hf y hy
  have h2 := h.factorial_smul 1 i
  rw [FormalMultilinearSeries.ofScalars_apply_eq, ← iteratedDeriv_eq_iteratedFDeriv] at h2
  simp only [one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at h2
  rw [← h2]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast i.factorial_ne_zero)

/-- Taylor approximation of `log P(1)` for a polynomial without zeros on the disc of radius `R`. -/
theorem log_eval_one_approx (P : ℝ[X]) (h0 : P.eval 0 = 1) (R : ℝ) (hR : 2 ≤ R)
    (hz : ∀ t : ℂ, ‖t‖ ≤ R → aeval t P ≠ 0) (L : ℕ) :
    |Real.log (P.eval 1) -
        ∑ i ∈ Icc 1 L, iteratedDeriv i (fun t : ℝ => Real.log (P.eval t)) 0 / i.factorial| ≤
      2 * P.natDegree * (R⁻¹) ^ (L + 1) := by
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ) with hQ
  have hQa : ∀ t : ℂ, Q.eval t = aeval t P := fun t => by
    rw [hQ, eval_map, aeval_def]
  have hQr : ∀ t : ℝ, Q.eval (t : ℂ) = ((P.eval t : ℝ) : ℂ) := fun t => by
    rw [hQ]; exact eval_map_apply (f := algebraMap ℝ ℂ) t
  have hQ0 : Q.eval 0 = 1 := by
    have := hQr 0
    rw [h0] at this
    simpa using this
  set s : Multiset ℂ := Q.roots.map fun r => r⁻¹ with hs
  have hR0 : (0 : ℝ) < R := by linarith
  have hroot : ∀ r ∈ Q.roots, R < ‖r‖ := by
    intro r hr
    by_contra hc
    exact hz r (not_lt.1 hc) ((hQa r).symm.trans (isRoot_of_mem_roots hr))
  have hnorm : ∀ w ∈ s, ‖w‖ ≤ R⁻¹ := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hw
    rw [norm_inv]
    exact inv_anti₀ hR0 (hroot r hr).le
  have hcard : s.card ≤ P.natDegree := by
    rw [hs, Multiset.card_map]
    exact (card_roots' Q).trans_eq (natDegree_map _)
  have hfac : ∀ t : ℂ, Q.eval t = (s.map fun w => 1 - w * t).prod := by
    intro t
    have hsp : Q.Splits := IsAlgClosed.splits Q
    have h1 := hsp.eval_eq_prod_roots t
    have h2 := hsp.eval_eq_prod_roots 0
    rw [hQ0] at h2
    have e : (Q.roots.map fun r => t - r).prod =
        (Q.roots.map fun r => 0 - r).prod * (s.map fun w => 1 - w * t).prod := by
      rw [hs, Multiset.map_map, ← Multiset.prod_map_mul]
      refine congrArg _ (Multiset.map_congr rfl fun r hr => ?_)
      have hr0 : r ≠ 0 := by
        rintro rfl
        have := hroot 0 hr
        rw [norm_zero] at this
        linarith
      simp only [Function.comp_apply]
      field_simp
      ring
    rw [h1, e, ← mul_assoc, ← h2, one_mul]
  have hsmall : ∀ t : ℝ, |t| ≤ 1 → ∀ w ∈ s, ‖w * t‖ < 1 := by
    intro t ht w hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : R⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hR
    have h3 := mul_le_mul ((hnorm w hw).trans h2) ht (abs_nonneg _) (by norm_num)
    linarith
  have hlog : ∀ t : ℝ, |t| ≤ 1 →
      HasSum (fun i => coeffs s i * t ^ i) (Real.log (P.eval t)) := by
    intro t ht
    have e : Real.log (P.eval t) = (s.map fun w : ℂ => Real.log ‖1 - w * t‖).sum := by
      have h1 : ‖Q.eval (t : ℂ)‖ = |P.eval t| := by
        rw [hQr, Complex.norm_real, Real.norm_eq_abs]
      rw [← Real.log_abs, ← h1, hfac]
      have hne : ∀ w ∈ s, (1 : ℂ) - w * t ≠ 0 := by
        intro w hw h
        have := hsmall t ht w hw
        rw [← sub_eq_zero.1 h, norm_one] at this
        exact lt_irrefl _ this
      clear hcard hnorm hsmall hfac h1
      clear_value s
      clear hs
      induction s using Multiset.induction with
      | empty => simp
      | cons a u ih =>
        have hu : ∀ w ∈ u, (1 : ℂ) - w * t ≠ 0 := fun w hw => hne w (Multiset.mem_cons_of_mem hw)
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Real.log_mul, ih hu,
          Multiset.map_cons, Multiset.sum_cons]
        · exact norm_ne_zero_iff.2 (hne a (Multiset.mem_cons_self _ _))
        · refine norm_ne_zero_iff.2 (Multiset.prod_ne_zero fun h => ?_)
          obtain ⟨w, hw, hw0⟩ := Multiset.mem_map.1 h
          exact hu w hw hw0
    rw [e]
    exact hasSum_coeffs s t (hsmall t ht)
  have hρ0 : (0 : ℝ) ≤ R⁻¹ := by positivity
  have hρ : R⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hR
  have hbound := abs_coeffs_le s R⁻¹ hρ0 hnorm
  have hderiv : ∀ i, iteratedDeriv i (fun t : ℝ => Real.log (P.eval t)) 0 / i.factorial =
      coeffs s i := by
    intro i
    refine iteratedDeriv_of_hasSum _ _ s.card (fun i => ?_) (fun t ht => hlog t ht.le) i
    refine (hbound i).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
    exact pow_le_one₀ hρ0 (hρ.trans (by norm_num))
  have h1 := hlog 1 (by simp)
  simp only [one_pow, mul_one] at h1
  have hsum : ∑ i ∈ Icc 1 L, coeffs s i = ∑ i ∈ range (L + 1), coeffs s i := by
    refine sum_subset (fun i hi => ?_) fun i hi hi' => ?_
    · rw [mem_Icc] at hi; rw [mem_range]; omega
    · rw [mem_range] at hi
      rw [mem_Icc] at hi'
      have : i = 0 := by omega
      simp [this, coeffs]
  simp only [hderiv]
  rw [hsum, ← h1.tsum_eq, ← h1.summable.sum_add_tsum_nat_add (L + 1), add_sub_cancel_left]
  have hgeo : HasSum (fun i => (P.natDegree : ℝ) * (R⁻¹) ^ (L + 1) * (2⁻¹ : ℝ) ^ i)
      ((P.natDegree : ℝ) * (R⁻¹) ^ (L + 1) * 2) := by
    refine HasSum.mul_left _ ?_
    exact (by simpa only [one_div] using hasSum_geometric_two : HasSum (fun i => (2⁻¹ : ℝ) ^ i) 2)
  have h := tsum_of_norm_bounded (f := fun i => coeffs s (i + (L + 1))) hgeo fun i => by
    rw [Real.norm_eq_abs]
    refine (hbound _).trans ?_
    rw [pow_add, mul_comm ((R⁻¹) ^ i), ← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
      (pow_le_pow_left₀ hρ0 hρ i) (by positivity) (by positivity)
  rw [Real.norm_eq_abs] at h
  linarith

/-- `b` is at least half of `N^(1/200)` once it is positive. -/
theorem rpow_le_two_mul_bsize {n : ℕ} (h : 1 ≤ bsize n) :
    ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * bsize n := by
  have h1 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := by
    unfold bsize; exact Nat.lt_floor_add_one _
  have h2 : (1 : ℝ) ≤ bsize n := by exact_mod_cast h
  linarith

/-- `N^q ≤ 2^(200 q) j^(200 q)` for `j ≥ b`. -/
theorem pow_le_of_bsize_le {n j : ℕ} (h : 1 ≤ bsize n) (hj : bsize n ≤ j) (q : ℕ) :
    ((2 * n : ℕ) : ℝ) ^ q ≤ 2 ^ (200 * q) * (j : ℝ) ^ (200 * q) := by
  have e : (((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)) ^ (200 * q) = ((2 * n : ℕ) : ℝ) ^ q := by
    rw [pow_mul, one_div, show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num,
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by norm_num)]
  rw [← e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((rpow_le_two_mul_bsize h).trans ?_) _
  have : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
  linarith

theorem zeroFree_of_disc (h : ZeroFreeDisc) : ZeroFree := by
  obtain ⟨η, hη, h⟩ := h
  set L : ℕ := ⌈1000 / η⌉₊ with hL
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n j : ℕ, 1 ≤ bsize n → bsize n ≤ j →
      ((2 * n : ℕ) : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m :=
    ⟨_, fun n j h hj => by rw [hm]; exact pow_le_of_bsize_le h hj 5⟩
  refine ⟨η, hη, L, 2 * c, ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  filter_upwards [h, hlim.eventually_ge_atTop 2, tendsto_bsize.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn h2 hb hn0 j hj hjd G hG hNB
  have hz := hn j hj hjd G hG hNB
  refine ⟨hz, ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.trans hj
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη.le)
  have h0 : (Wpoly G (pdens n j)).eval 0 = 1 := by
    refine eval_zero_Wpoly G _ fun h0 => hz 0 (by rw [norm_zero]; positivity) ?_
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, h0, map_zero]
  refine (log_eval_one_approx _ h0 _ hR hz L).trans ?_
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : 1000 / η ≤ L := by rw [hL]; exact Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    have h2 : (m : ℝ) = 1000 := by rw [hm]; norm_num
    rw [h2]
    push_cast
    linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hN := hc n j hb hj
  have hN0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hdeg : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast natDegree_Wpoly_le G (pdens n j)
  have hc0 : 0 ≤ c := by
    have h1 := hc n j hb hj
    have h2 : (0 : ℝ) < (j : ℝ) ^ m := pow_pos (by linarith) _
    exact (pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos (by
      exact_mod_cast (by omega : 0 < 2 * n)) 5) h1) h2.le).le
  have hN5 : ((2 * n : ℕ) : ℝ) ^ 5 ≤ c * ((j : ℝ) ^ η) ^ (L + 1) :=
    hN.trans (mul_le_mul_of_nonneg_left hpow hc0)
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5 hX ⊢
  generalize ((2 * n : ℕ) : ℝ) = N at hN5 hN0 hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hN0.le 4)
  rw [← pow_succ'] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans hN5) two_pos.le

end

end OneFactorizations
