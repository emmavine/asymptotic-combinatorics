module

public import OneFactorizations.Sequential.Templates

@[expose] public section

/-!
# From the comparison of the Taylor polynomials to the comparison of the logarithms
-/

namespace OneFactorizations.Sequential

open Finset Filter Equiv Polynomial OneFactorizations
open scoped Classical Topology

noncomputable section

/-! ## `Z = |matchings| p^n W(1)` -/

lemma card_half {N : ℕ} {σ : Perm (Fin N)} (hσ : IsMatching σ) :
    2 * (univ.filter fun v => v < σ v).card = N := by
  have h : (univ.filter fun v => v < σ v).card = (univ.filter fun v => ¬ v < σ v).card := by
    refine card_nbij' σ σ (fun v hv => ?_) (fun v hv => ?_) (fun v _ => hσ.2 v) (fun v _ => hσ.2 v)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rw [hσ.2]; exact not_lt.2 hv.le
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rw [hσ.2]
      exact lt_of_le_of_ne (not_lt.1 hv) (hσ.1 v)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun v => v < σ v)
  rw [card_univ, Fintype.card_fin, ← h] at h2
  omega

lemma Wpoly_eval_one {n : ℕ} (G : SimpleGraph (Fin (2 * n))) {p : ℝ} (hp : p ≠ 0)
    (hM : (matchings (2 * n)).card ≠ 0) :
    (Z G : ℝ) = (matchings (2 * n)).card * p ^ n * (Wpoly G p).eval 1 := by
  have h : ∀ σ ∈ matchings (2 * n),
      (∏ v ∈ univ.filter (fun v => v < σ v), (1 + Ymat G p v (σ v)))
        = if ∀ v, G.Adj v (σ v) then (p ^ n)⁻¹ else 0 := by
    intro σ hσ
    have hσ' : IsMatching σ := (mem_filter.1 hσ).2
    have hf : ∀ v ∈ univ.filter (fun v => v < σ v),
        1 + Ymat G p v (σ v) = if G.Adj v (σ v) then p⁻¹ else 0 := by
      intro v _
      rw [Ymat, if_neg (hσ'.1 v).symm]; ring
    rw [prod_congr rfl hf]
    split
    · rename_i hG
      rw [prod_congr rfl fun v _ => if_pos (hG v), prod_const, inv_pow]
      have := card_half hσ'
      rw [show (univ.filter fun v => v < σ v).card = n by omega]
    · rename_i hG
      push Not at hG
      obtain ⟨v, hv⟩ := hG
      rcases lt_or_gt_of_ne (hσ'.1 v).symm with h | h
      · exact prod_eq_zero (mem_filter.2 ⟨mem_univ _, h⟩) (if_neg hv)
      · refine prod_eq_zero (i := σ v) (mem_filter.2 ⟨mem_univ _, by rwa [hσ'.2]⟩)
          (if_neg fun h' => hv ?_)
        rw [hσ'.2] at h'
        exact h'.symm
  have e : (Wpoly G p).eval 1 = ((matchings (2 * n)).card : ℝ)⁻¹ *
      ∑ σ ∈ matchings (2 * n), if ∀ v, G.Adj v (σ v) then (p ^ n)⁻¹ else 0 := by
    unfold Wpoly
    rw [eval_mul, eval_C, eval_finsetSum]
    congr 1
    refine sum_congr rfl fun σ hσ => ?_
    rw [← h σ hσ, eval_prod]
    refine prod_congr rfl fun v _ => ?_
    simp
  have hZ : ∑ σ ∈ matchings (2 * n), (if ∀ v, G.Adj v (σ v) then (p ^ n)⁻¹ else 0)
      = (Z G : ℝ) * (p ^ n)⁻¹ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    unfold Z
    congr 3
  have hM' : ((matchings (2 * n)).card : ℝ) ≠ 0 := by exact_mod_cast hM
  rw [e, hZ]
  field_simp

/-! ## A crude bound for the Taylor coefficients of the logarithm -/

/-- The derivatives of `log P` at `0` are polynomially bounded in terms of those of `P`. -/
lemma log_deriv_bound (L : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : ℝ[X]) (x : ℝ), 1 ≤ x → P.eval 0 = 1 →
    (∀ k, |P.coeff k| ≤ x ^ k) → ∀ k ≤ L,
      |iteratedDeriv (k + 1) (fun t => Real.log (P.eval t)) 0| ≤ C * x ^ (k + 1) := by
  -- derivatives of a polynomial at `0`
  have hderiv : ∀ (P : ℝ[X]) (k : ℕ),
      iteratedDeriv k (fun t => P.eval t) 0 = k.factorial * P.coeff k := by
    intro P k
    have h : ∀ (k : ℕ) (Q : ℝ[X]),
        iteratedDeriv k (fun t => Q.eval t) = fun t => (derivative^[k] Q).eval t := by
      intro k
      induction k with
      | zero => intro Q; simp
      | succ k ih =>
        intro Q
        rw [iteratedDeriv_succ', show deriv (fun t => Q.eval t) = fun t => (derivative Q).eval t from
          funext fun t => Q.deriv, ih, Function.iterate_succ_apply]
    rw [h]
    simp only
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
  have main : ∀ L : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : ℝ[X]) (x : ℝ), 1 ≤ x → P.eval 0 = 1 →
      (∀ k, |P.coeff k| ≤ x ^ k) → ∀ k < L,
        |iteratedDeriv (k + 1) (fun t => Real.log (P.eval t)) 0| ≤ C * x ^ (k + 1) := by
    intro L
    induction L with
    | zero => exact ⟨1, le_rfl, fun _ _ _ _ _ k hk => absurd hk (by omega)⟩
    | succ L ih =>
      obtain ⟨C, hC1, hC⟩ := ih
      set S : ℝ := ∑ i ∈ range L, (L.choose i : ℝ) * C * (L - i).factorial with hS
      have hS0 : 0 ≤ S := sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Nat.cast_nonneg _)
      set C' : ℝ := max C ((L + 1).factorial + S) with hC'
      refine ⟨C', hC1.trans (le_max_left _ _), ?_⟩
      intro P x hx h0 hco k hk
      have hx0 : (0 : ℝ) ≤ x := by linarith
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact (hC P x hx h0 hco k hk).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx0 _))
      set f : ℝ → ℝ := fun t => P.eval t with hf
      set g : ℝ → ℝ := fun t => Real.log (P.eval t) with hg
      have hfa : AnalyticAt ℝ f 0 := AnalyticOnNhd.eval_polynomial P 0 (Set.mem_univ _)
      have hne : f 0 ≠ 0 := by simp only [hf, h0]; norm_num
      have hga : AnalyticAt ℝ g 0 := hfa.log (by simp only [hf, h0]; norm_num)
      have hev : (fun t => deriv g t * f t) =ᶠ[𝓝 0] deriv f := by
        have : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 := P.continuous.continuousAt.eventually_ne hne
        filter_upwards [this] with t ht
        have h1 : HasDerivAt g (P.derivative.eval t / f t) t := (P.hasDerivAt t).log ht
        rw [h1.deriv, div_mul_cancel₀ _ ht]
        exact (Polynomial.deriv P).symm
      have hmul := hev.iteratedDeriv_eq k
      have hdg : ContDiffAt ℝ k (deriv g) 0 := hga.deriv.contDiffAt
      rw [← Pi.mul_def, iteratedDeriv_mul hdg hfa.contDiffAt,
        ← iteratedDeriv_succ'] at hmul
      rw [sum_range_succ] at hmul
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hmul
      have hf0 : f 0 = 1 := h0
      rw [hf0, mul_one] at hmul
      have h1 : |iteratedDeriv (k + 1) f 0| ≤ (k + 1).factorial * x ^ (k + 1) := by
        rw [hderiv, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hco _) (Nat.cast_nonneg _)
      have h2 : |∑ i ∈ range k, (k.choose i : ℝ) * iteratedDeriv i (deriv g) 0 *
          iteratedDeriv (k - i) f 0| ≤ S * x ^ (k + 1) := by
        rw [hS, sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        rw [mem_range] at hi
        rw [← iteratedDeriv_succ', abs_mul, abs_mul, Nat.abs_cast]
        have h3 := hC P x hx h0 hco i hi
        have h4 : |iteratedDeriv (k - i) f 0| ≤ (k - i).factorial * x ^ (k - i) := by
          rw [hderiv, abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hco _) (Nat.cast_nonneg _)
        have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (k.choose i))) h4
          (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (by linarith) (pow_nonneg hx0 _)))
        refine h5.trans ?_
        have h6 : x ^ (i + 1) * x ^ (k - i) = x ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        refine le_of_eq ?_
        rw [← h6]; ring
      have hg1 : iteratedDeriv (k + 1) g 0 = iteratedDeriv (k + 1) f 0 -
          ∑ i ∈ range k, (k.choose i : ℝ) * iteratedDeriv i (deriv g) 0 *
            iteratedDeriv (k - i) f 0 := by
        rw [iteratedDeriv_succ' (f := g)]; linarith
      rw [hg1]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hx0 _)
  obtain ⟨C, hC1, hC⟩ := main (L + 1)
  exact ⟨C, hC1, fun P x hx h0 hco k hk => hC P x hx h0 hco k (by omega)⟩

lemma abs_coeff_prod {α : Type*} (s : Finset α) (y : α → ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (hy : ∀ a ∈ s, |y a| ≤ Y) (k : ℕ) :
    |(∏ a ∈ s, (1 + C (y a) * X)).coeff k| ≤ ((s.card : ℝ) * Y) ^ k := by
  induction s using Finset.induction generalizing k with
  | empty =>
    rw [prod_empty, coeff_one]
    split
    · rename_i h; subst h; simp
    · simp
  | insert a s ha ih =>
    have ih' := ih (fun b hb => hy b (mem_insert_of_mem hb))
    have hya := hy a (mem_insert_self _ _)
    rw [prod_insert ha, card_insert_of_notMem ha, add_mul, one_mul, mul_assoc, coeff_add,
      coeff_C_mul]
    have hm : (0 : ℝ) ≤ (s.card : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, mul_zero, add_zero, pow_zero]
      exact (ih' 0).trans_eq (pow_zero _)
    | succ k =>
      rw [coeff_X_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, Nat.cast_add_one, add_mul, one_mul]
      have h1 := mul_le_mul hya (ih' k) (abs_nonneg _) hY
      refine (add_le_add (ih' (k + 1)) h1).trans ?_
      have h2 := pow_le_pow_left₀ hm (show (s.card : ℝ) * Y ≤ s.card * Y + Y by linarith) k
      have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg hm hY)
      rw [pow_succ, pow_succ]
      nlinarith

lemma Wpoly_facts {n j : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (hjd : j ≤ dg n)
    (G : SimpleGraph (Fin (2 * n))) (hM : (matchings (2 * n)).card ≠ 0) :
    (Wpoly G (pdens n j)).eval 0 = 1 ∧
      ∀ k, |(Wpoly G (pdens n j)).coeff k| ≤ (((2 * n : ℕ) : ℝ) ^ 2) ^ k := by
  have hM' : ((matchings (2 * n)).card : ℝ) ≠ 0 := by exact_mod_cast hM
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hdr : (j : ℝ) ≤ dg n := by exact_mod_cast hjd
  have hd0 : (0 : ℝ) < dg n := by linarith
  have hdN : ((dg n : ℕ) : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast (by unfold dg; omega : dg n ≤ 2 * n)
  have hp : 0 < pdens n j := div_pos (by linarith) hd0
  have hpinv : (pdens n j)⁻¹ ≤ N := by
    unfold pdens
    rw [inv_div, div_le_iff₀ (by linarith : (0:ℝ) < j)]
    have := mul_le_mul_of_nonneg_left hjr (show (0:ℝ) ≤ N by positivity)
    linarith
  have hN1 : 1 ≤ N := by linarith
  have hY : ∀ u w, |Ymat G (pdens n j) u w| ≤ N := by
    intro u w
    unfold Ymat
    have h0 : (0 : ℝ) ≤ (pdens n j)⁻¹ := inv_nonneg.2 hp.le
    split
    · rw [abs_zero]; linarith
    split
    · rw [abs_le]; constructor <;> linarith
    · rw [zero_sub, abs_neg, abs_one]; exact hN1
  refine ⟨?_, fun k => ?_⟩
  · unfold Wpoly
    rw [eval_mul, eval_C, eval_finsetSum]
    have : ∀ σ ∈ matchings (2 * n), (∏ v ∈ univ.filter (fun v => v < σ v),
        (1 + C (Ymat G (pdens n j) v (σ v)) * X)).eval 0 = 1 := by
      intro σ _
      rw [eval_prod]
      exact prod_eq_one fun v _ => by simp
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hM']
  · unfold Wpoly
    rw [coeff_C_mul, finsetSum_coeff, abs_mul, abs_inv, Nat.abs_cast]
    have h : ∀ σ ∈ matchings (2 * n), |(∏ v ∈ univ.filter (fun v => v < σ v),
        (1 + C (Ymat G (pdens n j) v (σ v)) * X)).coeff k| ≤ (N ^ 2) ^ k := by
      intro σ _
      refine (abs_coeff_prod _ _ (show 0 ≤ N by positivity) (fun v _ => hY _ _) k).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [sq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hN]
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [inv_mul_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hM'.symm)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]

/-- The Taylor polynomial is polynomially bounded on every graph. -/
lemma Ptaylor_bound (L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, 0 < n → 1 ≤ j → j ≤ dg n →
    ∀ G : SimpleGraph (Fin (2 * n)), (matchings (2 * n)).card ≠ 0 →
      |Ptaylor L n j G| ≤ C * ((2 * n : ℕ) : ℝ) ^ (2 * L) := by
  obtain ⟨C0, hC1, hC⟩ := log_deriv_bound L
  refine ⟨L * C0, mul_nonneg (Nat.cast_nonneg _) (by linarith), ?_⟩
  intro n j hn hj hjd G hM
  obtain ⟨h0, hco⟩ := Wpoly_facts hn hj hjd G hM
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  unfold Ptaylor
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Icc 1 L, |iteratedDeriv i
      (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤
      C0 * N ^ (2 * L) := by
    intro i hi
    rw [mem_Icc] at hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have h := hC _ (N ^ 2) (one_le_pow₀ hN1) h0 hco k (by omega)
    rw [abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos _)).trans (h.trans ?_)
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) (by linarith)
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show L + 1 - 1 = L by omega]
  ring

/-! ## Jensen on the good event, and the comparison -/

lemma sum_log_le {α : Type*} (s : Finset α) (w : α → ℝ) (hw : ∀ a ∈ s, 0 < w a) {m : ℝ}
    (hm : 0 < m) (h : ∑ a ∈ s, w a = s.card * m) : ∑ a ∈ s, Real.log (w a) ≤ s.card * Real.log m := by
  have h1 : ∀ a ∈ s, Real.log (w a) ≤ Real.log m + (w a / m - 1) := by
    intro a ha
    have := Real.log_le_sub_one_of_pos (div_pos (hw a ha) hm)
    rw [Real.log_div (hw a ha).ne' hm.ne'] at this
    linarith
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, h, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_div_assoc, div_self hm.ne']
  ring

set_option maxHeartbeats 1000000 in
theorem comparison_of_taylor (nr : NormTailRegular) (nc : NormTailColours) (zf : ZeroFree)
    (tc : TaylorComparison) : Comparison := by
  obtain ⟨η, hη, L, CZ, hZF⟩ := zf
  obtain ⟨U, C, hU, hC0, htc⟩ := tc L
  obtain ⟨CP, hCP0, hPb⟩ := Ptaylor_bound L
  set K := 2 * L + 6 with hK
  obtain ⟨Cr, hr⟩ := nr K
  obtain ⟨Cc, hc⟩ := nc K
  refine ⟨U, C, hU, hC0, ?_⟩
  intro ε hε
  set B : ℝ := 2 * max CZ 0 + max Cc 0 * (3 + CP) + 2 * max Cr 0 * CP + 2 * max Cr 0 with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ max Cc 0 * (3 + CP) := mul_nonneg (le_max_right _ _) (by linarith)
    have : 0 ≤ max Cr 0 * CP := mul_nonneg (le_max_right _ _) hCP0
    have : 0 ≤ max CZ 0 := le_max_right _ _
    have : 0 ≤ max Cr 0 := le_max_right _ _
    rw [hB]; linarith
  have hN : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hsmall : Tendsto (fun n : ℕ => B * (((2 * n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hN).const_mul B
  have hsmall2 : Tendsto (fun n : ℕ => max Cr 0 * (((2 * n : ℕ) : ℝ) ^ K)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (α := ℝ)
      (show K ≠ 0 by omega)).comp hN)).const_mul (max Cr 0)
    simpa using h
  filter_upwards [hZF, hr, hc, htc (ε / 2) (by positivity),
    hsmall.eventually_le_const (show (0:ℝ) < ε / 2 by positivity),
    hsmall2.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num),
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n hzf hrn hcn htcn hsm hsm2 hb hn0
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  set b := bsize n with hbdef
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hN0 : (0 : ℝ) < N := by linarith
  have hM : (matchings (2 * n)).card ≠ 0 := by
    refine (card_pos.2 ⟨T ⟨0, by unfold dg; omega⟩, ?_⟩).ne'
    exact mem_filter.2 ⟨mem_univ _, hTp.1 _⟩
  set Mc : ℝ := ((matchings (2 * n)).card : ℝ) with hMc
  have hMc1 : (1 : ℝ) ≤ Mc := by rw [hMc]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
  have hMcN : Real.log Mc ≤ N ^ 2 := by
    have h : (matchings (2 * n)).card ≤ (2 * n) ^ (2 * n) := by
      have h1 : (matchings (2 * n)).card ≤ (2 * n).factorial := by
        refine (card_le_univ _).trans_eq ?_
        rw [Fintype.card_perm, Fintype.card_fin]
      exact h1.trans (Nat.factorial_le_pow _)
    have h' : Mc ≤ N ^ (2 * n) := by rw [hMc, hNdef]; exact_mod_cast h
    refine (Real.log_le_log (by linarith) h').trans ?_
    rw [Real.log_pow, ← hNdef, sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hN0.le) hN0.le
  set tail : ℝ := (N ^ K)⁻¹ with htail
  have htail0 : 0 ≤ tail := by positivity
  set e4 : ℝ := (N ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  set Pm : ℝ := CP * N ^ (2 * L) with hPm
  have hPm0 : 0 ≤ Pm := by positivity
  -- one degree
  have hstep : ∀ j ∈ Ioc b (dg n),
      avgSub j T (fun G => Real.log (Z G)) - Real.log (zbar (2 * n) j) ≤
        (avgSub j T (Ptaylor L n j) - Emu (2 * n) j (Ptaylor L n j)) + B * (N ^ 4)⁻¹ := by
    intro j hj
    rw [mem_Ioc] at hj
    have hj1 : 1 ≤ j := by omega
    set p := pdens n j with hp
    have hp0 : 0 < p := by
      refine div_pos (by exact_mod_cast hj1) (by exact_mod_cast (by omega : 0 < dg n))
    have hp1 : p ≤ 1 := by
      rw [hp]; unfold pdens
      rw [div_le_one (by exact_mod_cast (by omega : 0 < dg n))]
      exact_mod_cast hj.2
    have hpinv : p⁻¹ ≤ N := by
      rw [hp]; unfold pdens
      rw [inv_div, div_le_iff₀ (by exact_mod_cast hj1)]
      have h1 : ((dg n : ℕ) : ℝ) ≤ N := by
        rw [hNdef]; exact_mod_cast (by unfold dg; omega : dg n ≤ 2 * n)
      have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ j by exact_mod_cast hj1) hN0.le
      linarith
    set base : ℝ := Real.log (Mc * p ^ n) with hbase
    have hbase' : |base| ≤ 2 * N ^ 2 := by
      have hlp : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
      have hlp' : -N ≤ Real.log p := by
        have h := Real.log_le_self (inv_nonneg.2 hp0.le)
        rw [Real.log_inv] at h
        linarith
      have hnN : (n : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast (by omega : n ≤ 2 * n)
      have h1 := Real.log_nonneg hMc1
      have h2 : -(N ^ 2) ≤ (n : ℝ) * Real.log p := by
        have h3 := mul_le_mul_of_nonneg_left hlp' (Nat.cast_nonneg (α := ℝ) n)
        have h4 := mul_le_mul_of_nonneg_right hnN hN0.le
        nlinarith
      have h5 : (n : ℝ) * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlp
      rw [hbase, Real.log_mul (by linarith) (pow_ne_zero _ hp0.ne'), Real.log_pow, abs_le]
      constructor <;> linarith [sq_nonneg N]
    set W : SimpleGraph (Fin (2 * n)) → ℝ := fun G => (Wpoly G p).eval 1 with hW
    have hZW : ∀ G : SimpleGraph (Fin (2 * n)), (Z G : ℝ) = Mc * p ^ n * W G := fun G =>
      Wpoly_eval_one G hp0.ne' hM
    have hMp : 0 < Mc * p ^ n := mul_pos (by linarith) (pow_pos hp0 _)
    have hlog : ∀ G : SimpleGraph (Fin (2 * n)), 0 < W G →
        Real.log (Z G) = base + Real.log (W G) := by
      intro G hG
      rw [hZW, Real.log_mul hMp.ne' hG.ne']
    -- good graphs
    have hgood : ∀ G ∈ regs (2 * n) j, NormBound n j G →
        0 < W G ∧ |Real.log (W G) - Ptaylor L n j G| ≤ max CZ 0 * e4 := by
      intro G hG hnb
      obtain ⟨hz, happ⟩ := hzf j hj.1.le hj.2 G hG hnb
      refine ⟨?_, happ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he40)⟩
      by_contra hneg
      push Not at hneg
      have h0 : W G = (Wpoly G p).eval 1 := rfl
      have h00 := (Wpoly_facts hn0 hj1 hj.2 G hM).1
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
        (Wpoly G p).continuous.continuousOn
        (show (0:ℝ) ∈ Set.Icc ((Wpoly G p).eval 1) ((Wpoly G p).eval 0) by
          rw [← h0, h00]; exact ⟨hneg, zero_le_one⟩)
      refine hz (t : ℂ) ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2.trans (Real.one_le_rpow (by exact_mod_cast hj1) hη.le)
      · rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, ← hp,
          show (Wpoly G p).eval t = 0 from ht0, map_zero]
    have hP : ∀ G : SimpleGraph (Fin (2 * n)), |Ptaylor L n j G| ≤ Pm :=
      fun G => hPb n j hn0 hj1 hj.2 G hM
    -- the side of the factorization
    have hF : avgSub j T (fun G => Real.log (Z G)) ≤
        base + avgSub j T (Ptaylor L n j) + max CZ 0 * e4 +
          max Cc 0 * tail * (3 * N ^ 2 + Pm) := by
      set 𝒮 := powersetCard j (univ : Finset (Fin (dg n))) with h𝒮
      have hcard : (0 : ℝ) < 𝒮.card := by
        rw [h𝒮, card_powersetCard, card_univ, Fintype.card_fin]
        exact_mod_cast Nat.choose_pos hj.2
      have hbad := hcn T hT j hj.1.le hj.2
      unfold avgSub at hbad ⊢
      rw [← h𝒮, div_le_iff₀ hcard] at hbad
      rw [← h𝒮, div_le_iff₀ hcard]
      have hpt : ∀ S ∈ 𝒮, Real.log (Z (colourGraphOn T S)) ≤
          (base + Ptaylor L n j (colourGraphOn T S) + max CZ 0 * e4) +
            (if NormBound n j (colourGraphOn T S) then 0 else 1) * (3 * N ^ 2 + Pm) := by
        intro S hS
        have hSj := (mem_powersetCard.1 hS).2
        set G := colourGraphOn T S with hG
        split
        · rename_i hnb
          obtain ⟨hpos, happ⟩ := hgood G (colourGraphOn_regs hTp hSj) hnb
          rw [hlog G hpos, zero_mul, add_zero]
          have := (abs_le.1 happ).2
          linarith
        · have hZpos : 0 < Z G := Z_colourGraphOn_pos hTp (card_pos.1 (by omega))
          have hZle : (Z G : ℝ) ≤ Mc := by
            rw [hMc]; unfold Z; exact_mod_cast card_filter_le _ _
          have h1 : Real.log (Z G) ≤ N ^ 2 :=
            (Real.log_le_log (by exact_mod_cast hZpos) hZle).trans hMcN
          have h2 := (abs_le.1 hbase').1
          have h3 := (abs_le.1 (hP G)).1
          have h4 : 0 ≤ max CZ 0 * e4 := mul_nonneg (le_max_right _ _) he40
          rw [one_mul]
          linarith
      refine (sum_le_sum hpt).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, ← sum_mul]
      have h1 : 0 ≤ 3 * N ^ 2 + Pm := by positivity
      have h2 := mul_le_mul_of_nonneg_right (hbad.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Cc 0) htail0) hcard.le)) h1
      have e : (base + (∑ S ∈ 𝒮, Ptaylor L n j (colourGraphOn T S)) / 𝒮.card + max CZ 0 * e4 +
            max Cc 0 * tail * (3 * N ^ 2 + Pm)) * 𝒮.card
          = 𝒮.card * base + (∑ S ∈ 𝒮, Ptaylor L n j (colourGraphOn T S))
            + 𝒮.card * (max CZ 0 * e4) + max Cc 0 * tail * 𝒮.card * (3 * N ^ 2 + Pm) := by
        field_simp
      rw [e]
      linarith
    -- the side of the random regular graph
    have hmu : base + Emu (2 * n) j (Ptaylor L n j) ≤
        Real.log (zbar (2 * n) j) + max CZ 0 * e4 + 2 * max Cr 0 * tail +
          2 * max Cr 0 * tail * Pm := by
      set ℛ := regs (2 * n) j with hℛ
      have hz := zbar_pos hn0 hj1 hj.2
      have hR : (0 : ℝ) < ℛ.card := by
        rcases Nat.eq_zero_or_pos ℛ.card with h0 | h0
        · unfold zbar Emu at hz
          rw [← hℛ, h0, Nat.cast_zero, div_zero] at hz
          exact absurd hz (lt_irrefl _)
        · exact_mod_cast h0
      set good := ℛ.filter fun G => NormBound n j G with hgd
      set bad := ℛ.filter fun G => ¬ NormBound n j G with hbd
      have hsplit : ∀ f : SimpleGraph (Fin (2 * n)) → ℝ,
          ∑ G ∈ good, f G + ∑ G ∈ bad, f G = ∑ G ∈ ℛ, f G :=
        fun f => sum_filter_add_sum_filter_not ℛ _ f
      have hcards : (good.card : ℝ) + bad.card = ℛ.card := by
        have := card_filter_add_card_filter_not (s := ℛ) (fun G => NormBound n j G)
        exact_mod_cast this
      set β : ℝ := bad.card / ℛ.card with hβ
      have hβ0 : 0 ≤ β := by positivity
      have hβt : β ≤ max Cr 0 * tail := by
        have h := hrn j hj.1.le hj.2
        unfold Emu at h
        rw [← hℛ] at h
        have e : ∑ G ∈ ℛ, (if NormBound n j G then (0:ℝ) else 1) = bad.card := by
          rw [hbd, card_filter, Nat.cast_sum]
          refine sum_congr rfl fun G _ => ?_
          by_cases hh : NormBound n j G <;> simp [hh]
        rw [e] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htail0)
      have hβ2 : β ≤ 1 / 2 := hβt.trans hsm2
      have hg : (good.card : ℝ) = (1 - β) * ℛ.card := by
        rw [hβ, sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']; linarith
      have hg0 : (0 : ℝ) < good.card := by
        rw [hg]; exact mul_pos (by linarith) hR
      have hposW : ∀ G ∈ good, 0 < W G := fun G hG =>
        (hgood G (mem_filter.1 hG).1 (mem_filter.1 hG).2).1
      set m : ℝ := (∑ G ∈ good, W G) / good.card with hm
      have hgne : good.Nonempty := card_pos.1 (by exact_mod_cast hg0)
      have hm0 : 0 < m := div_pos (sum_pos hposW hgne) hg0
      have hJ := sum_log_le good W hposW hm0 (by rw [hm, mul_div_cancel₀ _ hg0.ne'])
      -- `m` is at most `z_j / (M p^n)` divided by the probability of the good event
      have hmz : m * (1 - β) * (Mc * p ^ n) ≤ zbar (2 * n) j := by
        have h1 : ∑ G ∈ good, (Z G : ℝ) ≤ ∑ G ∈ ℛ, (Z G : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        have h2 : ∑ G ∈ good, (Z G : ℝ) = Mc * p ^ n * (m * good.card) := by
          rw [hm, div_mul_cancel₀ _ hg0.ne', mul_sum]
          exact sum_congr rfl fun G _ => hZW G
        unfold zbar Emu
        rw [← hℛ, le_div_iff₀ hR]
        refine le_trans (le_of_eq ?_) h1
        rw [h2, hg]; ring
      have hlm : base + Real.log m ≤ Real.log (zbar (2 * n) j) + 2 * β := by
        have h1β : 0 < 1 - β := by linarith
        have h := Real.log_le_log (mul_pos (mul_pos hm0 h1β) hMp) hmz
        rw [Real.log_mul (mul_pos hm0 h1β).ne' hMp.ne', Real.log_mul hm0.ne' h1β.ne'] at h
        have h2 := Real.one_sub_inv_le_log_of_pos h1β
        have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
          rw [inv_le_iff_one_le_mul₀ h1β]
          nlinarith [mul_nonneg hβ0 (show 0 ≤ 1 - 2 * β by linarith)]
        linarith
      have hgoodP : (∑ G ∈ good, Ptaylor L n j G) / good.card ≤
          Real.log m + max CZ 0 * e4 := by
        rw [div_le_iff₀ hg0]
        have h1 : ∑ G ∈ good, Ptaylor L n j G ≤
            ∑ G ∈ good, (Real.log (W G) + max CZ 0 * e4) := by
          refine sum_le_sum fun G hG => ?_
          have := (abs_le.1 (hgood G (mem_filter.1 hG).1 (mem_filter.1 hG).2).2).1
          linarith
        rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
        nlinarith
      set A : ℝ := (∑ G ∈ good, Ptaylor L n j G) / good.card with hA
      have hAP : |A| ≤ Pm := by
        rw [hA, abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun G _ => hP G).trans_eq ?_)
        rw [sum_const, nsmul_eq_mul, mul_comm]
      have hbadP : ∑ G ∈ bad, Ptaylor L n j G ≤ bad.card * Pm := by
        refine (sum_le_sum fun G _ => (le_abs_self _).trans (hP G)).trans_eq ?_
        rw [sum_const, nsmul_eq_mul]
      have hEmu : Emu (2 * n) j (Ptaylor L n j) ≤ A + 2 * β * Pm := by
        unfold Emu
        rw [← hℛ, div_le_iff₀ hR, ← hsplit]
        have h1 : ∑ G ∈ good, Ptaylor L n j G = A * good.card := by
          rw [hA, div_mul_cancel₀ _ hg0.ne']
        have h2 : (bad.card : ℝ) = β * ℛ.card := by rw [hβ, div_mul_cancel₀ _ hR.ne']
        have h3 := mul_le_mul_of_nonneg_left (show -A ≤ Pm by
          have := (abs_le.1 hAP).1; linarith) (mul_nonneg hβ0 hR.le)
        rw [h2] at hbadP
        rw [h1, hg]
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right hβt hPm0
      linarith
    have h64 : (N ^ 6)⁻¹ ≤ e4 := inv_anti₀ (pow_pos hN0 _) (pow_le_pow_right₀ hN1 (by omega))
    have htailP : tail * Pm ≤ CP * e4 := by
      have e : tail * N ^ (2 * L) = (N ^ 6)⁻¹ := by
        rw [htail, hK, pow_add, mul_inv, mul_comm ((N ^ (2 * L))⁻¹), mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hN0.ne'), mul_one]
      rw [hPm, mul_left_comm, e]
      exact mul_le_mul_of_nonneg_left h64 hCP0
    have htailN : tail * N ^ 2 ≤ e4 := by
      have h1 : tail ≤ (N ^ 6)⁻¹ :=
        inv_anti₀ (pow_pos hN0 _) (pow_le_pow_right₀ hN1 (by omega))
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
      rw [he4, show N ^ 6 = N ^ 4 * N ^ 2 by rw [← pow_add], mul_inv, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hN0.ne'), mul_one]
    have htaile : tail ≤ e4 := inv_anti₀ (pow_pos hN0 _) (pow_le_pow_right₀ hN1 (by omega))
    have h1 := mul_le_mul_of_nonneg_left
      (show tail * (3 * N ^ 2 + Pm) ≤ (3 + CP) * e4 by nlinarith)
      (le_max_right Cc 0)
    have h2 := mul_le_mul_of_nonneg_left htaile (show 0 ≤ 2 * max Cr 0 by
      linarith [le_max_right Cr 0])
    have h3 := mul_le_mul_of_nonneg_left htailP (show 0 ≤ 2 * max Cr 0 by
      linarith [le_max_right Cr 0])
    have h4 : B * (N ^ 4)⁻¹ = max CZ 0 * e4 + max CZ 0 * e4 + max Cc 0 * ((3 + CP) * e4)
        + 2 * max Cr 0 * e4 * CP + 2 * max Cr 0 * e4 := by
      rw [hB, ← he4]; ring
    have h5 : 0 ≤ 2 * max Cr 0 * e4 := mul_nonneg (by linarith [le_max_right Cr 0]) he40
    rw [h4]
    nlinarith
  -- sum over the degrees
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h1 := htcn T hT
  have h2 : ((dg n - b : ℕ) : ℝ) * (B * (N ^ 4)⁻¹) ≤ B * N⁻¹ := by
    have h3 : ((dg n - b : ℕ) : ℝ) ≤ N := by
      rw [hNdef]; exact_mod_cast (by unfold dg; omega : dg n - b ≤ 2 * n)
    refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg hB0 (by positivity))).trans ?_
    have h4 : N * (N ^ 4)⁻¹ ≤ N⁻¹ := by
      have e : N * (N ^ 4)⁻¹ = (N ^ 3)⁻¹ := by
        rw [show N ^ 4 = N * N ^ 3 by ring, mul_inv, mul_inv_cancel_left₀ hN0.ne']
      rw [e]
      exact inv_anti₀ hN0 (le_self_pow₀ hN1 (by omega))
    have := mul_le_mul_of_nonneg_left h4 hB0
    linarith
  linarith

end

end OneFactorizations.Sequential
