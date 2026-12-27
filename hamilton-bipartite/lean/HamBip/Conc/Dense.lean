module

public import HamBip.Conc.Variance
public import HamBip.Zero.HamCount
public import LatinSeq.Dense.Main

/-!
# The dense degrees

The proof follows `LatinSeq.DenseCase.stepDense`, with the number of Hamiltonian pairs.
-/

@[expose] public section

namespace HamBip.Conc

open Finset Filter Equiv Polynomial Asymptotics
open LatinSeq (Bip regs Emu bsize Pat inj comps pdens Ymat NormBound NormTailExp OpBound tendsto_bsize)
open LatinSeq.DenseCase
open scoped Classical Topology

noncomputable section

variable {n j : ℕ}

/-! ## `W` at `0` and `1` -/

theorem WH_eval_one (hj : 0 < j) (hjn : j ≤ n) (G : Bip n) :
    (WH G (pdens n j)).eval 1 = (HP G : ℝ) / (n.factorial * (n - 1).factorial * pdens n j ^ (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hj hjn
  have hp0 : 0 < pdens n j := div_pos (by exact_mod_cast hj) hn0
  have h1 : ∀ q : Pr n, ∏ c, ((1 + Ymat G (pdens n j) c (q.1 c)) * (1 + Ymat G (pdens n j) c (q.2 c))) =
      (pdens n j)⁻¹ ^ (2 * n) * (if ∀ c s, edg q c s → G c s then 1 else 0) := by
    intro q
    have e : ∀ c s, 1 + Ymat G (pdens n j) c s = (pdens n j)⁻¹ * (if G c s then 1 else 0) := by
      intro c s
      unfold Ymat
      split_ifs <;> ring
    have i : (∀ c s, edg q c s → G c s) ↔ ∀ c, G c (q.1 c) ∧ G c (q.2 c) := by
      constructor
      · exact fun h c => ⟨h _ _ (.inl rfl), h _ _ (.inr rfl)⟩
      · rintro h c s (rfl | rfl)
        exacts [(h c).1, (h c).2]
    have pr : ∏ c, ((if G c (q.1 c) then (1 : ℝ) else 0) * (if G c (q.2 c) then 1 else 0)) =
        if ∀ c s, edg q c s → G c s then 1 else 0 := by
      have f : ∀ c, (if G c (q.1 c) then (1 : ℝ) else 0) * (if G c (q.2 c) then 1 else 0) =
          if G c (q.1 c) ∧ G c (q.2 c) then 1 else 0 := fun c => by
        rw [ite_and]; split_ifs <;> ring
      simp only [f, prod_boole, mem_univ, true_implies, i]
    have g : ∀ c, (1 + Ymat G (pdens n j) c (q.1 c)) * (1 + Ymat G (pdens n j) c (q.2 c)) =
        ((pdens n j)⁻¹ * (pdens n j)⁻¹) * ((if G c (q.1 c) then 1 else 0) * (if G c (q.2 c) then 1 else 0)) := by
      intro c
      rw [e, e]; ring
    rw [prod_congr rfl fun c _ => g c, prod_mul_distrib, pr, prod_const, card_univ, Fintype.card_fin, ← pow_two,
      ← pow_mul]
  unfold WH
  rw [eval_mul, eval_C, eval_finsetSum]
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one, h1]
  rw [← mul_sum, sum_boole]
  have hc : ((hp n).filter fun q => ∀ c s, edg q c s → G c s).card = HP G := rfl
  rw [hc, HamBip.Zero.hamCount n (le_trans hj hjn), inv_pow, Nat.cast_mul]
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have : ((n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - 1).factorial_ne_zero
  field_simp

theorem WH_eval_zero (hn : 1 ≤ n) (G : Bip n) (p : ℝ) : (WH G p).eval 0 = 1 := by
  have h : ((hp n).card : ℝ) ≠ 0 := by
    rw [HamBip.Zero.hamCount n hn]
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  unfold WH
  rw [eval_mul, eval_C, eval_finsetSum]
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_zero, add_zero, mul_one, prod_const_one,
    sum_const, nsmul_eq_mul]
  rw [inv_mul_cancel₀ h]

theorem natDegree_WH_le (G : Bip n) (p : ℝ) : (WH G p).natDegree ≤ 2 * n := by
  unfold WH
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun q _ => ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 2 fun c _ => ?_).trans ?_
  · have one : ∀ a : ℝ, (1 + C a * X).natDegree ≤ 1 := fun a =>
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    exact natDegree_mul_le.trans (Nat.add_le_add (one _) (one _))
  · rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem WH_pos_log (hj : 0 < j) (hjn : j ≤ n) (G : Bip n) {R : ℝ} (hR : 2 ≤ R)
    (hz : ∀ t : ℂ, ‖t‖ ≤ R → aeval t (WH G (pdens n j)) ≠ 0) :
    0 < (WH G (pdens n j)).eval 1 ∧ |Real.log ((WH G (pdens n j)).eval 1)| ≤ 2 * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hj hjn
  have n1 : 1 ≤ n := le_trans hj hjn
  refine ⟨lt_of_le_of_ne ?_ (Ne.symm ?_), ?_⟩
  · rw [WH_eval_one hj hjn]
    have : 0 < pdens n j := div_pos (by exact_mod_cast hj) hn0
    positivity
  · intro h
    refine hz 1 (by rw [norm_one]; linarith) ?_
    have : aeval ((1 : ℝ) : ℂ) (WH G (pdens n j)) = (((WH G (pdens n j)).eval 1 : ℝ) : ℂ) := by
      rw [aeval_def]
      exact eval₂_at_apply (algebraMap ℝ ℂ) 1
    rw [Complex.ofReal_one] at this
    rw [this, h, Complex.ofReal_zero]
  · have h := OneFactorizations.log_eval_one_approx _ (WH_eval_zero n1 G (pdens n j)) R hR hz 0
    rw [show Icc 1 0 = (∅ : Finset ℕ) from rfl, sum_empty, sub_zero, zero_add, pow_one] at h
    refine h.trans ?_
    have h1 : R⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hR
    have h2 : ((WH G (pdens n j)).natDegree : ℝ) ≤ 2 * n := by exact_mod_cast natDegree_WH_le _ _
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) h1 (by positivity) (by positivity)
    linarith

/-- The exponential tail at dense degrees. -/
lemma dense_tail20 (hT : NormTailExp) : ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 4 * j → j ≤ n →
    Emu n j (fun G => if NormBound 2 n j G then 0 else 1) ≤ Real.exp (-(20 * n)) := by
  obtain ⟨C, hC, h⟩ := hT
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (16 * C ^ 2) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
      (show (0 : ℝ) < 1 / (16 * C ^ 2) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with n hn h1n
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
    rw [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
    exact hn.trans_eq (by ring)
  have hbig : ∀ᶠ n : ℕ in atTop, 16 * (20 * C) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧ C ^ 3 + 2 ≤ (n : ℝ) / 4 := by
    have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp tendsto_natCast_atTop_atTop
    exact (h1.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually_ge_atTop _)
  filter_upwards [hlog, hbig, eventually_ge_atTop 2] with n hl hb h2n j h4 hjn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj : 0 < j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hjn4 : (n : ℝ) / 4 ≤ j := by
    have : (n : ℝ) ≤ 4 * j := by exact_mod_cast h4
    linarith
  set τ : ℝ := 2 * (j : ℝ) ^ (2 / 3 : ℝ) with hτ
  have hτC : C ≤ τ := by
    have h1 : (C ^ 3) ^ (1 / 3 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hb.2]) (by norm_num)
    have h2 : (C ^ 3) ^ (1 / 3 : ℝ) = C := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hC.le (by norm_num)]
    have h3 : (j : ℝ) ^ (1 / 3 : ℝ) ≤ (j : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj) (by norm_num)
    have h4 := Real.rpow_nonneg hj0.le (2 / 3 : ℝ)
    rw [hτ]
    linarith
  refine le_trans ?_ ((h n j h2n hjn τ hτC).trans (Real.exp_le_exp.2 ?_))
  · refine Emu_le fun G _ => ?_
    by_cases hG : NormBound 2 n j G
    · rw [if_pos hG]
      split_ifs <;> norm_num
    · rw [if_neg hG, if_neg (fun h => hG (normBound_of_opBound hj hjn h))]
  -- the exponent
  set m : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hm
  have hm0 : 0 ≤ m := Real.rpow_nonneg hn0.le _
  have hτ2 : (n : ℝ) * m / 4 ≤ τ ^ 2 := by
    have e : τ ^ 2 = 4 * ((j : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ)) := by
      have : ((j : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (j : ℝ) * (j : ℝ) ^ (1 / 3 : ℝ) := by
        rw [sq, ← Real.rpow_add hj0, show (2 / 3 : ℝ) + 2 / 3 = 1 + 1 / 3 by norm_num,
          Real.rpow_add hj0, Real.rpow_one]
      rw [hτ, mul_pow, this]; ring
    have h1 : m / 4 ≤ (j : ℝ) ^ (1 / 3 : ℝ) := by
      have h2 : ((n : ℝ) / 4) ^ (1 / 3 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hjn4 (by norm_num)
      have h3 : m / 4 ≤ ((n : ℝ) / 4) ^ (1 / 3 : ℝ) := by
        rw [Real.div_rpow hn0.le (by norm_num)]
        refine div_le_div_of_nonneg_left hm0 (by positivity) ?_
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
          (show (1 / 3 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      exact h3.trans h2
    have h4 := mul_le_mul hjn4 h1 (by positivity) hj0.le
    rw [e]
    linarith
  have h1 : C * (n * Real.log n) ≤ (n : ℝ) * m / (16 * C) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hn0.le) hC.le
    refine this.trans_eq ?_
    field_simp
  have h2 : (n : ℝ) * m / (4 * C) ≤ τ ^ 2 / C := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hτ2 hC.le
  have h3 : 20 * (n : ℝ) ≤ (n : ℝ) * m / (16 * C) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hb.1 hn0.le
    linarith
  have h4 : (n : ℝ) * m / (4 * C) = 4 * ((n : ℝ) * m / (16 * C)) := by ring
  have h5 : 0 ≤ (n : ℝ) * m / (16 * C) := by positivity
  linarith

/-- The Taylor polynomial is nearly constant on dense degrees. -/
lemma dense_boundedH (hT : TemplatesH) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ j, n ≤ 4 * j → j ≤ n →
    ∀ G ∈ regs n j, |TaylorH L n j G - Emu n j (TaylorH L n j)| ≤ M := by
  obtain ⟨K, v, w, H, hcy, hcyc, C, h⟩ := hT L
  refine ⟨2 * (K * (4 * |C|)), by positivity, ?_⟩
  have hb : ∀ᶠ n : ℕ in atTop, bsize n ≤ n / 4 := by
    filter_upwards [eventually_ge_atTop 20] with n hn
    refine Nat.floor_le_of_le ?_
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 200) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((n / 4 : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (Nat.cast_nonneg _)]
      have h4 : n ≤ (n / 4) ^ 2 := by
        have h5 : 5 ≤ n / 4 := by omega
        have h6 := Nat.mul_le_mul_right (n / 4) h5
        rw [sq]
        omega
      exact_mod_cast h4
    exact h2.trans h3
  filter_upwards [h, hb, eventually_gt_atTop 0] with n hn hbn hn0 j h4 hjn G hG
  obtain ⟨κ, c, hc, heq⟩ := hn j (hbn.trans (by omega)) hjn
  have hj : 0 < j := by omega
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hnj : (n : ℝ) ≤ 4 * j := by exact_mod_cast h4
  have key : ∀ G ∈ regs n j, |TaylorH L n j G - κ| ≤ K * (4 * |C|) := by
    intro G hG
    rw [heq G hG, add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 4 * |C|) fun i _ => ?_).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have h0 : (0 : ℝ) ≤ inj (H i) G := by unfold inj; positivity
    rw [abs_mul, abs_of_nonneg h0]
    have hexp : v i + w i - comps (H i) + 1 ≤ (H i).card := by
      have h1 : 1 ≤ (H i).card := by
        obtain ⟨m, hm, x, y, hxy⟩ := hcy i
        exact card_pos.2 ⟨_, (hxy ⟨0, by omega⟩).1⟩
      have := hcyc i
      omega
    have h1 := inj_le (H i) hG
    have h2 : (j : ℝ) ^ (v i + w i - comps (H i)) * j ≤ (j : ℝ) ^ (H i).card := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hj1 hexp
    have h3 : |c i| * inj (H i) G * j ≤ |C| * n := by
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg (c i))) hj0.le
      refine h4.trans ?_
      have h5 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ |c i| * (n : ℝ) ^ comps (H i) by positivity)
      refine le_trans (le_of_eq (by ring)) (h5.trans ((hc i).trans ?_))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    have h6 := mul_le_mul_of_nonneg_left hnj (abs_nonneg C)
    exact le_of_mul_le_mul_right (by linarith) hj0
  have h1 := key G hG
  have h2 : |Emu n j (TaylorH L n j) - κ| ≤ K * (4 * |C|) := by
    have e : Emu n j (TaylorH L n j) - κ = Emu n j fun G => TaylorH L n j G - κ := by
      rw [Emu_sub, Emu_const hjn]
    rw [e]
    refine (abs_Emu_le _).trans ((Emu_le key).trans_eq (Emu_const hjn _))
  have h3 := abs_sub_le (TaylorH L n j G) κ (Emu n j (TaylorH L n j))
  rw [abs_sub_comm κ] at h3
  linarith

set_option maxHeartbeats 1600000 in
theorem denseMain_of (hNT : LatinSeq.NormTailExp) (hZF : ZeroFreeH) (hTp : TemplatesH)
    (hTV : ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
      Emu n j (fun G => (TaylorH L n j G - Emu n j (TaylorH L n j)) ^ 2) ≤ C * ((j : ℝ)⁻¹) ^ 3) : DenseMainH := by
  obtain ⟨η, hη, L₀, CZ, hZ⟩ := hZF
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨CV, hCV0, hV⟩ := hTV L
  obtain ⟨M, hM0, hM⟩ := dense_boundedH hTp L
  set CZ' : ℝ := |CZ| with hCZ'
  set E : ℝ := Real.exp (M + 1) with hE
  set K1 : ℝ := E * 2 * (64 * CV + CZ' ^ 2) + CZ' + 1 with hK1
  set K2 : ℝ := E ^ 2 * 2 * (64 * CV + CZ' ^ 2) + 1 with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨4 * K2 + 2 * K1, ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  have hsmall : ∀ᶠ n : ℕ in atTop, CZ' + 2 * K1 + 2 * M + 8 ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hb4 : ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 4 * j → bsize n ≤ j := by
    filter_upwards [eventually_ge_atTop 20] with n hn j hj
    refine Nat.floor_le_of_le ?_
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 200) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    refine h2.trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (Nat.cast_nonneg _)]
    have h4 : n ≤ j ^ 2 := by
      have h5 : 5 ≤ j := by omega
      have h6 := Nat.mul_le_mul_right j h5
      rw [sq]
      omega
    exact_mod_cast h4
  filter_upwards [hZ L hL, hV, hM, dense_tail20 hNT, hlim.eventually_ge_atTop 2, hsmall, hb4,
    eventually_ge_atTop 1] with n hZn hVn hMn htail h2 hbig hbn h1n j h4 hjn
  have hb : bsize n ≤ j := hbn j h4
  have hj : 0 < j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
  have hn0 : (0 : ℝ) < n := by linarith
  have hCZ0 : 0 ≤ CZ' := abs_nonneg _
  have hn8 : (8 : ℝ) ≤ n := by linarith
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hb) hη.le)
  set Λb := Emu n j (TaylorH L n j) with hΛb
  set p := pdens n j with hp
  have hp0 : 0 < p := div_pos hj0 hn0
  set D : ℝ := n.factorial * (n - 1).factorial * p ^ (2 * n) with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast (n - 1).factorial_pos
    positivity
  set Δ : Bip n → ℝ := fun G => TaylorH L n j G - Λb with hΔ
  set U : Bip n → ℝ := fun G => (HP G : ℝ) / (D * Real.exp Λb) with hU
  set ε : ℝ := CZ' * ((n : ℝ) ^ 4)⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hn4 : ((n : ℝ) ^ 4)⁻¹ ≤ ((n : ℝ) ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
  have hε1 : ε ≤ 1 := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
    rw [hε, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  -- good graphs
  have hgood : ∀ G ∈ regs n j, NormBound 2 n j G →
      0 < (WH G p).eval 1 ∧ |Real.log ((WH G p).eval 1)| ≤ 2 * n ∧
        |Real.log ((WH G p).eval 1) - TaylorH L n j G| ≤ ε := by
    intro G hG hNB
    obtain ⟨hz, ha⟩ := hZn j hb hjn G hG hNB
    obtain ⟨h5, h6⟩ := WH_pos_log hj hjn G hR hz
    exact ⟨h5, h6, ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
  have hUW : ∀ G : Bip n, U G = (WH G p).eval 1 * Real.exp (-Λb) := by
    intro G
    rw [hp, WH_eval_one hj hjn, ← hp, ← hD, hU, Real.exp_neg]
    simp only
    field_simp
  -- lower bound for the mean of the Taylor polynomial
  have hΛ : -(2 * n + 1 + M) ≤ Λb := by
    have hlt : Emu n j (fun G => if NormBound 2 n j G then 0 else 1) < 1 :=
      (htail j h4 hjn).trans_lt (Real.exp_lt_one_iff.2 (by linarith))
    obtain ⟨G, hG, hNB⟩ := exists_good hjn hlt
    obtain ⟨-, h6, h7⟩ := hgood G hG hNB
    have h8 := hMn j h4 hjn G hG
    rw [abs_le] at h6 h7 h8
    linarith [h6.1, h7.2, h8.2, hε1]
  have hpoint : ∀ G ∈ regs n j,
      |U G - 1 - Δ G| ≤ (E * 2 * (Δ G ^ 2 + ε ^ 2) + ε) +
          Real.exp (7 * n) * (if NormBound 2 n j G then 0 else 1) ∧
      (U G - 1) ^ 2 ≤ E ^ 2 * 2 * (Δ G ^ 2 + ε ^ 2) +
          Real.exp (14 * n) * (if NormBound 2 n j G then 0 else 1) := by
    intro G hG
    have hΔM : |Δ G| ≤ M := hMn j h4 hjn G hG
    by_cases hNB : NormBound 2 n j G
    · rw [if_pos hNB, mul_zero, mul_zero, add_zero, add_zero]
      obtain ⟨h5, -, h7⟩ := hgood G hG hNB
      set θ := Real.log ((WH G p).eval 1) - TaylorH L n j G with hθ
      have hUe : U G = Real.exp (Δ G + θ) := by
        rw [hUW, show Δ G + θ = Real.log ((WH G p).eval 1) + -Λb by rw [hθ, hΔ]; ring,
          Real.exp_add, Real.exp_log h5]
      have hu : |Δ G + θ| ≤ M + 1 := (abs_add_le _ _).trans (add_le_add hΔM (h7.trans hε1))
      obtain ⟨a1, a2⟩ := exp_le_sq hu
      rw [← hUe, ← hE] at a1 a2
      have hsq : (Δ G + θ) ^ 2 ≤ 2 * (Δ G ^ 2 + ε ^ 2) := by
        have h8 : θ ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs θ]
          exact pow_le_pow_left₀ (abs_nonneg _) h7 2
        nlinarith [sq_nonneg (Δ G - θ)]
      constructor
      · have e : U G - 1 - Δ G = (U G - 1 - (Δ G + θ)) + θ := by ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add (a1.trans ?_) h7)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
      · have h9 := pow_le_pow_left₀ (abs_nonneg _) a2 2
        rw [sq_abs, mul_pow, sq_abs] at h9
        refine h9.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    · rw [if_neg hNB, mul_one, mul_one]
      have hU0 : 0 ≤ U G := by rw [hU]; positivity
      have hUb : U G ≤ Real.exp (6 * n + 1 + M) := by
        have h5 : (HP G : ℝ) ≤ n.factorial * (n - 1).factorial := by
          have : HP G ≤ n.factorial * (n - 1).factorial := by
            rw [← HamBip.Zero.hamCount n h1n]
            exact card_le_card (filter_subset _ _)
          exact_mod_cast this
        have h6 : (p⁻¹) ^ (2 * n) ≤ Real.exp (4 * n) := by
          have h7 : p⁻¹ ≤ 4 := by
            rw [hp, pdens, inv_div, div_le_iff₀ hj0]
            exact_mod_cast h4
          have h8 : (4 : ℝ) ≤ Real.exp 2 := by
            have h9 := Real.add_one_le_exp (1 : ℝ)
            have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [this]; nlinarith
          refine (pow_le_pow_left₀ (inv_nonneg.2 hp0.le) (h7.trans h8) (2 * n)).trans_eq ?_
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
        have h10 : U G ≤ (p⁻¹) ^ (2 * n) * Real.exp (-Λb) := by
          have e : (p⁻¹) ^ (2 * n) * Real.exp (-Λb) =
              (n.factorial * (n - 1).factorial : ℝ) / (D * Real.exp Λb) := by
            rw [hD, Real.exp_neg, inv_pow]
            have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
            have : ((n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - 1).factorial_ne_zero
            field_simp
          rw [e, hU]
          exact div_le_div_of_nonneg_right h5 (by positivity)
        refine h10.trans ((mul_le_mul h6 (Real.exp_le_exp.2 (show -Λb ≤ 2 * n + 1 + M by linarith))
          (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq ?_)
        rw [← Real.exp_add]; ring_nf
      have hbig2 : U G + 1 + M ≤ Real.exp (7 * n) := by
        have h5 : Real.exp (6 * n + 1 + M) * (2 + M) ≤ Real.exp (7 * n) := by
          have h6 : 2 + M ≤ Real.exp (1 + M) := by
            have := Real.add_one_le_exp (1 + M); linarith
          refine (mul_le_mul_of_nonneg_left h6 (Real.exp_nonneg _)).trans ?_
          rw [← Real.exp_add, Real.exp_le_exp]
          have h7 : 2 * M + 2 ≤ (n : ℝ) := by linarith
          linarith
        have h8 : (1 : ℝ) ≤ Real.exp (6 * n + 1 + M) := Real.one_le_exp (by positivity)
        have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 1 + M by linarith)
        linarith only [hUb, h5, h9]
      have hΔ' := abs_le.1 hΔM
      constructor
      · have h5 : |U G - 1 - Δ G| ≤ Real.exp (7 * n) := by
          rw [abs_le]; constructor <;> linarith [hΔ'.1, hΔ'.2]
        have h6 : 0 ≤ E * 2 * (Δ G ^ 2 + ε ^ 2) + ε := by positivity
        linarith
      · have h5 : |U G - 1| ≤ Real.exp (7 * n) := by
          rw [abs_le]; constructor <;> linarith
        have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
        rw [sq_abs, ← Real.exp_nat_mul] at h6
        have h7 : ((2 : ℕ) : ℝ) * (7 * n) = 14 * n := by push_cast; ring
        rw [h7] at h6
        have h9 : 0 ≤ E ^ 2 * 2 * (Δ G ^ 2 + ε ^ 2) := by positivity
        linarith
  -- averages
  have hVj : Emu n j (fun G => Δ G ^ 2) ≤ 64 * CV * ((n : ℝ) ^ 3)⁻¹ := by
    refine (hVn j hb hjn).trans ?_
    have h5 : (j : ℝ)⁻¹ ≤ 4 * (n : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hj0 hn0, one_mul]
      exact_mod_cast h4
    have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h5 3) hCV0
    refine h6.trans_eq ?_
    rw [mul_pow, inv_pow]; ring
  have hε2 : ε ^ 2 ≤ CZ' ^ 2 * ((n : ℝ) ^ 3)⁻¹ := by
    rw [hε, mul_pow, inv_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num)))
      (sq_nonneg _)
  have hexp : ∀ a : ℝ, a ≤ 14 → Real.exp (a * n) *
      Emu n j (fun G => if NormBound 2 n j G then 0 else 1) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    intro a ha
    refine (mul_le_mul_of_nonneg_left (htail j h4 hjn) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    have h5 : Real.exp (a * n + -(20 * n)) ≤ Real.exp (-(3 * n)) := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right ha hn0.le
      linarith
    refine h5.trans ?_
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have h6 : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    refine (pow_le_pow_left₀ hn0.le h6 3).trans_eq ?_
    rw [← Real.exp_nat_mul]; norm_num
  have hΔ0 : Emu n j Δ = 0 := by
    rw [hΔ, Emu_sub, Emu_const hjn, ← hΛb, sub_self]
  have hmean : |Emu n j U - 1| ≤ K1 * ((n : ℝ) ^ 3)⁻¹ := by
    have e : Emu n j U - 1 = Emu n j fun G => U G - 1 - Δ G := by
      rw [Emu_sub, Emu_sub, Emu_const hjn, hΔ0, sub_zero]
    rw [e]
    refine (abs_Emu_le _).trans ((Emu_le fun G hG => (hpoint G hG).1).trans ?_)
    rw [Emu_add, Emu_add, Emu_const hjn, Emu_mul, Emu_mul, Emu_add, Emu_const hjn]
    have h5 := hexp 7 (by norm_num)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add hVj hε2) (show 0 ≤ E * 2 by positivity)
    have h7 : ε ≤ CZ' * ((n : ℝ) ^ 3)⁻¹ := mul_le_mul_of_nonneg_left hn4 hCZ0
    rw [hK1]
    linarith
  have hsecond : Emu n j (fun G => (U G - 1) ^ 2) ≤ K2 * ((n : ℝ) ^ 3)⁻¹ := by
    refine (Emu_le fun G hG => (hpoint G hG).2).trans ?_
    rw [Emu_add, Emu_mul, Emu_mul, Emu_add, Emu_const hjn]
    have h5 := hexp 14 le_rfl
    have h6 := mul_le_mul_of_nonneg_left (add_le_add hVj hε2) (show 0 ≤ E ^ 2 * 2 by positivity)
    rw [hK2]
    linarith
  -- conclusion
  have hhalf : |Emu n j U - 1| ≤ 1 / 2 := by
    refine hmean.trans ?_
    have h5 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  set m := Emu n j U with hm
  have hm2 : 1 / 2 ≤ m := by
    have := (abs_le.1 hhalf).1; linarith
  have hm0 : 0 < m := by linarith
  have hzbar : hbar n j = D * Real.exp Λb * m := by
    unfold hbar
    have e : (fun G : Bip n => (HP G : ℝ)) = fun G => (D * Real.exp Λb) * U G := by
      funext G
      rw [hU]
      simp only
      field_simp
    rw [e, Emu_mul]
  constructor
  · have e : Emu n j (fun G => ((HP G : ℝ) / hbar n j - 1) ^ 2) = (m⁻¹) ^ 2 * Emu n j fun G => (U G - m) ^ 2 := by
      rw [← Emu_mul]
      refine congrArg _ (funext fun G => ?_)
      have : (HP G : ℝ) / hbar n j = U G / m := by
        rw [hzbar, hU]
        simp only
        rw [div_div]
      rw [this]
      field_simp
    have hvar : Emu n j (fun G => (U G - m) ^ 2) ≤ Emu n j fun G => (U G - 1) ^ 2 := by
      have e2 : Emu n j (fun G => (U G - 1) ^ 2) =
          Emu n j (fun G => (U G - m) ^ 2) + (m - 1) ^ 2 := by
        have e3 : (fun G : Bip n => (U G - 1) ^ 2) =
            fun G => ((U G - m) ^ 2 + (2 * (m - 1)) * (U G - m)) + (m - 1) ^ 2 := by
          funext G; ring
        rw [e3, Emu_add, Emu_add, Emu_mul, Emu_sub, Emu_const hjn, Emu_const hjn, ← hm]
        ring
      rw [e2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [e]
    have h5 : (m⁻¹) ^ 2 ≤ 4 := by
      have : m⁻¹ ≤ 2 := by rw [inv_le_comm₀ hm0 two_pos]; linarith
      exact (pow_le_pow_left₀ (inv_nonneg.2 hm0.le) this 2).trans_eq (by norm_num)
    refine (mul_le_mul h5 (hvar.trans hsecond) (Emu_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans ?_
    have h6 : 0 ≤ K1 * ((n : ℝ) ^ 3)⁻¹ := by positivity
    linarith
  · rw [hzbar, Real.log_mul (mul_pos hD0 (Real.exp_pos _)).ne' hm0.ne',
      Real.log_mul hD0.ne' (Real.exp_ne_zero _), Real.log_exp]
    have h5 : |Real.log m| ≤ 2 * |m - 1| := by
      have h6 := Real.log_le_sub_one_of_pos hm0
      have h7 := Real.one_sub_inv_le_log_of_pos hm0
      have h8 : -(2 * |m - 1|) ≤ 1 - m⁻¹ := by
        have h9 : 1 - m⁻¹ = (m - 1) / m := by field_simp
        rw [h9, le_div_iff₀ hm0]
        have h10 := neg_abs_le (m - 1)
        have h11 := abs_nonneg (m - 1)
        nlinarith
      rw [abs_le]
      exact ⟨h8.trans h7, h6.trans (by linarith [le_abs_self (m - 1), abs_nonneg (m - 1)])⟩
    rw [show Real.log D + Λb + Real.log m - (Real.log D + Λb) = Real.log m by ring]
    refine h5.trans ?_
    have h6 : 0 ≤ K2 * ((n : ℝ) ^ 3)⁻¹ := by positivity
    linarith

end

theorem stepDenseH : StepDenseH := fun _ z t => denseMain_of LatinSeq.NormExp.normTailExp z t (taylorVarianceH countVariance t)

end HamBip.Conc
