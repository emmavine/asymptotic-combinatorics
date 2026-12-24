module

public import OneFactorizations.Variance.Unconditional

@[expose] public section

/-!
# The dense degrees, from the mean of the Taylor polynomial

The estimate for dense degrees follows from `TaylorMean`, which is proved in `MeanExpansion/Main.lean`.
-/

namespace OneFactorizations.Cumulants

open Finset Filter Polynomial OneFactorizations
open OneFactorizations.Sequential
open OneFactorizations.Variance
open scoped Classical Topology

noncomputable section

/-- The Taylor approximation of `ZeroFree` holds for every large order. -/
def ZeroFreeAt (η : ℝ) (L : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ dg n →
    ∀ G ∈ regs (2 * n) j, NormBound n j G →
      (∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0) ∧
      |Real.log ((Wpoly G (pdens n j)).eval 1) -
          ∑ i ∈ Icc 1 L, iteratedDeriv i
            (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤
        C * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹

/-- The Taylor approximation of `ZeroFree` holds for every large order (adapted from
`zeroFree_of_disc`). -/
theorem zeroFreeAt_of_disc (h : ZeroFreeDisc) :
    ∃ η > (0 : ℝ), ∃ L0 : ℕ, ∃ C : ℝ, ∀ L ≥ L0, ZeroFreeAt η L C := by
  obtain ⟨η, hη, h⟩ := h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n j : ℕ, 1 ≤ bsize n → bsize n ≤ j →
      ((2 * n : ℕ) : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m :=
    ⟨_, fun n j h hj => by rw [hm]; exact pow_le_of_bsize_le h hj 5⟩
  refine ⟨η, hη, ⌈1000 / η⌉₊, 2 * c, fun L hL => ?_⟩
  unfold ZeroFreeAt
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
    have h1 : 1000 / η ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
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

set_option maxHeartbeats 2000000 in
/-- `Variance.dense_main` with the truncation order exposed. -/
theorem dense_main_at (ie : InclusionExpansion) (tpl : Templates) (η : ℝ) (hη : 0 < η) (L : ℕ) (CZ : ℝ)
    (hZF : ZeroFreeAt η L CZ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
      relVar n j ≤ C * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      |Real.log (zbar (2 * n) j) -
          (Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) +
            Emu (2 * n) j (Ptaylor L n j))| ≤ C * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, v, F, _, hχ, CT, hT⟩ := tpl L
  choose Cv hCv0 hCv using fun i => var_inj_dense ie (F i)
  set e_ : Fin K → ℕ := fun i => (F i).edgeFinset.card with he_
  set cb : Fin K → ℝ := fun i => max CT 0 * 2 ^ e_ i with hcb
  have hcb0 : ∀ i, 0 ≤ cb i := fun i => mul_nonneg (le_max_right _ _) (by positivity)
  set B : ℝ := ∑ i, cb i * 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (hcb0 i) zero_le_two
  set V : ℝ := (K : ℝ) * ∑ i, cb i ^ 2 * Cv i with hV
  have hV0 : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hCv0 i))
  set CZ' : ℝ := max CZ 0 with hCZ'
  have hCZ0 : 0 ≤ CZ' := le_max_right _ _
  set T : ℝ := B + CZ' with hTd
  set A : ℝ := 2 * Real.exp T * (1 + CZ' ^ 2) + CZ' with hA
  set A' : ℝ := Real.exp T * (1 + CZ') with hA'
  have hA0 : 0 ≤ A := by positivity
  set D1 : ℝ := A * (V + 1) + 1 with hD1
  set D2 : ℝ := 2 * A' ^ 2 * (V + 1) + 1 with hD2
  have hD10 : 0 ≤ D1 := by positivity
  have hD20 : 0 ≤ D2 := by positivity
  refine ⟨4 * D2 + 2 * D1, ?_⟩
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hr0 : Tendsto (fun n : ℕ => D1 * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).comp hNt).const_mul D1
  have hall : ∀ᶠ n in atTop, ∀ i, ∀ j, n ≤ j → j ≤ dg n →
      Var (2 * n) j (inj (F i)) ≤
        Cv i * (((2 * n : ℕ) : ℝ) ^ (2 * v i) * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    eventually_all.2 hCv
  filter_upwards [hZF, hT, hall, dense_norm_tail,
    hNt.eventually_ge_atTop ((Real.exp T + 1 + B) ^ 2), hNt.eventually_ge_atTop 4,
    hr0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n hzf htp hvar htail hNbig hN4 hsmall _ hn0 j hj hjd
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNd
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNn : N = 2 * (n : ℝ) := by rw [hNd]; push_cast; ring
  have hbn : bsize n ≤ n := by
    have h : bsize n < n + 1 := by
      unfold bsize
      refine (Nat.floor_lt (Real.rpow_nonneg (by positivity) _)).2 ?_
      rw [← hNd]
      have h3 : N ^ ((1 : ℝ) / 200) ≤ N ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      refine h3.trans_lt ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]
      have h4 : (2 : ℝ) ≤ n := by linarith
      push_cast
      nlinarith
    omega
  have hj1 : 1 ≤ j := by omega
  have hbj : bsize n ≤ j := hbn.trans hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjN : N ≤ 2 * (j : ℝ) := by
    rw [hNn]; exact_mod_cast (by omega : 2 * n ≤ 2 * j)
  have hjdr : (j : ℝ) ≤ dg n := by exact_mod_cast hjd
  have hd0 : (0 : ℝ) < dg n := by linarith
  set p := pdens n j with hp
  have hp0 : 0 < p := div_pos hj0 hd0
  have hp1 : p ≤ 1 := by rw [hp]; unfold pdens; rw [div_le_one hd0]; exact hjdr
  have hp2 : p⁻¹ ≤ 2 := by
    rw [hp]; unfold pdens
    rw [inv_div, div_le_iff₀ hj0]
    exact_mod_cast (by unfold dg at *; omega : dg n ≤ 2 * j)
  set Mc : ℝ := ((matchings (2 * n)).card : ℝ) with hMc
  have hMcpos : (0 : ℝ) < Mc := by
    rw [hMc]; exact_mod_cast Entropy.card_matchings_pos hn0
  have hM : (matchings (2 * n)).card ≠ 0 := (Entropy.card_matchings_pos hn0).ne'
  have hMcN : Mc ≤ N ^ (2 * n) := by
    have h : (matchings (2 * n)).card ≤ (2 * n) ^ (2 * n) := by
      have h1 : (matchings (2 * n)).card ≤ (2 * n).factorial := by
        refine (card_le_univ _).trans_eq ?_
        rw [Fintype.card_perm, Fintype.card_fin]
      exact h1.trans (Nat.factorial_le_pow _)
    rw [hMc, hNd]; exact_mod_cast h
  have hne : (regs (2 * n) j).Nonempty := by
    have h := zbar_pos hn0 (j := j) hj1 hjd
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    unfold zbar Emu at h
    rw [h0] at h
    simp at h
  set R := regs (2 * n) j with hR
  have hRc : (0 : ℝ) < R.card := by exact_mod_cast hne.card_pos
  set r : ℝ := N ^ (-(3 / 2 : ℝ)) with hr
  have hr0' : 0 ≤ r := Real.rpow_nonneg hN0.le _
  set e4 : ℝ := (N ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  have he41 : e4 ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
  have he4r : e4 ≤ r := by
    have e : e4 = N ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg hN0.le, he4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, hr]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  -- the Taylor polynomial
  obtain ⟨κ, c, hc, hP⟩ := htp j hbj hjd
  set m : ℝ := Emu (2 * n) j (Ptaylor L n j) with hm
  set E : Fin K → ℝ := fun i => Emu (2 * n) j (inj (F i)) with hE
  set X : SimpleGraph (Fin (2 * n)) → ℝ := fun G => Ptaylor L n j G - m with hX
  have hcN : ∀ i, |c i| * N ^ v i ≤ cb i := by
    intro i
    have h1 := hc i
    set χ := Nat.card (F i).ConnectedComponent with hχd
    have h2 : |c i| * N ^ χ * (j : ℝ) ^ e_ i ≤ max CT 0 * N :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le)
    have h3 : |c i| * N ^ (χ + e_ i) ≤ cb i * N := by
      have h4 : N ^ e_ i ≤ 2 ^ e_ i * (j : ℝ) ^ e_ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hN0.le hjN _
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (abs_nonneg (c i)) (pow_nonneg hN0.le χ))
      have h6 := mul_le_mul_of_nonneg_left h2 (pow_nonneg zero_le_two (e_ i) : (0:ℝ) ≤ 2 ^ e_ i)
      rw [pow_add, ← mul_assoc]
      refine h5.trans (le_trans (le_of_eq ?_) (h6.trans_eq ?_))
      · ring
      · rw [hcb]; ring
    have h7 : N ^ (v i + 1) ≤ N ^ (χ + e_ i) :=
      pow_le_pow_right₀ hN1 (by rw [he_, add_comm χ]; exact hχ i)
    have h8 := (mul_le_mul_of_nonneg_left h7 (abs_nonneg (c i))).trans h3
    rw [pow_succ, ← mul_assoc] at h8
    exact le_of_mul_le_mul_right h8 hN0
  have hinj : ∀ i (G : SimpleGraph (Fin (2 * n))), 0 ≤ inj (F i) G ∧ inj (F i) G ≤ N ^ v i := by
    intro i G
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have h : (univ.filter fun φ : Fin (v i) ↪ Fin (2 * n) => (F i).map φ ≤ G).card
        ≤ (2 * n) ^ v i := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    unfold Sequential.inj
    rw [hNd]
    exact_mod_cast h
  have hEb : ∀ i, 0 ≤ E i ∧ E i ≤ N ^ v i := by
    intro i
    simp only [hE]
    unfold Emu
    rw [← hR]
    refine ⟨div_nonneg (sum_nonneg fun G _ => (hinj i G).1) hRc.le, ?_⟩
    rw [div_le_iff₀ hRc]
    refine (sum_le_card_nsmul _ _ _ fun G _ => (hinj i G).2).trans_eq ?_
    rw [nsmul_eq_mul, mul_comm]
  have hmE : m = κ + ∑ i, c i * E i := by
    simp only [hm, hE]
    unfold Emu
    rw [← hR, sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hRc.ne', sum_comm, sum_div]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← mul_sum, mul_div_assoc]
  have hXc : ∀ G ∈ R, X G = ∑ i, c i * (inj (F i) G - E i) := by
    intro G hG
    simp only [hX]
    rw [hP G hG, hmE]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have hX0 : ∑ G ∈ R, X G = 0 := by
    have : m * R.card = ∑ G ∈ R, Ptaylor L n j G := by
      simp only [hm]
      unfold Emu
      rw [← hR, div_mul_cancel₀ _ hRc.ne']
    simp only [hX]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← this]
    ring
  have hXB : ∀ G ∈ R, |X G| ≤ B := by
    intro G hG
    rw [hXc G hG, hB]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have h1 : |inj (F i) G - E i| ≤ N ^ v i * 2 := by
      have := hinj i G
      have := hEb i
      rw [abs_le]; constructor <;> linarith
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcN i) zero_le_two
  have hX2 : ∑ G ∈ R, X G ^ 2 ≤ R.card * (V * r) := by
    have h1 : ∀ G ∈ R, X G ^ 2 ≤ (K : ℝ) * ∑ i, c i ^ 2 * (inj (F i) G - E i) ^ 2 := by
      intro G hG
      rw [hXc G hG]
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K)))
        (f := fun i => c i * (inj (F i) G - E i))
      rw [card_univ, Fintype.card_fin] at h
      simpa only [mul_pow] using h
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_comm]
    have h2 : ∀ i, ∑ G ∈ R, c i ^ 2 * (inj (F i) G - E i) ^ 2 ≤
        R.card * (cb i ^ 2 * Cv i * r) := by
      intro i
      have h3 : ∑ G ∈ R, (inj (F i) G - E i) ^ 2 = R.card * Var (2 * n) j (inj (F i)) := by
        unfold Var Emu
        rw [← hR, mul_div_cancel₀ _ hRc.ne']
        rfl
      rw [← mul_sum, h3, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hRc.le
      refine (mul_le_mul_of_nonneg_left (hvar i j hj hjd) (sq_nonneg _)).trans ?_
      have h4 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (pow_nonneg hN0.le _)) (hcN i) 2
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm (v i)] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hCv0 i) hr0')
      refine le_trans (le_of_eq ?_) (h5.trans_eq ?_)
      · ring
      · ring
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h2 i) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← mul_sum, ← sum_mul, hV]
    ring
  -- the graphs satisfying the norm bound
  set W : SimpleGraph (Fin (2 * n)) → ℝ := fun G => (Wpoly G p).eval 1 with hW
  set Y : SimpleGraph (Fin (2 * n)) → ℝ := fun G => W G * Real.exp (-m) with hY
  have hZW : ∀ G : SimpleGraph (Fin (2 * n)), (Z G : ℝ) = Mc * p ^ n * W G := fun G =>
    Wpoly_eval_one G hp0.ne' hM
  have hMp : 0 < Mc * p ^ n := mul_pos hMcpos (pow_pos hp0 _)
  have hgood : ∀ G ∈ R, NormBound n j G →
      0 < W G ∧ ∃ s : ℝ, |s| ≤ CZ' * e4 ∧ Y G = Real.exp (X G + s) := by
    intro G hG hnb
    obtain ⟨hz, happ⟩ := hzf j hbj hjd G hG hnb
    have hpos : 0 < W G := by
      by_contra hneg
      push Not at hneg
      have h0 : W G = (Wpoly G p).eval 1 := rfl
      have h00 := (Wpoly_facts hn0 hj1 hjd G hM).1
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
        (Wpoly G p).continuous.continuousOn
        (show (0:ℝ) ∈ Set.Icc ((Wpoly G p).eval 1) ((Wpoly G p).eval 0) by
          rw [← h0, h00]; exact ⟨hneg, zero_le_one⟩)
      refine hz (t : ℂ) ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2.trans (Real.one_le_rpow (by exact_mod_cast hj1) hη.le)
      · rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, ← hp,
          show (Wpoly G p).eval t = 0 from ht0, map_zero]
    refine ⟨hpos, Real.log (W G) - Ptaylor L n j G,
      happ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he40), ?_⟩
    have e : X G + (Real.log (W G) - Ptaylor L n j G) = Real.log (W G) + -m := by
      simp only [hX]; ring
    rw [e, Real.exp_add, Real.exp_log hpos]
  have hsT : ∀ G ∈ R, ∀ s : ℝ, |s| ≤ CZ' * e4 → |X G + s| ≤ T := by
    intro G hG s hs
    refine (abs_add_le _ _).trans (add_le_add (hXB G hG) (hs.trans ?_))
    exact mul_le_of_le_one_right hCZ0 he41
  set q : ℝ := (N ^ (6 * (2 * n)))⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hqc : ((R.filter fun G => ¬ NormBound n j G).card : ℝ) ≤ q * R.card := htail j hj hjd
  have hq1 : q < 1 := by
    refine inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
  obtain ⟨G0, hG0, hnb0⟩ : ∃ G ∈ R, NormBound n j G := by
    by_contra h
    push Not at h
    rw [filter_true_of_mem h] at hqc
    have := mul_lt_mul_of_pos_right hq1 hRc
    linarith
  set M : ℝ := Real.exp T * N ^ (2 * (2 * n)) with hMd
  have hMm : Real.exp (-m) ≤ Real.exp T * Mc := by
    obtain ⟨hpos, s, hs, hYs⟩ := hgood G0 hG0 hnb0
    have h1 : Y G0 ≤ Real.exp T := by
      rw [hYs]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hsT G0 hG0 s hs))
    have h2 : 1 ≤ Mc * W G0 := by
      have h3 : 0 < Z G0 := by
        have : (0 : ℝ) < Z G0 := by rw [hZW]; exact mul_pos hMp hpos
        exact_mod_cast this
      have h4 : (1 : ℝ) ≤ Z G0 := by exact_mod_cast h3
      rw [hZW] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
      exact mul_le_of_le_one_right hMcpos.le (pow_le_one₀ hp0.le hp1)
    calc Real.exp (-m) ≤ Mc * W G0 * Real.exp (-m) := le_mul_of_one_le_left (Real.exp_pos _).le h2
      _ = Mc * Y G0 := by simp only [hY]; ring
      _ ≤ Mc * Real.exp T := mul_le_mul_of_nonneg_left h1 hMcpos.le
      _ = Real.exp T * Mc := mul_comm _ _
  have hbadY : ∀ G ∈ R, ¬ NormBound n j G → |Y G| ≤ M := by
    intro G _ _
    have hW0 : 0 ≤ W G := by
      have : 0 ≤ Mc * p ^ n * W G := by rw [← hZW]; positivity
      exact nonneg_of_mul_nonneg_right this hMp
    have hW2 : W G ≤ N ^ (2 * n) := by
      have h1 : (Z G : ℝ) ≤ Mc := by
        rw [hMc]; exact_mod_cast card_filter_le _ _
      rw [hZW] at h1
      have h2 : p ^ n * W G ≤ 1 := by
        rw [mul_assoc] at h1
        exact le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) hMcpos
      have h3 : W G ≤ p⁻¹ ^ n := by
        rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hp0 _), mul_comm]
        exact h2
      refine h3.trans ((pow_le_pow_left₀ (inv_nonneg.2 hp0.le) (hp2.trans (by linarith)) n).trans
        (pow_le_pow_right₀ hN1 (by omega)))
    have h4 : Real.exp (-m) ≤ Real.exp T * N ^ (2 * n) :=
      hMm.trans (mul_le_mul_of_nonneg_left hMcN (Real.exp_pos _).le)
    have h5 := mul_le_mul hW2 h4 (Real.exp_pos _).le (pow_nonneg hN0.le _)
    rw [abs_of_nonneg (mul_nonneg hW0 (Real.exp_pos _).le), hMd,
      show 2 * (2 * n) = 2 * n + 2 * n by ring, pow_add]
    exact h5.trans_eq (by ring)
  have hqe : q * (M + 1 + B) ^ 2 ≤ e4 := by
    set k : ℝ := Real.exp T + 1 + B with hk
    have hMk : M + 1 + B ≤ k * N ^ (2 * (2 * n)) := by
      have h1 : (1 : ℝ) ≤ N ^ (2 * (2 * n)) := one_le_pow₀ hN1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + B by linarith)
      rw [hMd, hk]
      linarith
    have h0 : 0 ≤ M + 1 + B := by
      have : 0 ≤ M := by positivity
      linarith
    have h3 := pow_le_pow_left₀ h0 hMk 2
    rw [mul_pow, ← pow_mul] at h3
    refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hNbig
      (pow_nonneg hN0.le _))) hq0).trans ?_
    rw [← pow_succ', hq, he4, inv_mul_le_iff₀ (pow_pos hN0 _), ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hN0 _), ← pow_add]
    have hn2 : 2 ≤ n := by
      have : (4 : ℝ) ≤ 2 * (n : ℝ) := by rw [← hNn]; exact hN4
      exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
    exact pow_le_pow_right₀ hN1 (by omega)
  have hg1 : ∀ G ∈ R, NormBound n j G → |Y G - 1 - X G| ≤ A * (X G ^ 2 + e4) := by
    intro G hG hnb
    obtain ⟨_, s, hs, hYs⟩ := hgood G hG hnb
    have h := (exp_bounds (hsT G hG s hs)).2
    have e : Y G - 1 - X G = (Real.exp (X G + s) - 1 - (X G + s)) + s := by rw [hYs]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h hs).trans ?_)
    have hs2 : s ^ 2 ≤ CZ' ^ 2 * e4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs, mul_pow] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [sq]; exact mul_le_of_le_one_left he40 he41
    have h2 : (X G + s) ^ 2 ≤ 2 * X G ^ 2 + 2 * (CZ' ^ 2 * e4) := by
      nlinarith [sq_nonneg (X G - s)]
    refine (add_le_add (mul_le_mul_of_nonneg_left h2 (Real.exp_pos T).le) le_rfl).trans ?_
    have p1 : 0 ≤ Real.exp T * X G ^ 2 * CZ' ^ 2 := by positivity
    have p2 : 0 ≤ Real.exp T * e4 := by positivity
    have p3 : 0 ≤ CZ' * X G ^ 2 := mul_nonneg hCZ0 (sq_nonneg _)
    rw [hA]; nlinarith
  have hg2 : ∀ G ∈ R, NormBound n j G → |Y G - 1| ≤ A' * (|X G| + e4) := by
    intro G hG hnb
    obtain ⟨_, s, hs, hYs⟩ := hgood G hG hnb
    have h := (exp_bounds (hsT G hG s hs)).1
    rw [hYs]
    refine h.trans ?_
    rw [hA', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (abs_add_le _ _).trans ((add_le_add le_rfl hs).trans ?_)
    have p1 : 0 ≤ CZ' * |X G| := mul_nonneg hCZ0 (abs_nonneg _)
    nlinarith
  have hmom := moments R hne (NormBound n j) X Y (V := V * r) hX0 hX2 hXB hg1 hg2 hbadY hqc hA0
    he40 (by positivity) hB0 hqe hq0
  set μ : ℝ := (∑ G ∈ R, Y G) / R.card with hμ
  have hμ1 : |μ - 1| ≤ D1 * r := by
    refine hmom.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left he4r hA0
    have e : D1 * r = A * (V * r) + A * r + r := by rw [hD1]; ring
    rw [mul_add]
    linarith
  have hY2 : (∑ G ∈ R, (Y G - 1) ^ 2) / R.card ≤ D2 * r := by
    refine hmom.2.trans ?_
    have h0 : e4 ^ 2 ≤ r := by
      refine le_trans ?_ he4r
      rw [sq]; exact mul_le_of_le_one_left he40 he41
    have h1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2 * A' ^ 2 by positivity)
    have e : D2 * r = 2 * A' ^ 2 * (V * r) + 2 * A' ^ 2 * r + r := by rw [hD2]; ring
    rw [mul_add]
    linarith
  have hμh : 1 / 2 ≤ μ := by
    have h1 := (abs_le.1 (hμ1.trans hsmall)).1
    linarith only [h1]
  have hμ0 : 0 < μ := by linarith only [hμh]
  have hZY : ∀ G : SimpleGraph (Fin (2 * n)), (Z G : ℝ) = Mc * p ^ n * Real.exp m * Y G := by
    intro G
    rw [hZW]
    simp only [hY]
    rw [Real.exp_neg]
    field_simp
  have hz : zbar (2 * n) j = Mc * p ^ n * Real.exp m * μ := by
    unfold zbar Emu
    rw [← hR, sum_congr rfl fun G _ => hZY G, ← mul_sum, mul_div_assoc]
  constructor
  · have h1 : relVar n j = (∑ G ∈ R, (Y G - μ) ^ 2) / R.card / μ ^ 2 := by
      unfold relVar Emu
      rw [← hR, div_right_comm]
      congr 1
      rw [sum_div]
      refine sum_congr rfl fun G _ => ?_
      have h2 : (Z G : ℝ) / zbar (2 * n) j = Y G / μ := by
        rw [hZY, hz, mul_div_mul_left _ _ (mul_pos hMp (Real.exp_pos _)).ne']
      dsimp only
      rw [h2, div_sub_one hμ0.ne', div_pow]
    have h3 : (∑ G ∈ R, (Y G - μ) ^ 2) / R.card ≤ (∑ G ∈ R, (Y G - 1) ^ 2) / R.card := by
      have hs : ∑ G ∈ R, Y G = μ * R.card := by rw [hμ, div_mul_cancel₀ _ hRc.ne']
      have e : ∑ G ∈ R, (Y G - 1) ^ 2 = ∑ G ∈ R, (Y G - μ) ^ 2 + R.card * (μ - 1) ^ 2 := by
        have e1 : ∀ G ∈ R, (Y G - 1) ^ 2 =
            (Y G - μ) ^ 2 + (2 * (μ - 1) * Y G + (1 - μ ^ 2)) := fun _ _ => by ring
        rw [sum_congr rfl e1, sum_add_distrib, sum_add_distrib, ← mul_sum, hs, sum_const,
          nsmul_eq_mul]
        ring
      refine div_le_div_of_nonneg_right ?_ hRc.le
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg hRc.le (sq_nonneg _))
    rw [h1, div_le_iff₀ (pow_pos hμ0 2)]
    refine (h3.trans hY2).trans ?_
    have h4 : 1 / 4 ≤ μ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) hμh 2
      norm_num at this ⊢
      exact this
    have h5 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (show 0 ≤ 4 * D2 + 2 * D1 by linarith only [hD10, hD20]) hr0')
    have h6 := mul_nonneg hD10 hr0'
    linarith only [h5, h6]
  · rw [hz, Real.log_mul (mul_pos hMp (Real.exp_pos _)).ne' hμ0.ne',
      Real.log_mul hMp.ne' (Real.exp_pos _).ne', Real.log_exp]
    have e : Real.log (Mc * p ^ n) + m + Real.log μ - (Real.log (Mc * p ^ n) + m) =
        Real.log μ := by ring
    rw [e]
    have hlog : |Real.log μ| ≤ 2 * |μ - 1| := by
      have h1 := Real.log_le_sub_one_of_pos hμ0
      have h2 := Real.one_sub_inv_le_log_of_pos hμ0
      have h3 : -(2 * |μ - 1|) ≤ 1 - μ⁻¹ := by
        have e1 : 1 - μ⁻¹ = (μ - 1) * μ⁻¹ := by field_simp
        have h4 : μ⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hμ0 zero_lt_two, ← one_div]; exact hμh
        have h5 : |(μ - 1) * μ⁻¹| ≤ 2 * |μ - 1| := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hμ0), mul_comm 2]
          exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        rw [e1]; exact (abs_le.1 h5).1
      rw [abs_le]
      refine ⟨h3.trans h2, h1.trans ?_⟩
      have h9 := le_abs_self (μ - 1)
      have h10 := abs_nonneg (μ - 1)
      linarith only [h9, h10]
    refine hlog.trans ?_
    have h7 := mul_nonneg hD20 hr0'
    linarith only [h7, hμ1]

/-- The mean of the Taylor polynomial for every large order, up to `o(1/N)`. -/
def TaylorMean : Prop :=
  ∃ L0 : ℕ, ∀ L ≥ L0, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, n ≤ j → j ≤ dg n →
    let a := (1 - pdens n j) / pdens n j
    |Emu (2 * n) j (Ptaylor L n j) - (a / 4 + (5 * a + a ^ 2) / (12 * (2 * n : ℕ)))| ≤
      ε / (2 * n : ℕ)

theorem denseExpansion_of_taylorMean (h : TaylorMean) : DenseExpansion := by
  obtain ⟨L0, hmean⟩ := h
  obtain ⟨η, hη, L1, CZ, hz⟩ := zeroFreeAt_of_disc (zeroFreeDisc_of_rook ClusterExpansion.rookDisc)
  set L := max L0 L1 with hL
  obtain ⟨C, hd⟩ := dense_main_at Inclusion.inclusionExpansion templates η hη L CZ (hz L (le_max_right _ _))
  intro ε hε
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hsmall : Tendsto (fun n : ℕ => C * ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hNt).const_mul C
  filter_upwards [hd, hmean L (le_max_left _ _) (ε / 2) (half_pos hε),
    hsmall.eventually_le_const (half_pos hε), eventually_gt_atTop 0] with n h1 h2 h3 hn j hj hjd
  have e1 := (h1 j hj hjd).2
  have e2 := h2 j hj hjd
  simp only at e2 ⊢
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  have e3 : C * N ^ (-(3 / 2 : ℝ)) ≤ ε / 2 / N := by
    have h4 : N ^ (-(3 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) / N := by
      rw [eq_div_iff hN0.ne']
      conv_lhs => arg 2; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN0]; norm_num
    rw [h4, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3 hN0.le
  have e4 : ε / 2 / N + ε / 2 / N = ε / N := by ring
  have h5 := e1.trans e3
  rw [abs_le] at h5 e2 ⊢
  constructor <;> linarith [h5.1, h5.2, e2.1, e2.2]

theorem stepDense'_of_taylorMean (h : TaylorMean) : StepDense' :=
  fun _ _ _ _ => denseExpansion_of_taylorMean h

end

end OneFactorizations.Cumulants

