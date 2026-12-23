module

public import MatchingPositivity.Newton

/-! # A function small at a few points has small Newton norm -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

lemma bas_eq_prod {n j i : ℕ} (hj : j ≤ n) :
    bas n j i = ∏ s ∈ range j, ((i : ℝ) - s) / ((n : ℝ) - s) := by
  have h : ∀ m : ℕ, (m.choose j : ℝ) = (∏ s ∈ range j, ((m : ℝ) - s)) / j.factorial := fun m => by
    rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
  rw [bas, h, h, prod_div_distrib, div_div_div_cancel_right₀ (by positivity)]

lemma bas_le_pow {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) : bas n j i ≤ ((i : ℝ) / n) ^ j := by
  rcases Nat.lt_or_ge i j with h | h
  · rw [bas, Nat.choose_eq_zero_of_lt h]; simp; positivity
  rw [bas_eq_prod hj, ← card_range j, ← prod_const, card_range]
  refine Finset.prod_le_prod₀ (fun s hs => ?_) fun s hs => ?_
  · have hs := mem_range.1 hs
    have h1 : (s : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : s + 1 ≤ i)
    have h2 : (i : ℝ) ≤ n := by exact_mod_cast hi
    exact div_nonneg (by linarith) (by linarith)
  · have hs := mem_range.1 hs
    have h1 : (s : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : s + 1 ≤ i)
    have h2 : (i : ℝ) ≤ n := by exact_mod_cast hi
    have h3 : (0 : ℝ) ≤ s := by positivity
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- the point `⌊p n⌋` -/
noncomputable def pt (p : ℝ) (n : ℕ) : ℕ := ⌊p * n⌋₊

lemma pt_le {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) : pt p n ≤ n := by
  apply Nat.floor_le_of_le
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

lemma tendsto_pt {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ => (pt p n : ℝ) / n) atTop (𝓝 p) :=
  (tendsto_nat_floor_mul_div_atTop hp).comp tendsto_natCast_atTop_atTop

lemma pt_div_le {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : (pt p n : ℝ) / n ≤ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hp
  · rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)

lemma tendsto_bas {p : ℝ} (hp : 0 ≤ p) (j : ℕ) :
    Tendsto (fun n : ℕ => bas n j (pt p n)) atTop (𝓝 (p ^ j)) := by
  have h1 : Tendsto (fun n : ℕ => ∏ s ∈ range j, (((pt p n : ℝ)) - s) / ((n : ℝ) - s)) atTop
      (𝓝 (∏ _s ∈ range j, p)) := by
    refine tendsto_finsetProd _ fun s _ => ?_
    have a : Tendsto (fun n : ℕ => (s : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have b : Tendsto (fun n : ℕ => ((pt p n : ℝ) / n - s / n) / (1 - s / n)) atTop
        (𝓝 ((p - 0) / (1 - 0))) :=
      ((tendsto_pt hp).sub a).div (tendsto_const_nhds.sub a) (by norm_num)
    simp only [sub_zero, div_one] at b
    refine b.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [prod_const, card_range] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [bas_eq_prod hn]

/-- Coefficients are controlled one after the other by values at small points. -/
lemma coeff_control {K : ℝ} (hK : 0 < K) (J : ℕ) : ∀ θ : ℝ, 0 < θ →
    ∃ (S : Finset ℝ) (δ : ℝ), (∀ p ∈ S, 0 < p ∧ p < 1) ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : ℕ → ℝ, nnorm n 1 f ≤ K → (∀ p ∈ S, |f (pt p n)| ≤ δ) →
        ∀ j < J, |ncoef n f j| ≤ θ := by
  induction J with
  | zero => intro θ _; exact ⟨∅, 1, by simp, one_pos, by simp⟩
  | succ J ih =>
    intro θ hθ
    -- choose the point
    obtain ⟨p, hp0, hp1, hpK⟩ : ∃ p : ℝ, 0 < p ∧ p < 1 ∧ 4 * K * p ≤ θ := by
      refine ⟨min (1 / 2) (θ / (4 * K)), by positivity, ?_, ?_⟩
      · exact (min_le_left _ _).trans_lt (by norm_num)
      · calc _ ≤ 4 * K * (θ / (4 * K)) := by gcongr; exact min_le_right _ _
          _ = θ := by field_simp
    have hpJ : 0 < p ^ J := by positivity
    set θ' := min θ (θ * p ^ J / (8 * (J + 1))) with hθ'
    have hθ'0 : 0 < θ' := by positivity
    obtain ⟨S, δ, hS, hδ, hev⟩ := ih θ' hθ'0
    refine ⟨insert p S, min δ (θ * p ^ J / 8), ?_, by positivity, ?_⟩
    · intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact ⟨hp0, hp1⟩
      · exact hS q hq
    have hb : ∀ᶠ n : ℕ in atTop, p ^ J / 2 < bas n J (pt p n) :=
      (tendsto_bas hp0.le J).eventually_const_lt (by linarith)
    filter_upwards [hev, hb, eventually_ge_atTop J] with n hn hbn hnJ f hf hfS j hj
    have hlow := hn f hf fun q hq => (hfS q (mem_insert_of_mem hq)).trans (min_le_left _ _)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (hlow j hj).trans (min_le_left _ _)
    -- the new coefficient
    set i := pt p n
    have hi : i ≤ n := pt_le hp1.le n
    have hfi := (hfS p (mem_insert_self _ _)).trans (min_le_right _ _)
    have hN := newton n f hi
    have hsplit : ∑ m ∈ range (n + 1), ncoef n f m * bas n m i =
        ∑ m ∈ range j, ncoef n f m * bas n m i + ncoef n f j * bas n j i +
          ∑ m ∈ Ico (j + 1) (n + 1), ncoef n f m * bas n m i := by
      rw [← sum_range_succ, range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (by omega) (by omega)]
    have h1 : |∑ m ∈ range j, ncoef n f m * bas n m i| ≤ θ * p ^ j / 8 := by
      calc _ ≤ ∑ m ∈ range j, θ' := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
            rw [abs_mul, abs_of_nonneg (bas_nonneg _ _ _)]
            calc _ ≤ θ' * 1 := mul_le_mul (hlow m (mem_range.1 hm)) (bas_le_one hi m)
                  (bas_nonneg _ _ _) hθ'0.le
              _ = _ := mul_one _
        _ = j * θ' := by simp
        _ ≤ (j + 1) * (θ * p ^ j / (8 * (j + 1))) := by
            gcongr
            · linarith
            · exact min_le_right _ _
        _ = _ := by field_simp
    have h2 : |∑ m ∈ Ico (j + 1) (n + 1), ncoef n f m * bas n m i| ≤ K * p ^ (j + 1) := by
      calc _ ≤ ∑ m ∈ Ico (j + 1) (n + 1), |ncoef n f m| * p ^ (j + 1) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
            rw [abs_mul, abs_of_nonneg (bas_nonneg _ _ _)]
            have hm := mem_Ico.1 hm
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc _ ≤ ((i : ℝ) / n) ^ m := bas_le_pow (by omega) hi
              _ ≤ p ^ m := pow_le_pow_left₀ (by positivity) (pt_div_le hp0.le n) _
              _ ≤ _ := pow_le_pow_of_le_one hp0.le hp1.le hm.1
        _ ≤ (∑ m ∈ range (n + 1), |ncoef n f m| * 1 ^ m) * p ^ (j + 1) := by
            simp only [one_pow, mul_one]
            rw [← sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
            intro m hm; exact mem_range.2 (mem_Ico.1 hm).2
        _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)
    have h3 : |ncoef n f j * bas n j i| ≤ θ * p ^ j / 2 := by
      have e : ncoef n f j * bas n j i = f i - ∑ m ∈ range j, ncoef n f m * bas n m i -
          ∑ m ∈ Ico (j + 1) (n + 1), ncoef n f m * bas n m i := by rw [hN, hsplit]; ring
      rw [e]
      have h4 : K * p ^ (j + 1) ≤ θ * p ^ j / 4 := by
        rw [pow_succ]; nlinarith
      have := abs_sub (f i - ∑ m ∈ range j, ncoef n f m * bas n m i)
        (∑ m ∈ Ico (j + 1) (n + 1), ncoef n f m * bas n m i)
      have := abs_sub (f i) (∑ m ∈ range j, ncoef n f m * bas n m i)
      linarith
    rw [abs_mul, abs_of_nonneg (bas_nonneg _ _ _)] at h3
    by_contra hcon
    push Not at hcon
    have : θ * (p ^ j / 2) < |ncoef n f j| * bas n j i :=
      mul_lt_mul'' hcon hbn hθ.le (by positivity)
    linarith

/-- The compactness lemma. -/
theorem norm_control {R R₁ K η : ℝ} (hR : 1 ≤ R) (hRR : R < R₁) (hK : 0 < K) (hη : 0 < η) :
    ∃ (S : Finset ℝ) (δ : ℝ), (∀ p ∈ S, 0 < p ∧ p < 1) ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : ℕ → ℝ, nnorm n R₁ f ≤ K → (∀ p ∈ S, |f (pt p n)| ≤ δ) → nnorm n R f ≤ η := by
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R₁ := by linarith
  have hq : R / R₁ < 1 := (div_lt_one hR1).2 hRR
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (R / R₁) ^ J < η / (2 * K) :=
    exists_pow_lt_of_lt_one (by positivity) hq
  set A := ∑ j ∈ range J, R ^ j
  have hA : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  obtain ⟨S, δ, hS, hδ, hev⟩ := coeff_control hK J (η / (2 * (A + 1))) (by positivity)
  refine ⟨S, δ, hS, hδ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop J] with n hn hnJ f hf hfS
  have hf1 : nnorm n 1 f ≤ K := by
    refine le_trans (sum_le_sum fun j _ => ?_) hf
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one (hR.trans hRR.le) j) (abs_nonneg _)
  have hlow := hn f hf1 hfS
  have hsplit : nnorm n R f = ∑ j ∈ range J, |ncoef n f j| * R ^ j +
      ∑ j ∈ Ico J (n + 1), |ncoef n f j| * R ^ j := by
    rw [nnorm, range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (by omega) (by omega)]
  have h1 : ∑ j ∈ range J, |ncoef n f j| * R ^ j ≤ η / 2 := by
    calc _ ≤ ∑ j ∈ range J, (η / (2 * (A + 1))) * R ^ j :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlow j (mem_range.1 hj)) (by positivity)
      _ = (η / (2 * (A + 1))) * A := by rw [← mul_sum]
      _ ≤ (η / (2 * (A + 1))) * (A + 1) := by gcongr; linarith
      _ = _ := by field_simp
  have h2 : ∑ j ∈ Ico J (n + 1), |ncoef n f j| * R ^ j ≤ η / 2 := by
    calc _ ≤ ∑ j ∈ Ico J (n + 1), (R / R₁) ^ J * (|ncoef n f j| * R₁ ^ j) := by
          refine sum_le_sum fun j hj => ?_
          have : R ^ j = (R / R₁) ^ j * R₁ ^ j := by rw [← mul_pow]; congr 1; field_simp
          rw [this]
          have h3 : (R / R₁) ^ j ≤ (R / R₁) ^ J :=
            pow_le_pow_of_le_one (by positivity) hq.le (mem_Ico.1 hj).1
          calc _ = (R / R₁) ^ j * (|ncoef n f j| * R₁ ^ j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ (R / R₁) ^ J * nnorm n R₁ f := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro m hm; exact mem_range.2 (mem_Ico.1 hm).2
      _ ≤ η / (2 * K) * K := by
          exact mul_le_mul hJ.le hf (nnorm_nonneg hR1.le _) (by positivity)
      _ = _ := by field_simp
  rw [hsplit]; linarith

end MatchingPositivity
