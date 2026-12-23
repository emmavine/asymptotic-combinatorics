module

public import MatchingPositivity.LimitCoeff
public import MatchingPositivity.Normal
public import MatchingPositivity.Control

/-! # Tightness and second moments -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

section avg
variable {n d : ℕ}

lemma avg_nonneg {F : Equiv.Perm (Pt n d) → ℝ} (h : ∀ π, 0 ≤ F π) : 0 ≤ avg F :=
  div_nonneg (sum_nonneg fun π _ => h π) (by positivity)

lemma avg_mono {F G : Equiv.Perm (Pt n d) → ℝ} (h : ∀ π, F π ≤ G π) : avg F ≤ avg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun π _ => h π) (by positivity)

lemma avg_add (F G : Equiv.Perm (Pt n d) → ℝ) : avg (fun π => F π + G π) = avg F + avg G := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub (F G : Equiv.Perm (Pt n d) → ℝ) : avg (fun π => F π - G π) = avg F - avg G := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_smul (a : ℝ) (F : Equiv.Perm (Pt n d) → ℝ) : avg (fun π => a * F π) = a * avg F := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_sum {ι : Type*} (s : Finset ι) (F : ι → Equiv.Perm (Pt n d) → ℝ) :
    avg (fun π => ∑ a ∈ s, F a π) = ∑ a ∈ s, avg (F a) := by
  simp only [avg]; rw [sum_comm, sum_div]

lemma avg_const (a : ℝ) : avg (n := n) (d := d) (fun _ => a) = a := by
  have : ((n * d).factorial : ℝ) ≠ 0 := by positivity
  simp [avg, Fintype.card_perm]; field_simp

/-- Cauchy-Schwarz -/
lemma avg_mul_sq_le (F G : Equiv.Perm (Pt n d) → ℝ) :
    avg (fun π => F π * G π) ^ 2 ≤ avg (fun π => F π ^ 2) * avg (fun π => G π ^ 2) := by
  simp only [avg]
  rw [div_pow, div_mul_div_comm, sq ((n * d).factorial : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

lemma avg_abs_le {F : Equiv.Perm (Pt n d) → ℝ} : avg (fun π => |F π|) ≤ √(avg (fun π => F π ^ 2)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := avg_mul_sq_le (fun π => |F π|) (fun _ => 1)
  simpa [avg_const] using this

end avg

/-- Tightness of the Newton norm. -/
theorem tightness {d : ℕ} (hd : 3 ≤ d) : ∃ R₁ C : ℝ, 1 < R₁ ∧ 0 < C ∧ ∀ n : ℕ,
    avg (n := n) (d := d) (fun π => nnorm n R₁ (W π)) ≤ C := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, ρ, hC, hρ0, hρ1, hV⟩ := VV_decay hd
  have hs : √ρ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hρ1
  -- choice of the radius
  obtain ⟨R, hR1, hR2, hR3⟩ : ∃ R : ℝ, 1 < R ∧ R < d - 1 ∧
      √ρ * Real.exp (1 / (1 - R / (d - 1)) * (R - 1)) < 1 := by
    have hc : ContinuousAt (fun R : ℝ => √ρ * Real.exp (1 / (1 - R / ((d : ℝ) - 1)) * (R - 1))) 1 := by
      have : (1 : ℝ) - 1 / ((d : ℝ) - 1) ≠ 0 := by
        have : 1 / ((d : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      fun_prop (disch := assumption)
    have h1 : ∀ᶠ R in 𝓝 (1 : ℝ), √ρ * Real.exp (1 / (1 - R / ((d : ℝ) - 1)) * (R - 1)) < 1 :=
      hc.eventually_lt continuousAt_const (by simpa using hs)
    have h2 : ∀ᶠ R in 𝓝 (1 : ℝ), R < (d : ℝ) - 1 := eventually_lt_nhds (by linarith)
    have h3 : ∀ᶠ R in 𝓝[>] (1 : ℝ), 1 < R := eventually_mem_nhdsWithin
    obtain ⟨R, a, b, c⟩ := (h3.and ((h2.and h1).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨R, a, b, c⟩
  set b := √ρ * Real.exp (1 / (1 - R / ((d : ℝ) - 1)) * (R - 1))
  have hb0 : 0 ≤ b := by positivity
  refine ⟨R, √C * (1 - b)⁻¹, hR1, by
    have : 0 < 1 - b := by linarith
    positivity, fun n => ?_⟩
  have h1 : ∀ π : Equiv.Perm (Pt n d), nnorm n R (W π) ≤
      ∑ k ∈ range (n + 1), |TT k π| * nnorm n R (PP n d k) := by
    intro π
    rw [nnorm_congr fun i hi => W_expand hd hi π]
    refine (nnorm_sum_le (by linarith) _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    have : (fun i => PP n d k i * TT k π) = fun i => TT k π * PP n d k i := by ext; ring
    rw [this, nnorm_smul]
  refine (avg_mono h1).trans ?_
  rw [avg_sum]
  calc _ ≤ ∑ k ∈ range (n + 1), √C * b ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk : k ≤ n := by have := mem_range.1 hk; omega
        have e : (fun π : Equiv.Perm (Pt n d) => |TT k π| * nnorm n R (PP n d k)) =
          fun π => nnorm n R (PP n d k) * |TT k π| := by ext; ring
        rw [e, avg_smul]
        have h2 : avg (n := n) (d := d) (fun π => |TT k π|) ≤ √C * √ρ ^ k := by
          refine avg_abs_le.trans ?_
          refine Real.sqrt_le_iff.2 ⟨by positivity, ((avg_TT_sq hd hk).trans (hV n k hk)).trans
            (le_of_eq ?_)⟩
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hC.le, Real.sq_sqrt hρ0.le]
        have h3 := PP_norm hd hk hR1.le hR2
        calc _ ≤ Real.exp (1 / (1 - R / ((d : ℝ) - 1)) * (R - 1)) ^ k * (√C * √ρ ^ k) :=
              mul_le_mul h3 h2 (avg_nonneg fun _ => abs_nonneg _) (by positivity)
          _ = _ := by rw [mul_pow]; ring
    _ ≤ √C * (1 - b)⁻¹ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [← tsum_geometric_of_lt_one hb0 hR3]
        exact (summable_geometric_of_lt_one hb0 hR3).sum_le_tsum _ fun _ _ => by positivity

lemma avg_W_sq {n d i : ℕ} (hd : 3 ≤ d) (hi : i ≤ n) :
    avg (n := n) (d := d) (fun π => W π i ^ 2) ≤
      ∑ k ∈ range (n + 1), PP n d k i ^ 2 * VV n d k := by
  have h1 : ∀ π : Equiv.Perm (Pt n d), W π i ^ 2 = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (PP n d k i * PP n d j i) * (TT k π * TT j π) := by
    intro π
    rw [W_expand hd hi, sq, sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [avg_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.1 hk; omega
  rw [avg_sum, sum_eq_single k]
  · rw [avg_smul, ← sq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [← sq] using avg_TT_sq hd hk'
  · intro j hj hjk
    rw [avg_smul, avg_TT_mul hd (by have := mem_range.1 hj; omega) hk' hjk, mul_zero]
  · intro h; exact absurd hk h

lemma PP_bounds {n d k i : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) (hi : i ≤ n) :
    0 ≤ PP n d k i ∧ PP n d k i ≤ 1 := by
  have h := three_le (n := n) hd
  refine ⟨by unfold PP; positivity, ?_⟩
  unfold PP
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h1 : i.descFactorial k ≤ n.descFactorial k := Nat.descFactorial_le _ hi
  have h2 : (n * d - n).descFactorial k ≤ (n * d - i).descFactorial k :=
    Nat.descFactorial_le _ (by omega)
  exact_mod_cast Nat.mul_le_mul h1 h2

/-- uniform bound of the second moment -/
theorem second_moment_bdd {d : ℕ} (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ n i : ℕ, i ≤ n →
    avg (n := n) (d := d) (fun π => W π i ^ 2) ≤ C := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hV⟩ := VV_decay hd
  have : 0 < 1 - ρ := by linarith
  refine ⟨C * (1 - ρ)⁻¹, by positivity, fun n i hi => (avg_W_sq hd hi).trans ?_⟩
  calc _ ≤ ∑ k ∈ range (n + 1), C * ρ ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk : k ≤ n := by have := mem_range.1 hk; omega
        obtain ⟨h0, h1⟩ := PP_bounds hd hk hi
        have hV0 : 0 ≤ VV n d k := by unfold VV; positivity
        calc _ ≤ 1 * VV n d k := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1) hV0
          _ ≤ _ := by rw [one_mul]; exact hV n k hk
    _ ≤ _ := by
        rw [← mul_sum, ← tsum_geometric_of_lt_one hρ0.le hρ1]
        exact mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun _ _ => by positivity) hC.le

/-- `u_p = p / (d - p)` -/
noncomputable def up (d : ℕ) (p : ℝ) : ℝ := p / (d - p)

lemma tendsto_PP {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Tendsto (fun n => PP n d k (pt p n)) atTop (𝓝 ((((d : ℝ) - 1) * up d p) ^ k)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hinf : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- each factor
  have hf : ∀ s : ℕ, Tendsto (fun n : ℕ => (((pt p n : ℝ) / n - s / n) * ((d - 1) - s / n)) /
      ((1 - s / n) * ((d - (pt p n : ℝ) / n) - s / n))) atTop
      (𝓝 (((d : ℝ) - 1) * up d p)) := by
    intro s
    have a : Tendsto (fun n : ℕ => (s : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have b := tendsto_pt hp0.le
    have h := ((b.sub a).mul ((tendsto_const_nhds (x := (d : ℝ) - 1)).sub a)).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub a).mul
        (((tendsto_const_nhds (x := (d : ℝ))).sub b).sub a))
      (by simp only [sub_zero, one_mul]; linarith)
    have e : (p - 0) * ((d : ℝ) - 1 - 0) / ((1 - 0) * ((d : ℝ) - p - 0)) = (d - 1) * up d p := by
      rw [up]; ring
    rw [e] at h; exact h
  have h := tendsto_finsetProd (range k) fun s _ => hf s
  rw [prod_const, card_range] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop k, (tendsto_pt hp0.le).eventually_const_lt
    (show p / 2 < p by linarith), hinf.eventually_gt_atTop (2 * k / p)] with n hn h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hik : k ≤ pt p n := by
    rw [lt_div_iff₀ hn0] at h1
    rw [div_lt_iff₀ hp0] at h2
    have : (k : ℝ) < pt p n := by linarith
    exact_mod_cast this.le
  have hin := pt_le hp1.le n
  have h3 := three_le (n := n) hd
  have e : ∀ m : ℕ, k ≤ m → (m.descFactorial k : ℝ) = ∏ s ∈ range k, ((m : ℝ) - s) := by
    intro m hm
    rw [Nat.descFactorial_eq_prod_range]; push_cast
    exact prod_congr rfl fun s hs => Nat.cast_sub (by have := mem_range.1 hs; omega)
  rw [PP, e _ hik, e _ hn.le, e _ (show k ≤ n * d - n by omega), e _ (show k ≤ n * d - pt p n by omega),
    ← prod_mul_distrib, ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun s hs => ?_
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have e1 : ((pt p n : ℝ) / n - s / n) * ((d - 1) - s / n) =
      (((pt p n : ℝ) - s) * (n * d - n - s)) / (n * n) := by field_simp
  have e2 : (1 - s / n) * ((d - (pt p n : ℝ) / n) - s / n) =
      (((n : ℝ) - s) * (n * d - pt p n - s)) / (n * n) := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ (by positivity)]

/-- the limit of the second moment -/
noncomputable def lim2 (d : ℕ) (p : ℝ) : ℝ := 1 / (1 - ((d : ℝ) - 1) ^ 2 * up d p ^ 4) ^ (1 / 2 : ℝ)

lemma up_bounds {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < up d p ∧ ((d : ℝ) - 1) * up d p < 1 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 < (d : ℝ) - p := by linarith
  refine ⟨by unfold up; positivity, ?_⟩
  rw [up, ← mul_div_assoc, div_lt_one this]; nlinarith

theorem second_moment_limit {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    avg (n := n) (d := d) (fun π => W π (pt p n) ^ 2) ≤ lim2 d p + ε := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, ρ, hC, hρ0, hρ1, hV⟩ := VV_decay hd
  set f : ℕ → ℕ → ℝ := fun n k => if k ≤ n then PP n d k (pt p n) ^ 2 * VV n d k else 0 with hf
  set g : ℕ → ℝ := fun k => ((((d : ℝ) - 1) * up d p) ^ k) ^ 2 * vlim d k with hg
  have hV0 : ∀ n k, 0 ≤ VV n d k := fun n k => by unfold VV; positivity
  have h1 : Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' k, g k)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * ρ ^ k)
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C) (fun k => ?_) ?_
    · refine (((tendsto_PP hd hp0 hp1 k).pow 2).mul (tendsto_VV hd k)).congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      simp only [hf]; rw [if_pos hn]
    · refine Eventually.of_forall fun n k => ?_
      simp only [hf]
      split_ifs with hk
      · obtain ⟨a, b⟩ := PP_bounds hd hk (pt_le hp1.le n)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hV0 _ _))]
        calc _ ≤ 1 * VV n d k := mul_le_mul_of_nonneg_right (pow_le_one₀ a b) (hV0 _ _)
          _ ≤ _ := by rw [one_mul]; exact hV n k hk
      · rw [norm_zero]; positivity
  obtain ⟨u0, u1⟩ := up_bounds hd hp0 hp1
  have hx : |((d : ℝ) - 1) ^ 2 * up d p ^ 4| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    have a1 : up d p < 1 := by nlinarith
    have : ((d : ℝ) - 1) ^ 2 * up d p ^ 4 = (((d : ℝ) - 1) * up d p) ^ 2 * up d p ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ ((d : ℝ) - 1) * up d p := mul_nonneg (by linarith) u0.le
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ h0 u1 (by norm_num))
      (pow_le_one₀ u0.le a1.le)
  have h2 : ∑' k, g k = lim2 d p := by
    have e : HasSum (fun a : ℕ => g (2 * a)) (lim2 d p) := by
      refine (hasSum_centralBinom hx).congr_fun fun a => ?_
      simp only [hg]
      rw [vlim_even hd]
      have : (d : ℝ) - 1 ≠ 0 := by linarith
      generalize (d : ℝ) - 1 = D at *
      field_simp
      ring
    have o : HasSum (fun a : ℕ => g (2 * a + 1)) 0 := by
      simp only [hg, vlim_odd, mul_zero]; exact hasSum_zero
    have := (e.even_add_odd o).tsum_eq
    rw [this, add_zero]
  rw [h2] at h1
  filter_upwards [h1.eventually_lt_const (show lim2 d p < lim2 d p + ε by linarith)] with n hn
  refine (avg_W_sq hd (pt_le hp1.le n)).trans (le_trans (le_of_eq ?_) hn.le)
  rw [tsum_eq_sum (s := range (n + 1))]
  · refine sum_congr rfl fun k hk => ?_
    simp only [hf]; rw [if_pos (by have := mem_range.1 hk; omega)]
  · intro k hk
    simp only [hf]; rw [if_neg (by simpa using hk)]

end MatchingPositivity
