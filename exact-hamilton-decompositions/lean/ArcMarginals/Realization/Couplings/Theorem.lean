module

public import ArcMarginals.Realization.Couplings.Mix
public import ArcMarginals.Realization.Couplings.Access
public import ArcMarginals.Realization.Couplings.Density
public import ArcMarginals.Realization.Landmarks.Statement

@[expose] public section

/-!
# Reversible circuits and the law of a matching for one sector
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 2000000

namespace Realization

open Finset Matrix Filter Topology Toolbox Toolbox.Circuits Realization.Couplings

theorem stepCouplings : StepCouplingsC 9 := by
  classical
  refine ⟨2, 1 / 4000, by norm_num, by norm_num, fun a B D ha _ hB hD => ?_⟩
  set p : ℝ := 3 * B + 3 * D + 20 with hp
  set J : ℕ := ⌈p / a⌉₊ + 2 with hJd
  refine ⟨B + D + 5 + 2 * J * (2 * D + 1), fun cd hcd nn e he => ?_⟩
  set p' : ℝ := e + B + D + 10 with hp'
  set J' : ℕ := ⌈p' / a⌉₊ + 2 with hJd'
  have hJa : ∀ q : ℝ, 0 ≤ q → a ≤ a * (⌈q / a⌉₊ + 2 : ℕ) - q := by
    intro q _
    have h1 := Nat.le_ceil (q / a)
    rw [div_le_iff₀ ha] at h1
    push_cast; nlinarith
  -- the scales
  set b : ℕ → ℝ := fun n => cd * (n : ℝ) ^ (-a) with hb
  set L : ℕ → ℕ := fun n => circL B D n with hL
  set z : ℕ → ℝ := fun n => 1 - 1 / (L n : ℝ) with hz
  set E : ℕ → ℝ := fun n => ((J : ℝ) + 1) ^ 2 * b n + 1 / (n : ℝ) with hE
  set τ : ℕ → ℝ := fun n => Real.sqrt (E n) with hτ
  set δ : ℕ → ℝ := fun n => 1 / (n : ℝ) with hδ
  have hna : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hb0 : Tendsto b atTop (𝓝 0) := by simpa [hb] using hna.const_mul cd
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simp only [hδ]; exact tendsto_one_div_atTop_nhds_zero_nat
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have := (hb0.const_mul (((J : ℝ) + 1) ^ 2)).add hδ0
    simpa [hE, hδ] using this
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hE0
    rwa [Real.sqrt_zero] at this
  have hEτ : Tendsto (fun n => E n / τ n) atTop (𝓝 0) :=
    hτ0.congr fun n => by simp only [hτ]; rw [Real.div_sqrt]
  have hLinf : Tendsto (fun n => (L n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ (B + D + 4) := by
      conv_lhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    exact h1.trans (Nat.le_ceil _)
  have hlim := tendsto_up_lo (L := L) (e := E) (δ := δ) (τ := τ) hLinf hE0 hδ0 hτ0
    (fun n => Real.sqrt_nonneg _) hEτ
  set ε0 : ℕ → ℝ := fun n => |massUp (L n) (z n) (E n) (δ n) (τ n) - theta| +
    |massLo (L n) (z n) (E n) (δ n) (τ n) - theta| with hε0
  have hε0t : Tendsto ε0 atTop (𝓝 0) := by
    have h1 := (hlim.1.sub_const theta).abs
    have h2 := (hlim.2.sub_const theta).abs
    rw [sub_self, abs_zero] at h1 h2
    simpa [hε0, hz] using h1.add h2
  set εx : ℕ → ℝ := fun n => 2 * (400 * (J' : ℝ)) ^ 2 * b n ^ 2 with hεx
  have hεxt : Tendsto εx atTop (𝓝 0) := by
    have := (hb0.pow 2).const_mul (2 * (400 * (J' : ℝ)) ^ 2)
    simpa [hεx] using this
  set ε : ℕ → ℝ := fun n => 20 * ε0 n + (J : ℝ) * b n + εx n with hε
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := ((hε0t.const_mul 20).add (hb0.const_mul (J : ℝ))).add hεxt
    simpa [hε] using this
  refine ⟨ε, hεt, fun c' M₂ => max c' 0 + max M₂ 0 + B + D + 10, fun _ _ => 0, ?_⟩
  -- the threshold
  have hpow : ∀ (k : ℕ) (q : ℝ), a ≤ a * k - q →
      ∀ᶠ n : ℕ in atTop, b n ^ k ≤ (n : ℝ) ^ (-q) := by
    intro k q hk
    have h1 : Tendsto (fun n : ℕ => cd ^ k * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
      simpa using hna.const_mul (cd ^ k)
    filter_upwards [h1.eventually_le_const one_pos, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h2 : b n ^ k = cd ^ k * (n : ℝ) ^ (-a * k) := by
      simp only [hb]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-a)), ← Real.rpow_mul hn0.le]
    have h3 : (n : ℝ) ^ (-a * k) ≤ (n : ℝ) ^ (-a) * (n : ℝ) ^ (-q) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hn
  have hlow : ∀ᶠ n : ℕ in atTop, 0 ≤ (1 - δ n - 3 * E n) *
      (z n ^ (L n + ⌈τ n * (L n : ℝ)⌉₊) - z n ^ (2 * L n)) - 3 * E n / τ n := by
    -- the bracket of `massLo` tends to `θ > 0`
    have h1 := hlim.2
    have h2 : (0 : ℝ) < theta := by linarith [theta_range.1]
    filter_upwards [h1.eventually_const_lt h2, hLinf.eventually_gt_atTop 1] with n hn hn1
    have h0 : (0 : ℝ) < L n := by linarith
    have hzn : 0 < z n := by
      simp only [hz]; rw [sub_pos, div_lt_one h0]; exact hn1
    unfold massLo at hn
    exact (pos_of_mul_pos_right hn (mul_nonneg (Real.exp_pos _).le hzn.le)).le
  have hev : ∀ᶠ n : ℕ in atTop, 100 ≤ n ∧ 4 * J ≤ n ∧ nn ⌈D * J⌉₊ ≤ n ∧ nn ⌈D * J'⌉₊ ≤ n ∧
      nn ⌈e + D + 1⌉₊ ≤ n ∧ b n ^ J ≤ (n : ℝ) ^ (-p) ∧ b n ^ J' ≤ (n : ℝ) ^ (-p') ∧
      ((J : ℝ) + 1) ^ 2 * b n ≤ 1 / 2000 ∧ τ n ≤ 1 / 2 ∧ ε0 n ≤ 1 / 20 ∧ ε n ≤ 1 ∧ εx n < 1 ∧
      0 ≤ (1 - δ n - 3 * E n) *
        (z n ^ (L n + ⌈τ n * (L n : ℝ)⌉₊) - z n ^ (2 * L n)) - 3 * E n / τ n := by
    have hs : Tendsto (fun n => ((J : ℝ) + 1) ^ 2 * b n) atTop (𝓝 0) := by
      simpa using hb0.const_mul (((J : ℝ) + 1) ^ 2)
    filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (4 * J),
      eventually_ge_atTop (nn ⌈D * J⌉₊), eventually_ge_atTop (nn ⌈D * J'⌉₊),
      eventually_ge_atTop (nn ⌈e + D + 1⌉₊), hpow J p (hJa p (by linarith)),
      hpow J' p' (hJa p' (by linarith)), hs.eventually_le_const (show (0 : ℝ) < 1 / 2000 by norm_num),
      hτ0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hε0t.eventually_le_const (show (0 : ℝ) < 1 / 20 by norm_num),
      hεt.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
      hεxt.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), hlow]
      with n a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn ρ χ _ _ _ _ W hW => ?_⟩
  obtain ⟨hn100, hJn, hnn1, hnn2, hnn3, hbJ, hbJ', hsm, hτh, hε0s, hε1, hεx1, hbr⟩ := hn₀ n hn
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hn1' : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hbn0 : 0 ≤ b n := by simp only [hb]; positivity
  -- the length
  have hLlo : (n : ℝ) ^ (B + D + 4) ≤ L n := Nat.le_ceil _
  have hnpow : (n : ℝ) ≤ (n : ℝ) ^ (B + D + 4) := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have hLn : n ≤ L n := by exact_mod_cast hnpow.trans hLlo
  have hLup : (L n : ℝ) ≤ 2 * (n : ℝ) ^ (B + D + 4) := by
    have h1 : (L n : ℝ) < (n : ℝ) ^ (B + D + 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hL100 : 100 ≤ L n := hn100.trans hLn
  have hL0 : (0 : ℝ) < L n := by exact_mod_cast (by omega : 0 < L n)
  have hz0 : 0 ≤ z n := by
    simp only [hz]; rw [sub_nonneg, div_le_one hL0]; exact_mod_cast (by omega : 1 ≤ L n)
  have hz1 : z n ≤ 1 := by
    simp only [hz]; exact sub_le_self _ (by positivity)
  have hEn0 : 0 < E n := by
    have : (0 : ℝ) < 1 / n := by positivity
    have h2 : 0 ≤ ((J : ℝ) + 1) ^ 2 * b n := mul_nonneg (sq_nonneg _) hbn0
    simp only [hE]; linarith
  have hτn : 0 < τ n := Real.sqrt_pos.2 hEn0
  have hδn0 : 0 ≤ δ n := by simp only [hδ]; positivity
  have hδn1 : δ n ≤ 1 / 2 := by
    simp only [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε0n : 0 ≤ ε0 n := by simp only [hε0]; positivity
  have hεx0 : 0 ≤ εx n := by simp only [hεx]; positivity
  have hJb : 0 ≤ (J : ℝ) * b n := mul_nonneg (Nat.cast_nonneg _) hbn0
  have hle1 : ε0 n ≤ ε n := by simp only [hε]; linarith
  have hle2 : 20 * ε0 n ≤ ε n := by simp only [hε]; linarith
  have hle3 : (J : ℝ) * b n ≤ ε n := by simp only [hε]; linarith
  have hle4 : εx n ≤ ε n := by simp only [hε]; linarith
  have hεn0 : 0 ≤ ε n := hε0n.trans hle1
  -- the graph of common columns
  set nbr : ρ → Finset ρ := fun u => univ.filter fun v => ∃ x, W u x ≠ 0 ∧ W v x ≠ 0 with hnbr
  have hnbrs : ∀ u v, v ∈ nbr u → u ∈ nbr v := by
    intro u v h
    obtain ⟨x, h1', h2'⟩ := (mem_filter.1 h).2
    exact mem_filter.2 ⟨mem_univ _, x, h2', h1'⟩
  have hnD : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow hn1' hD0
  have hdeg : ∀ u, (nbr u).card ≤ ⌊((n : ℝ) ^ D) ^ 2⌋₊ := by
    intro u
    refine Nat.le_floor ?_
    have hsub : nbr u ⊆ (univ.filter fun x => W u x ≠ 0).biUnion
        fun x => univ.filter fun v => W v x ≠ 0 := by
      intro v hv
      obtain ⟨x, h1', h2'⟩ := (mem_filter.1 hv).2
      exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, h1'⟩, mem_filter.2 ⟨mem_univ _, h2'⟩⟩
    have h3 := (card_le_card hsub).trans card_biUnion_le
    calc ((nbr u).card : ℝ) ≤ ∑ x ∈ univ.filter (fun x => W u x ≠ 0),
          ((univ.filter fun v => W v x ≠ 0).card : ℝ) := by exact_mod_cast h3
      _ ≤ ∑ _x ∈ univ.filter (fun x => W u x ≠ 0), (n : ℝ) ^ D :=
          sum_le_sum fun x _ => hW.dispersed.col_deg x
      _ ≤ (n : ℝ) ^ D * (n : ℝ) ^ D := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hW.dispersed.row_deg u) (by positivity)
      _ = ((n : ℝ) ^ D) ^ 2 := by ring
  -- size of the balls
  have hball : ∀ X : Finset ρ, X.card ≤ 2 * L n →
      ((ball nbr (2 * J) X).card : ℝ) ≤ (n : ℝ) ^ (B + D + 5 + 2 * J * (2 * D + 1)) := by
    intro X hX
    set Δ := ⌊((n : ℝ) ^ D) ^ 2⌋₊ with hΔ
    have h1' : ((ball nbr (2 * J) X).card : ℝ) ≤ (X.card : ℝ) * (1 + (Δ : ℝ)) ^ (2 * J) := by
      exact_mod_cast card_ball nbr X hdeg (2 * J)
    have h2' : (1 + (Δ : ℝ)) ≤ (n : ℝ) ^ (2 * D + 1) := by
      have h3 : (Δ : ℝ) ≤ ((n : ℝ) ^ D) ^ 2 := Nat.floor_le (by positivity)
      have h4 : (n : ℝ) ^ (2 * D + 1) = ((n : ℝ) ^ D) ^ 2 * n := by
        rw [Real.rpow_add hn0, Real.rpow_one, mul_comm 2 D, Real.rpow_mul hn0.le, Real.rpow_two]
      have h5 : (1 : ℝ) ≤ ((n : ℝ) ^ D) ^ 2 := one_le_pow₀ hnD
      have h6 : ((n : ℝ) ^ D) ^ 2 * 2 ≤ ((n : ℝ) ^ D) ^ 2 * n :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [h4]; linarith
    have h7 : (X.card : ℝ) ≤ (n : ℝ) ^ (B + D + 5) := by
      have h8 : (X.card : ℝ) ≤ 2 * L n := by exact_mod_cast hX
      have h9 : (n : ℝ) ^ (B + D + 5) = (n : ℝ) ^ (B + D + 4) * n := by
        rw [show B + D + 5 = (B + D + 4) + 1 by ring, Real.rpow_add hn0, Real.rpow_one]
      have h10 : (n : ℝ) ^ (B + D + 4) * 4 ≤ (n : ℝ) ^ (B + D + 4) * n :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    refine h1'.trans ?_
    have e : (n : ℝ) ^ (B + D + 5 + 2 * J * (2 * D + 1)) =
        (n : ℝ) ^ (B + D + 5) * ((n : ℝ) ^ (2 * D + 1)) ^ (2 * J) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (2 * D + 1)), ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 1; push_cast; ring
    rw [e]
    exact mul_le_mul h7 (pow_le_pow_left₀ (by positivity) h2' _) (by positivity) (by positivity)
  set adm : Circuit ρ → Prop := fun c => AdmLength c (L n) with hadm
  have hadm2 : ∀ c, adm c → c.rows.card ≤ 2 * L n := by
    intro c h
    rcases h with h | h
    · omega
    · exact h.2
  set Us : Circuit ρ → Finset ρ := fun c => if adm c then ball nbr (2 * J) c.rows else ∅ with hUs
  set K : (ρ ≃ χ) → Circuit ρ → ℝ := fun h c =>
    if c.rows.card = 1 then theta * Kw W J (L n) (z n) h c else Kw W J (L n) (z n) h c with hK
  set μ : (ρ ≃ χ) → ℝ := muw W J (z n) with hμ
  have hθ := theta_range
  have hθ0 : 0 ≤ theta := by linarith [hθ.1]
  have hW0 := hW.bisto.nonneg
  have hμpos : ∀ h, 0 < μ h := by
    intro h
    simp only [hμ]; unfold muw
    split_ifs with hs
    · exact mul_pos (prod_pos fun u _ => lt_of_le_of_ne (hW0 u (h u)) (Ne.symm (hs u)))
        (Real.exp_pos _)
    · exact one_pos
  have hKwne : ∀ h c, K h c ≠ 0 → Kw W J (L n) (z n) h c ≠ 0 := by
    intro h c hk h0
    apply hk
    simp only [hK, h0, mul_zero, ite_self]
  have hDm0 : ∀ h : ρ ≃ χ, ∀ u v, 0 ≤ Dm W h u v := fun h u v => hW0 u (h v)
  have hK0 : ∀ h c, 0 ≤ K h c := by
    intro h c
    have : 0 ≤ Kw W J (L n) (z n) h c := by
      unfold Kw
      split_ifs
      · exact prod_nonneg fun u _ => hDm0 h _ _
      · exact mul_nonneg (mul_nonneg (by positivity)
          (prod_nonneg fun u _ => mul_nonneg hz0 (hDm0 h _ _))) (Real.exp_pos _).le
      · exact le_rfl
      · exact le_rfl
    simp only [hK]
    split_ifs
    · exact mul_nonneg hθ0 this
    · exact this
  have hrev : ∀ h : ρ ≃ χ, Supp W h → ∀ c, μ h * K h c = μ (c.act h) * K (c.act h) c.rev := by
    intro h hs c
    have h1 := reversible (J := J) (L := L n) (z := z n) hs c
    have hr : c.rev.rows = c.rows := rfl
    simp only [hK, hμ, hr]
    split_ifs
    · linear_combination theta * h1
    · exact h1
  -- the matrix of a matching
  have hdbl : ∀ h : ρ ≃ χ, Dbl (Dm W h) := fun h => ⟨hDm0 h,
    fun u => by
      show ∑ v, W u (h v) = 1
      rw [Equiv.sum_comp h (fun x => W u x), hW.bisto.row],
    fun v => hW.bisto.col (h v)⟩
  have hfirst : ∀ h : ρ ≃ χ, ∀ d, 1 ≤ d → ∀ x y, (Dm W h ^ d) x y ≤ b n := by
    intro h d hd x y
    refine entry_later (hdbl h).nonneg (hdbl h).row hd (fun u v => ?_) x y
    have h1 := entry_pow hW.dispersed h hnn1 hn1' hD0 hcd.le (Dm W h) (fun _ _ => rfl) 1 ?_ u v
    · simpa [hb] using h1
    · rw [← Real.rpow_natCast (n : ℝ) ⌈D * J⌉₊]
      refine Real.rpow_le_rpow_of_exponent_le hn1' (le_trans ?_ (Nat.le_ceil _))
      refine mul_le_mul_of_nonneg_left ?_ hD0
      exact_mod_cast (by omega : 1 ≤ J)
  have hlate : ∀ (k : ℕ) (q : ℝ), nn ⌈D * k⌉₊ ≤ n → b n ^ k ≤ (n : ℝ) ^ (-q) →
      ∀ h : ρ ≃ χ, ∀ d, k ≤ d → ∀ x y, (Dm W h ^ d) x y ≤ (n : ℝ) ^ (-q) := by
    intro k q hk hbk h d hd x y
    refine entry_later (hdbl h).nonneg (hdbl h).row hd (fun u v => ?_) x y
    refine (entry_pow hW.dispersed h hk hn1' hD0 hcd.le (Dm W h) (fun _ _ => rfl) k ?_ u v).trans hbk
    rw [← Real.rpow_natCast (n : ℝ) ⌈D * k⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (Nat.le_ceil _)
  set η₂ : ℝ := (n : ℝ) ^ (-p) with hη₂
  have hη₂0 : 0 ≤ η₂ := by positivity
  have hmη : ρ → (1 : ℝ) ≤ Fintype.card ρ * η₂ := by
    intro u
    obtain ⟨h, -⟩ := Toolbox.Landmarks.exists_matching W hW0 hW.bisto.row hW.bisto.col
    rw [← ((hdbl h).pow J).row u]
    refine (sum_le_sum fun v _ => hlate J p hnn1 hbJ h J le_rfl u v).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  -- mixing
  have hsmix : ∀ h : ρ ≃ χ, ∀ t, L n ≤ 4 * t → ∀ x y, (1 - δ n) / (Fintype.card ρ : ℝ) ≤ (Dm W h ^ t) x y ∧
      (Dm W h ^ t) x y ≤ (1 + δ n) / (Fintype.card ρ : ℝ) := fun h t ht x y =>
    mixing_sharp hW hB hD hn100 h (hdbl h) t ht x y
  have hsmall2 : (2 * (L n : ℝ) + 1) * (2 * L n + 2) * η₂ ≤ 1 / 2000 ∧
      ∀ m : ℝ, 0 ≤ m → (ρ → 1 ≤ m * η₂) → (Fintype.card ρ : ℝ) = m →
        (2 * (L n : ℝ) + 1) ^ 2 * η₂ + 9 * (L n : ℝ) ^ 2 / m ≤ 1 / n := by
    set P : ℝ := (n : ℝ) ^ (B + D + 4) with hP
    have hP1 : (1 : ℝ) ≤ P := Real.one_le_rpow hn1' (by linarith)
    have hPη : P ^ 2 * η₂ ≤ 1 / (n : ℝ) ^ 12 := by
      rw [hP, hη₂, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0, one_div,
        ← Real.rpow_natCast (n : ℝ) 12, ← Real.rpow_neg hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1' (by push_cast; linarith)
    have h12 : (200000 : ℝ) / (n : ℝ) ^ 12 ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hn0, one_mul]
      have h1 : (200000 : ℝ) ≤ (n : ℝ) ^ 11 := by
        refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hnR 11)
        norm_num
      calc (200000 : ℝ) * n ≤ (n : ℝ) ^ 11 * n := mul_le_mul_of_nonneg_right h1 hn0.le
        _ = (n : ℝ) ^ 12 := by ring
    have h1n : (1 : ℝ) / n ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hnR
    have hsq : (2 * (L n : ℝ) + 1) ^ 2 * η₂ ≤ 25 * (P ^ 2 * η₂) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hη₂0
      have : 2 * (L n : ℝ) + 1 ≤ 5 * P := by linarith
      exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
    have h200 : (200000 : ℝ) / (n : ℝ) ^ 12 = 200000 * (1 / (n : ℝ) ^ 12) := by ring
    have hu : 0 ≤ 1 / (n : ℝ) ^ 12 := by positivity
    refine ⟨?_, fun m hm0 hm1 hcard => ?_⟩
    · have h3 : (2 * (L n : ℝ) + 1) * (2 * L n + 2) * η₂ ≤ 30 * (P ^ 2 * η₂) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hη₂0
        have h5 : 2 * (L n : ℝ) + 1 ≤ 5 * P := by linarith
        have h6 : 2 * (L n : ℝ) + 2 ≤ 6 * P := by linarith
        exact (mul_le_mul h5 h6 (by positivity) (by positivity)).trans_eq (by ring)
      linarith
    · have h9 : 9 * (L n : ℝ) ^ 2 / m ≤ 36 * (P ^ 2 * η₂) := by
        rcases isEmpty_or_nonempty ρ with hρ | ⟨⟨u⟩⟩
        · have : m = 0 := by rw [← hcard, Fintype.card_eq_zero, Nat.cast_zero]
          rw [this, div_zero]; positivity
        have h2 := hm1 u
        have hmpos : 0 < m := by
          rcases hm0.eq_or_lt with h | h
          · rw [← h, zero_mul] at h2; linarith
          · exact h
        rw [div_le_iff₀ hmpos]
        have h3 : (L n : ℝ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hL0.le hLup 2
        have h4 : 36 * P ^ 2 * 1 ≤ 36 * P ^ 2 * (m * η₂) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        nlinarith
      linarith
  have hsmall1 : ((J : ℝ) + 1) ^ 2 * b n ≤ 1 / 2000 := hsm
  have hS : ∀ h : ρ ≃ χ, Sharp (Dm W h) (L n) (z n) J (b n) η₂ (δ n) := by
    intro h
    refine
      { dbl := hdbl h
        L100 := hL100
        z_eq := rfl
        JL := hJn.trans hLn
        eta1 := hbn0
        eta2 := hη₂0
        first := hfirst h
        late := hlate J p hnn1 hbJ h
        mix := fun t ht x y => ?_
        small1 := hsmall1
        small2 := hsmall2.1
        smix := hsmix h }
    have h1 := hsmix h t ht x y
    exact ⟨(div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans h1.1,
      h1.2.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
  have herr : errE J (L n) (b n) η₂ (Fintype.card ρ) ≤ E n := by
    have h1 := hsmall2.2 (Fintype.card ρ : ℝ) (Nat.cast_nonneg _) hmη rfl
    unfold errE
    simp only [hE]
    linarith
  -- the weights of a matching of the support
  have hweights : ∀ h : ρ ≃ χ, Supp W h → Weights (Dm W h) (L n) (z n) J (K h) := by
    intro h hs
    refine ⟨hK0 h, fun c h1 h2 => ((Kw_ne (hKwne h c h2)).2.1).resolve_left h1, fun c h1 h2 h3 => ?_⟩
    simp only [hK, if_neg h3]
    unfold Kw
    rw [if_pos hs, if_neg h3, if_pos ⟨h1, h2⟩]
  -- the masses through one step
  have hstepm : ∀ h : ρ ≃ χ, Supp W h → ∀ u r,
      |∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = r), K h c - theta * Dm W h u r| ≤
        ε0 n * Dm W h u r := by
    intro h hs u r
    have hA0 := hDm0 h u r
    by_cases hur : r = u
    · subst hur
      have hfil : univ.filter (fun c : Circuit ρ => r ∈ c.rows ∧ c.σ r = r) = {loopC r} := by
        ext c
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact eq_loop h1 h2
        · rintro rfl
          exact ⟨mem_univ _, mem_singleton_self r, rfl⟩
      have hloop : K h (loopC r) = theta * Dm W h r r := by
        have h1 : (loopC r).rows.card = 1 := card_singleton r
        simp only [hK, if_pos h1]
        unfold Kw
        rw [if_pos hs, if_pos h1]
        exact congrArg _ (prod_singleton _ _)
      rw [hfil, sum_singleton, hloop, sub_self, abs_zero]
      exact mul_nonneg hε0n hA0
    have hup := mass_upper (K h) (hS h) (hweights h hs) hδn0 hδn1 hur hτn
    have hlo := mass_lower (K h) (hS h) (hweights h hs) hδn1 hur hτn hτh
    have e0 := errE_nonneg (hS h)
    have hup' := massUp_mono (z := z n) (δ := δ n) hz0 hz1 (by omega : 1 ≤ L n) e0 herr hδn0 hτn
    have hlo' := massLo_anti (z := z n) (δ := δ n) hz0 hz1 herr hτn
      (mul_le_of_le_one_left hL0.le (hτh.trans (by norm_num))) hbr
    have h1 := hup.trans (mul_le_mul_of_nonneg_right hup' hA0)
    have h2 := (mul_le_mul_of_nonneg_right hlo' hA0).trans hlo
    have h3 : massUp (L n) (z n) (E n) (δ n) (τ n) ≤ theta + ε0 n := by
      have := le_abs_self (massUp (L n) (z n) (E n) (δ n) (τ n) - theta)
      have h0 := abs_nonneg (massLo (L n) (z n) (E n) (δ n) (τ n) - theta)
      simp only [hε0]; linarith
    have h4 : theta - ε0 n ≤ massLo (L n) (z n) (E n) (δ n) (τ n) := by
      have := neg_abs_le (massLo (L n) (z n) (E n) (δ n) (τ n) - theta)
      have h0 := abs_nonneg (massUp (L n) (z n) (E n) (δ n) (τ n) - theta)
      simp only [hε0]; linarith
    have h5 := h1.trans (mul_le_mul_of_nonneg_right h3 hA0)
    have h6 := (mul_le_mul_of_nonneg_right h4 hA0).trans h2
    rw [abs_le]
    constructor
    · rw [sub_mul] at h6; linarith
    · rw [add_mul] at h5; linarith
  have hrowm : ∀ h : ρ ≃ χ, Supp W h → ∀ u,
      |∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c - theta| ≤ ε0 n := by
    intro h hs u
    have h3 := sum_fiberwise (univ.filter fun c : Circuit ρ => u ∈ c.rows) (fun c => c.σ u)
      (fun c => K h c)
    simp only [filter_filter] at h3
    have e1 : theta = ∑ r, theta * Dm W h u r := by
      rw [← mul_sum, (hdbl h).row, mul_one]
    have e2 : ε0 n = ∑ r, ε0 n * Dm W h u r := by
      rw [← mul_sum, (hdbl h).row, mul_one]
    rw [← h3]
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => hstepm h hs u r)
  -- the normalized law
  have hbisto := hW.bisto
  set Z := ∑ h' ∈ univ.filter (fun h' : ρ ≃ χ => ∀ u, W u (h' u) ≠ 0), μ h' with hZ
  have Zpos : 0 < Z := by
    obtain ⟨h, hh⟩ := Toolbox.Landmarks.exists_matching W hW0 hbisto.row hbisto.col
    exact lt_of_lt_of_le (hμpos h)
      (single_le_sum (f := μ) (fun x _ => (hμpos x).le) (mem_filter.2 ⟨mem_univ _, hh⟩))
  set ν : (ρ ≃ χ) → ℝ := muHat W μ with hν
  have νsup : ∀ h : ρ ≃ χ, Supp W h → ν h = μ h / Z := fun h hh => by
    have hh' : ∀ u, W u (h u) ≠ 0 := hh
    simp only [hν, muHat, if_pos hh', ← hZ]
  have νns : ∀ h : ρ ≃ χ, ¬ Supp W h → ν h = 0 := fun h hh => by
    have hh' : ¬ ∀ u, W u (h u) ≠ 0 := hh
    simp only [hν, muHat, if_neg hh', zero_div]
  have ν0 : ∀ h, 0 ≤ ν h := fun h => by
    by_cases hs : Supp W h
    · rw [νsup h hs]; exact div_nonneg (hμpos h).le Zpos.le
    · rw [νns h hs]
  have ν1 : ∑ h, ν h = 1 := by
    have e : ∀ h, ν h = (if ∀ u, W u (h u) ≠ 0 then μ h else 0) / Z := fun h => by
      simp only [hν, muHat, ← hZ]
    simp only [e]
    rw [← sum_div, ← sum_filter, ← hZ, div_self Zpos.ne']
  have νsupp : ∀ h, ν h ≠ 0 → Supp W h := fun h hh => by
    by_contra hs; exact hh (νns h hs)
  have hε0s' : ε0 n ≤ 1 / 20 := hε0s
  have M : Moves W (L n) (ε0 n) ν K := by
    refine
      { W0 := hW0, nu0 := ν0, nu1 := ν1, K0 := hK0, eps0 := hε0n, eps1 := hε0s'
        Ksupp := fun h c hk => ?_
        len := fun h c hk => hadm2 c (Kw_ne (hKwne h c hk)).2.1
        bal := fun h c => ?_
        row := fun h hh u => hrowm h (νsupp h hh) u
        step := fun h hh u v => ?_ }
    · have hs := (Kw_ne (hKwne h c hk)).1
      rw [νsup h hs]
      exact div_ne_zero (hμpos h).ne' Zpos.ne'
    · by_cases hs : Supp W h
      · rcases eq_or_ne (K h c) 0 with h0 | h0
        · have h1 := hrev h hs c
          rw [h0, mul_zero] at h1
          have h2 : K (c.act h) c.rev = 0 := (mul_eq_zero.1 h1.symm).resolve_left (hμpos _).ne'
          rw [h0, h2, mul_zero, mul_zero]
        have hs' : Supp W (c.act h) := supp_act (hKwne h c h0)
        rw [νsup h hs, νsup _ hs', div_mul_eq_mul_div, div_mul_eq_mul_div, hrev h hs c]
      · rw [νns h hs, zero_mul]
        rcases eq_or_ne (K (c.act h) c.rev) 0 with h0 | h0
        · rw [h0, mul_zero]
        have h1 := supp_act (hKwne _ _ h0)
        rw [Circuit.act_rev] at h1
        exact absurd h1 hs
    · exact hstepm h (νsupp h hh) u v
  -- assembly
  refine ⟨μ, K, Us, fun x => ball nbr (2 * J) {x}, fun h => (hμpos h).le, fun h _ => hμpos h, hK0,
    ?_, fun h c hs => hrev h hs c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h c hk
    exact (Kw_ne (hKwne h c hk)).2
  · intro c
    refine ⟨rfl, ?_⟩
    simp only [hUs]
    split_ifs with h
    · exact hball _ (hadm2 c h)
    · rw [card_empty, Nat.cast_zero]; positivity
  · intro c h
    simp only [hUs, if_pos (show adm c from h)]
    exact ball_mono_k nbr c.rows (Nat.zero_le _)
  · -- locality
    intro h h' c hs hs' hag
    have e : Kw W J (L n) (z n) h c = Kw W J (L n) (z n) h' c := by
      by_cases hc' : adm c
      swap
      · have h1' : c.rows.card ≠ 1 := fun e => hc' (Or.inl e)
        have h2' : ¬ (L n ≤ c.rows.card ∧ c.rows.card ≤ 2 * L n) := fun e => hc' (Or.inr e)
        unfold Kw
        simp only [if_neg h1', if_neg h2', ite_self]
      simp only [hUs, if_pos hc'] at hag
      have hrows : c.rows ⊆ ball nbr (2 * J) c.rows := ball_mono_k nbr c.rows (Nat.zero_le _)
      have hXY : ∀ u v, v ∈ ball nbr (2 * J) c.rows → Dm W h u v = Dm W h' u v := fun u v hv => by
        show W u (h v) = W u (h' v)
        rw [hag v hv]
      have hsup : ∀ (g : ρ ≃ χ), Supp W g → ∀ u v, Dm W g u v ≠ 0 → v ∈ nbr u := fun g hg u v huv =>
        mem_filter.2 ⟨mem_univ _, g v, huv, hg v⟩
      have hT : Tr J (z n) (Dm W h) - Tr J (z n) (res (Dm W h) c.rowsᶜ) =
          Tr J (z n) (Dm W h') - Tr J (z n) (res (Dm W h') c.rowsᶜ) := by
        unfold Tr
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        have := trace_local nbr (hsup h hs) (hsup h' hs') hnbrs c.rows J hXY i (mem_Icc.1 hi).2
        rw [← sub_div, ← sub_div, ← mul_sub, ← mul_sub, this]
      have hmove : ∀ u ∈ c.rows, c.σ u ∈ c.rows := by
        intro u hu
        rcases c.valid with ⟨_, hr⟩ | ⟨h1', _⟩
        · rw [hr] at hu ⊢; exact Equiv.Perm.apply_mem_support.2 hu
        · rw [h1']; exact hu
      have hP : ∀ u ∈ c.rows, Dm W h u (c.σ u) = Dm W h' u (c.σ u) := fun u hu =>
        hXY u _ (hrows (hmove u hu))
      unfold Kw
      rw [if_pos (show Supp W h from hs), if_pos (show Supp W h' from hs'), hT,
        prod_congr rfl hP, prod_congr rfl (fun u hu => show z n * Dm W h u (c.σ u) =
          z n * Dm W h' u (c.σ u) by rw [hP u hu])]
    simp only [hK, e]
  · -- the fixed lists of rows
    intro x
    refine ⟨hball _ (by rw [card_singleton]; omega), fun c hx => ?_⟩
    simp only [hUs] at hx
    split_ifs at hx with h
    · obtain ⟨u, hu, h'⟩ := exists_ball nbr hx
      exact ⟨u, ball_symm nbr hnbrs h', hu⟩
    · simp at hx
  · -- masses and access
    intro h hs'
    have hs : Supp W h := hs'
    set A := Dm W h with hAd
    have hA : Dbl A := hdbl h
    have D' := (hS h).toData
    obtain ⟨-, hz1', -⟩ := D'.zbounds
    refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
    · intro u
      refine le_of_eq_of_le ?_ ((hrowm h hs u).trans hle1)
      congr
    · intro u v
      refine le_of_eq_of_le ?_ ((hstepm h hs u v).trans (mul_le_mul_of_nonneg_right hle1 (hA.nonneg u v)))
      congr
    · intro u
      have h1 := (abs_le.1 (hrowm h hs u)).2
      have h2 : ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ≤ 2 := by
        linarith [hθ.2]
      refine le_of_eq_of_le ?_ h2
      congr
    · intro S hSc
      refine access (A := A) (εx := εx n) (ε := ε n) (b := b n) (e := e) (p' := p') (J' := J') hW.dispersed h rfl hA D' (hK0 h)
        (hweights h hs).long (fun r => ?_) hθ.1 hB hD0 he hn100 hnn3 rfl hL100 hLup rfl
        (hlate J' p' hnn2 hbJ' h) rfl hεx1 hle4 S hSc
      have h1 : (loopC r).rows.card = 1 := card_singleton r
      simp only [hK, if_pos h1]
      unfold Kw
      rw [if_pos hs, if_pos h1]
      exact congrArg _ (prod_singleton _ _)
  · -- marginals
    intro u v
    exact (M.marginal u v).trans (mul_le_mul_of_nonneg_right hle2 (hW0 u v))
  · intro h
    exact density_le hbisto hdbl hz0 hz1 hfirst hle3 Z rfl Zpos νsup νns h
  · intro c' M₂ _ d hd A hA hsum
    exact concentration_at M hn100 hLup hB hD c' M₂ d hd A hA hsum
/-- The statement with the constant `10` follows. -/
theorem stepCouplings_ten : StepCouplings := stepCouplings_of_C (by norm_num) stepCouplings

end Realization
