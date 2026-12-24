module

public import GrayFine.Cycles.Weights

/-!
# Section 8.3: the number of short and intermediate cycles

First moments, for collections of `t` cycles. The margin (8.6) is used in `few_short`.
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

variable {d : ℕ}

lemma T_large : ∀ᶠ d : ℕ in atTop, (d : ℝ) ≤ T d := by
  filter_upwards [eventually_ge_atTop 1, ev_exp (a := 1) (c := Real.log 2) (-3) (by norm_num) (Real.log_pos (by norm_num))]
    with d hd e1
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) ^ (3 : ℝ) ≤ 2 ^ d := by
    rw [Real.rpow_one, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.rpow_neg hdr.le] at e1
    exact (inv_le_inv₀ (by positivity) (by positivity)).mp e1
  calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (d : ℝ) ^ (3 + -(28 / 25) : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    _ = (d : ℝ) ^ (3 : ℝ) * (d : ℝ) ^ (-(28 / 25) : ℝ) := Real.rpow_add hdr _ _
    _ ≤ T d := by unfold T; gcongr

/-- The elements of `𝒳` with a collection of `t` cycles in a class, with a given property. -/
def many (P : SimpleGraph (V d)) (𝒳 𝒦 : Finset (SimpleGraph (V d))) (t : ℕ) (p : Finset (SimpleGraph (V d)) → Prop) :
    Finset (SimpleGraph (V d)) :=
  𝒳.filter fun X => ∃ D ⊆ 𝒦, D.card = t ∧ p D ∧ D ⊆ cyc P X

/-- The union bound over collections of `t` cycles. -/
theorem union_bound {P : SimpleGraph (V d)} {𝒳 𝒦 : Finset (SimpleGraph (V d))} {w : SimpleGraph (V d) → ℝ}
    (hw : ∀ κ, 0 ≤ w κ) {M : ℝ} (hM : 0 ≤ M) (t : ℕ) (p : Finset (SimpleGraph (V d)) → Prop)
    (h : ∀ D ⊆ 𝒦, D.card = t → p D → ((hits P 𝒳 D).card : ℝ) ≤ M * ∏ κ ∈ D, w κ) :
    ((many P 𝒳 𝒦 t p).card : ℝ) ≤ M * ((∑ κ ∈ 𝒦, w κ) ^ t / t.factorial) := by
  have h1 : many P 𝒳 𝒦 t p ⊆ ((𝒦.powersetCard t).filter p).biUnion fun D => hits P 𝒳 D := by
    intro X hX
    obtain ⟨hX, D, hD, hc, hp, hcyc⟩ := mem_filter.mp hX
    exact mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hD, hc⟩, hp⟩, mem_filter.mpr ⟨hX, hcyc⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card h1).trans card_biUnion_le)).trans ?_
  push_cast
  calc _ ≤ ∑ D ∈ (𝒦.powersetCard t).filter p, M * ∏ κ ∈ D, w κ := by
        refine sum_le_sum fun D hD => ?_
        obtain ⟨hD, hp⟩ := mem_filter.mp hD
        obtain ⟨hD, hc⟩ := mem_powersetCard.mp hD
        exact h D hD hc hp
    _ ≤ ∑ D ∈ 𝒦.powersetCard t, M * ∏ κ ∈ D, w κ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ => mul_nonneg hM (prod_nonneg fun κ _ => hw κ)
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_powersetCard 𝒦 w (fun κ _ => hw κ) t) hM

/-- The bound for a collection, when `e(U)` is estimated trivially. -/
theorem hits_short (hU : HoledUpper) (C : ℝ) : ∃ C₁ K : ℝ, 0 ≤ C₁ ∧ 1 ≤ K ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ∀ D : Finset (SimpleGraph (V d)), ((hits (R ⊔ π) 𝒳 D).card : ℝ) ≤
      𝒳.card * Real.exp (T d * Real.log d + C₁ * T d) * ∏ κ ∈ D, (K / d) ^ len κ := by
  obtain ⟨C₁, hC₁, h⟩ := hits_bound hU C
  refine ⟨C₁, Real.exp (3 * C₁), hC₁, Real.one_le_exp (by positivity), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with d h hd
  intro B H R π 𝒳 hF D
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases (hits (R ⊔ π) 𝒳 D).eq_empty_or_nonempty with he | ⟨X, hX⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hX𝒳, hD⟩ := mem_filter.mp hX
  obtain ⟨s1, s2, s3⟩ := tot_shake (hF.legal X hX𝒳) hD
  refine (h B H R π 𝒳 hF D).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hprod : ∏ κ ∈ D, (Real.exp (3 * C₁) / (d : ℝ)) ^ len κ = Real.exp (tot D * (3 * C₁ - Real.log d)) := by
    rw [prod_pow_eq_pow_sum, Real.exp_nat_mul, Real.exp_sub, Real.exp_log hdr]
    rfl
  rw [hprod, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (inner (verts D) : ℝ) / d ≤ tot D := by
    rw [div_le_iff₀ hdr]
    have h2 := inner_le (verts D)
    have h3 : 2 * inner (verts D) ≤ d * (2 * tot D) := h2.trans (Nat.mul_le_mul_left _ s2)
    have h4 : (2 : ℝ) * inner (verts D) ≤ d * (2 * tot D) := by exact_mod_cast h3
    linarith
  have h2 : ((verts D).card : ℝ) * (d : ℝ) ^ (-(898 / 1000) : ℝ) ≤ 2 * tot D := by
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num))).trans ?_
    exact_mod_cast s2
  have h3 : C₁ * (T d + (verts D).card * (d : ℝ) ^ (-(898 / 1000) : ℝ) + inner (verts D) / d) ≤
      C₁ * (T d + 2 * tot D + tot D) := mul_le_mul_of_nonneg_left (by linarith) hC₁
  linarith

/-- The size of the sum over the collections of `t` cycles. -/
lemma term_bound {τ ρ σ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (h : ρ < σ - 28 / 25) : ∀ᶠ d : ℕ in atTop, ∀ (x : ℝ) (t : ℕ),
    0 ≤ x → x ≤ 2 ^ d * (d : ℝ) ^ (-σ) → τ * T d ≤ t →
    x ^ t / t.factorial ≤ Real.exp (-(ρ * τ * (T d * Real.log d))) := by
  filter_upwards [eventually_ge_atTop 1, ev_const (a := 28 / 25 - σ) (b := -ρ) (Real.exp 1 / τ) (by linarith)] with d hd e1
  intro x t hx hx' ht
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT := T_pos (d := d) hd
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have hL : 0 ≤ Real.log d := Real.log_nonneg hd1
  refine (pow_div_factorial hx (by exact_mod_cast ht0)).trans ?_
  have h1 : Real.exp 1 * x / t ≤ (d : ℝ) ^ (-ρ) := by
    refine le_trans ?_ e1
    calc Real.exp 1 * x / t ≤ Real.exp 1 * (2 ^ d * (d : ℝ) ^ (-σ)) / (τ * T d) := by gcongr
      _ = Real.exp 1 / τ * (d : ℝ) ^ (28 / 25 - σ) := by
        have h2 : (d : ℝ) ^ (28 / 25 - σ) = (d : ℝ) ^ (-σ) / (d : ℝ) ^ (-(28 / 25) : ℝ) := by
          rw [← Real.rpow_sub hdr]; congr 1; ring
        rw [h2, T]
        field_simp
  refine (pow_le_pow_left₀ (by positivity) h1 t).trans ?_
  rw [Real.rpow_def_of_pos hdr, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_right ht (mul_nonneg hρ.le hL)
  linarith

/-- The first exponential is beaten if the exponent is larger than one. -/
lemma exp_small {ρ C₁ : ℝ} (hρ : 1 < ρ) : ∀ᶠ d : ℕ in atTop,
    Real.exp (T d * Real.log d + C₁ * T d) * Real.exp (-(ρ * (T d * Real.log d))) ≤ 1 / 8 := by
  filter_upwards [ev_log_large ((C₁ + 1) / (ρ - 1)), T_large, eventually_ge_atTop 8] with d e1 e2 hd
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hT : 8 ≤ T d := hd8.trans e2
  rw [div_le_iff₀ (by linarith)] at e1
  rw [← Real.exp_add]
  have h1 : T d * Real.log d + C₁ * T d + -(ρ * (T d * Real.log d)) ≤ -8 := by
    have := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ T d)
    nlinarith
  refine (Real.exp_le_exp.mpr h1).trans ?_
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) ?_
  linarith [Real.add_one_le_exp (8 : ℝ)]

/-- The size of `J`. -/
lemma J_card (C : ℝ) : ∀ᶠ d : ℕ in atTop, ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d))
    (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ((JJ H R).card : ℝ) ≤ 2 * 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) := by
  filter_upwards [ev_const (a := -(28 / 25)) (b := -(999 / 1000)) (5 / 2) (by norm_num)] with d e1
  intro B H R π 𝒳 h
  have hJ : ((JJ H R).card : ℝ) = H.card + (ends R).card := by exact_mod_cast card_union_of_disjoint h.disj
  have h1 := h.goodH.card
  have h2 := h.adm.card
  have h3 : 5 / 2 * T d ≤ 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) := by
    unfold T
    calc 5 / 2 * (2 ^ d * (d : ℝ) ^ (-(28 / 25) : ℝ)) = 2 ^ d * (5 / 2 * (d : ℝ) ^ (-(28 / 25) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)
  rw [hJ]
  linarith

/-- **Few short cycles**: the margin is `0.877 * 1.18 > 1`, see (8.6). -/
theorem few_short (hU : HoledUpper) (C : ℝ) (k : ℕ) : ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ∀ t : ℕ, 118 / 100 * T d ≤ t →
    ((many (R ⊔ π) 𝒳 (cls (JJ H R) (R ⊔ π) (Ishort k)) t fun _ => True).card : ℝ) ≤ 𝒳.card * (1 / 8) := by
  obtain ⟨C₁, K, hC₁, hK, h⟩ := hits_short hU C
  filter_upwards [h, eventually_ge_atTop 1, short_weight k hK, J_card C,
    term_bound (τ := 118 / 100) (ρ := 877 / 1000) (σ := 1998 / 1000) (by norm_num) (by norm_num) (by norm_num),
    exp_small (ρ := 877 / 1000 * (118 / 100)) (C₁ := C₁) (by norm_num)] with d h hd hw hJ hterm hexp
  intro B H R π 𝒳 hF t ht
  have hw0 : ∀ l : ℕ, (0 : ℝ) ≤ (K / d) ^ l := fun l => by positivity
  have hb := union_bound (P := R ⊔ π) (𝒳 := 𝒳) (𝒦 := cls (JJ H R) (R ⊔ π) (Ishort k)) (w := fun κ => (K / d) ^ len κ)
    (fun κ => hw0 _) (M := 𝒳.card * Real.exp (T d * Real.log d + C₁ * T d)) (by positivity) t (fun _ => True)
    fun D _ _ _ => h B H R π 𝒳 hF D
  refine hb.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hexp) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact hterm _ t (sum_nonneg fun κ _ => hw0 _)
    ((cls_sum _ _ _ hw0).trans (hw _ _ hF.jumps (hJ B H R π 𝒳 hF))) ht

/-- **Few intermediate cycles.** -/
theorem few_inter (hU : HoledUpper) (C : ℝ) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (B H : Finset (V d)) (R π : SimpleGraph (V d)) (𝒳 : Finset (SimpleGraph (V d))), Fam C B H R π 𝒳 →
    ∀ t : ℕ, 1 / 1000 * T d ≤ t →
    ((many (R ⊔ π) 𝒳 (cls (JJ H R) (R ⊔ π) (Iinter 4000 γ d)) t fun _ => True).card : ℝ) ≤ 𝒳.card * (1 / 8) := by
  obtain ⟨C₁, K, hC₁, hK, h⟩ := hits_short hU C
  obtain ⟨γ, hγ, hγ1, hw⟩ := inter_weight hK
  refine ⟨γ, hγ, hγ1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1, hw,
    term_bound (τ := 1 / 1000) (ρ := 1800) (σ := 1900) (by norm_num) (by norm_num) (by norm_num),
    exp_small (ρ := 1800 * (1 / 1000)) (C₁ := C₁) (by norm_num)] with d h hd hw hterm hexp
  intro B H R π 𝒳 hF t ht
  have hw0 : ∀ l : ℕ, (0 : ℝ) ≤ (K / d) ^ l := fun l => by positivity
  have hb := union_bound (P := R ⊔ π) (𝒳 := 𝒳) (𝒦 := cls (JJ H R) (R ⊔ π) (Iinter 4000 γ d))
    (w := fun κ => (K / d) ^ len κ)
    (fun κ => hw0 _) (M := 𝒳.card * Real.exp (T d * Real.log d + C₁ * T d)) (by positivity) t (fun _ => True)
    fun D _ _ _ => h B H R π 𝒳 hF D
  refine hb.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hexp) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact hterm _ t (sum_nonneg fun κ _ => hw0 _) ((cls_sum _ _ _ hw0).trans (hw _ _ hF.jumps)) ht

end GrayFine.Cycles
