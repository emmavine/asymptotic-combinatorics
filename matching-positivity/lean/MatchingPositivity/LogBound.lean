module

public import MatchingPositivity.Approx

/-! # The Newton norm of the logarithm is bounded in probability -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {n d b : ℕ}

lemma nnorm_mono {R R' : ℝ} (h0 : 0 ≤ R) (h : R ≤ R') (f : ℕ → ℝ) : nnorm n R f ≤ nnorm n R' f :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h j) (abs_nonneg _)

lemma nnorm_log_sub_le {R : ℝ} (hR : 1 ≤ R) (v : ℕ → ℝ) {a : ℝ} (hv : nnorm n R v ≤ a) (ha : a < 1) :
    nnorm n R (fun i => Real.log (1 + v i) - v i) ≤ a ^ 2 / (1 - a) := by
  have h0 : 0 ≤ nnorm n R v := nnorm_nonneg (by linarith) _
  have ha0 : 0 ≤ a := h0.trans hv
  have hs : HasSum (fun m : ℕ => a ^ 2 * a ^ m) (a ^ 2 * (1 - a)⁻¹) :=
    (hasSum_geometric_of_lt_one ha0 ha).mul_left _
  rw [div_eq_mul_inv]
  refine nnorm_tsum_le (by linarith)
    (g := fun m i => (-1) * ((-v i) ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℝ) + 1)))
    (fun i hi => ?_) (fun m => ?_) hs
  · have hvi : |-v i| < 1 := by
      rw [abs_neg]; exact ((abs_le_nnorm hR v hi).trans hv).trans_lt ha
    have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hvi).mul_left (-1)
    have h2 := (hasSum_nat_add_iff' 1).2 h1
    simpa using h2
  · have e : (fun i => (-1) * ((-v i) ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℝ) + 1))) =
        fun i => ((-1) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) + 1)) * v i ^ (m + 2) := by
      ext i; rw [neg_pow]; ring
    rw [e, nnorm_smul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1), ← pow_add]
    have h1 := (nnorm_pow_le hR v (n := n) (m + 2)).trans (pow_le_pow_left₀ h0 hv _)
    have h2 : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc _ ≤ 1 * nnorm n R (fun i => v i ^ (m + 2)) :=
          mul_le_mul_of_nonneg_right h2 (nnorm_nonneg (by linarith) _)
      _ ≤ _ := by rw [one_mul, add_comm 2 m]; exact h1

lemma nnorm_vv (hd : 3 ≤ d) (hn : 0 < n) {R : ℝ} (hR : 1 ≤ R) (hR2 : R < d - 1) :
    nnorm n R (vv n d) ≤ Real.exp (1 / (1 - R / (d - 1)) * (R - 1)) / (d - 1) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 := three_le (n := n) hd
  have e : ∀ i ≤ n, vv n d i = (1 / ((d : ℝ) - 1)) * PP n d 1 i := by
    intro i hi
    have a1 : (n : ℝ) ≠ 0 := by positivity
    have a2 : (d : ℝ) - 1 ≠ 0 := by linarith
    have a3 : ((n * d - n : ℕ) : ℝ) = n * (d - 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have a4 : ((n * d - i : ℕ) : ℝ) = n * d - i := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [PP, vv]
    simp only [Nat.descFactorial_one]
    rw [a3, a4]; field_simp
  rw [nnorm_congr e, nnorm_smul, abs_of_nonneg (by
    have : 0 < (d : ℝ) - 1 := by linarith
    positivity), one_div_mul_eq_div]
  have := PP_norm (n := n) hd (show 1 ≤ n by omega) hR hR2
  rw [pow_one] at this
  have : 0 < (d : ℝ) - 1 := by linarith
  gcongr

/-! ### The numbers of cycles -/

def sg (ℓ : ℕ) (k : ℕ) : ℝ := if k = ℓ then 1 else 0

/-- the number of cycles with `ℓ + 1` vertices on each side -/
noncomputable def XX (b ℓ : ℕ) (π : Equiv.Perm (Pt n d)) : ℝ := ∑ c ∈ pr b π, om (sg ℓ) c

lemma sg_nonneg (ℓ k : ℕ) : 0 ≤ sg ℓ k := by unfold sg; split_ifs <;> norm_num

lemma XX_nonneg (ℓ : ℕ) (π : Equiv.Perm (Pt n d)) : 0 ≤ XX b ℓ π :=
  sum_nonneg fun c _ => div_nonneg (sg_nonneg _ _) (by positivity)

lemma sum_om (w : ℕ → ℝ) (π : Equiv.Perm (Pt n d)) :
    ∑ c ∈ pr b π, om w c = ∑ ℓ : Fin b, w ℓ * XX b ℓ π := by
  simp only [XX, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single c.1]
  · simp only [om, sg, if_true]; ring
  · intro ℓ _ h
    have : ((c.1 : ℕ)) ≠ ℓ := fun h' => h (Fin.ext h'.symm)
    simp [om, sg, this]
  · intro h; exact absurd (mem_univ _) h

lemma XX_le (ℓ : ℕ) (π : Equiv.Perm (Pt n d)) : XX b ℓ π ≤ YY b π := by
  rw [YY, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun c _ => ?_
  have h0 : (0 : ℝ) ≤ (c.1 : ℕ) := by positivity
  have h1 : sg ℓ c.1 ≤ 1 := by unfold sg; split_ifs <;> norm_num
  rw [Nat.cast_one]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

lemma Ts_good {π : Equiv.Perm (Pt n d)} (hG : Good b π) (s : ℕ) (w : ℕ → ℝ) :
    Ts b s w π = s.factorial * ∑ A ∈ powersetCard s (CL b π), ∏ C ∈ A, gg (b := b) w π C := by
  have h1 := psi_good hG (s + 1) w
  have h2 := psi_good hG s w
  rw [Lt_eq_sum, sum_range_succ, ← Lt_eq_sum, psi, sum_range_succ, ← psi, h2] at h1
  have h3 := add_left_cancel h1
  rw [div_eq_iff (by positivity)] at h3
  rw [h3, mul_comm]

lemma sq_sum_eq {Y : Type*} [DecidableEq Y] (S : Finset Y) (g : Y → ℝ) :
    (∑ C ∈ S, g C) ^ 2 = 2 * ∑ A ∈ powersetCard 2 S, ∏ C ∈ A, g C + ∑ C ∈ S, g C ^ 2 := by
  induction S using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert C S hC ih =>
    have h1 : ∑ A ∈ powersetCard 2 (insert C S), ∏ D ∈ A, g D =
        ∑ A ∈ powersetCard 2 S, ∏ D ∈ A, g D + g C * ∑ D ∈ S, g D := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, powersetCard_succ_insert hC, sum_union, sum_image]
      · congr 1
        rw [powersetCard_one, sum_map, mul_sum]
        refine sum_congr rfl fun D hD => ?_
        have : C ∉ ({D} : Finset Y) := by rw [mem_singleton]; rintro rfl; exact hC hD
        simp only [Function.Embedding.coeFn_mk]
        rw [prod_insert this, prod_singleton]
      · intro A hA B hB hAB
        have hA' : C ∉ A := fun h => hC ((mem_powersetCard.1 hA).1 h)
        have hB' : C ∉ B := fun h => hC ((mem_powersetCard.1 hB).1 h)
        rw [← erase_insert hA', ← erase_insert hB', hAB]
      · rw [disjoint_left]
        intro A hA hA'
        obtain ⟨B, -, rfl⟩ := mem_image.1 hA'
        exact hC ((mem_powersetCard.1 hA).1 (mem_insert_self _ _))
    rw [sum_insert hC, sum_insert hC, h1, add_sq, ih]; ring

lemma XX_sq_le {π : Equiv.Perm (Pt n d)} (hG : Good b π) (ℓ : ℕ) :
    XX b ℓ π ^ 2 ≤ Ts b 2 (sg ℓ) π + XX b ℓ π := by
  have h1 : XX b ℓ π = ∑ C ∈ CL b π, gg (b := b) (sg ℓ) π C := (sum_gg _ _).symm
  rw [Ts_good hG, h1, sq_sum_eq, Nat.factorial_two]
  push_cast
  gcongr with C hC
  obtain ⟨k, θ, h0, h2, h⟩ := gg_eq π hC
  rw [h]
  have h3 : sg ℓ k ≤ 1 := by unfold sg; split_ifs <;> norm_num
  have h4 := sg_nonneg ℓ k
  have h5 : θ * sg ℓ k ≤ 1 := mul_le_one₀ h2 h4 h3
  nlinarith [mul_nonneg h0.le h4]

lemma avg_XX (hd : 3 ≤ d) {ℓ : ℕ} (hℓ : ℓ < b) :
    Tendsto (fun n => avg (n := n) (d := d) (XX b ℓ)) atTop (𝓝 (la d ℓ)) ∧
    Tendsto (fun n => avg (n := n) (d := d) (Ts b 2 (sg ℓ))) atTop (𝓝 (la d ℓ ^ 2)) := by
  have hs : ∑ k : Fin b, la d k * sg ℓ k = la d ℓ := by
    rw [sum_eq_single ⟨ℓ, hℓ⟩]
    · simp [sg]
    · intro k _ hk
      have : (k : ℕ) ≠ ℓ := fun h => hk (Fin.ext h)
      simp [sg, this]
    · intro h; exact absurd (mem_univ _) h
  have h := fun s => avg_Ts_null hd (w := fun _ => sg ℓ) (w₀ := sg ℓ) b s fun _ => tendsto_const_nhds
  simp only [hs] at h
  refine ⟨?_, h 2⟩
  have h1 := h 1
  rw [pow_one] at h1
  refine h1.congr fun n => ?_
  congr 1; ext π
  classical
  rw [Ts, XX, ← sum_coe_sort (pr b π)]
  symm
  refine sum_bij' (fun c _ => fun _ => (c : RC b n d)) (fun t ht => ⟨t 0, (mem_filter.1 ht).2.1 0⟩)
    ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl) ?_ ?_
  · intro c _
    refine mem_filter.2 ⟨mem_univ _, fun _ => c.2, fun i i' h => absurd (Subsingleton.elim i i') h⟩
  · intro t _; funext i; rw [Subsingleton.elim i 0]
  · intro c _; simp

/-- the variance of the number of cycles, on good configurations -/
lemma XX_var (hd : 3 ≤ d) {ℓ : ℕ} (hℓ : ℓ < b) : ∀ᶠ n : ℕ in atTop,
    avg (n := n) (d := d) (fun π => (1 - bad b π) * |XX b ℓ π - la d ℓ|) ≤ √(2 * la d ℓ) := by
  obtain ⟨h1, h2⟩ := avg_XX (b := b) hd hℓ
  have hl := la_pos hd ℓ
  have h3 : Tendsto (fun n => avg (n := n) (d := d) (fun π => bad b π * √(XX b ℓ π) ^ 2)) atTop
      (𝓝 0) := by
    refine bad_negligible hd b 1 (A := 1) (B := 1) zero_le_one (Eventually.of_forall fun n π => ?_)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), one_mul, one_mul, pow_one]
    refine Real.sqrt_le_iff.2 ⟨by have := YY_nonneg (b := b) π; linarith, ?_⟩
    have := YY_nonneg (b := b) π
    have := XX_le (b := b) ℓ π
    nlinarith
  have h4 := ((h2.add h1).add ((h1.const_mul (-2 * la d ℓ)).add (h3.const_mul (2 * la d ℓ)))).add
    (tendsto_const_nhds (x := la d ℓ ^ 2))
  have hlt : la d ℓ ^ 2 + la d ℓ + (-2 * la d ℓ * la d ℓ + 2 * la d ℓ * 0) + la d ℓ ^ 2 <
      2 * la d ℓ := by nlinarith
  filter_upwards [h4.eventually_lt_const hlt] with n hn
  refine Real.le_sqrt_of_sq_le ?_
  have hc := avg_mul_sq_le (n := n) (d := d) (fun _ => 1) (fun π => (1 - bad b π) * |XX b ℓ π - la d ℓ|)
  simp only [one_mul, one_pow, avg_const] at hc
  have hpt : ∀ π : Equiv.Perm (Pt n d), ((1 - bad b π) * |XX b ℓ π - la d ℓ|) ^ 2 ≤
      Ts b 2 (sg ℓ) π + XX b ℓ π + ((-2 * la d ℓ) * XX b ℓ π +
        (2 * la d ℓ) * (bad b π * √(XX b ℓ π) ^ 2)) + la d ℓ ^ 2 := by
    intro π
    have hX := XX_nonneg (b := b) ℓ π
    rw [Real.sq_sqrt hX, mul_pow, sq_abs]
    have hT : 0 ≤ Ts b 2 (sg ℓ) π := sum_nonneg fun t _ => prod_nonneg fun i _ =>
      div_nonneg (sg_nonneg _ _) (by positivity)
    rcases bad_cases (b := b) π with h | h
    · rw [h.1]; have := XX_sq_le h.2 ℓ; nlinarith
    · rw [h]; nlinarith [sq_nonneg (la d ℓ)]
  refine hc.trans ((avg_mono hpt).trans (le_trans (le_of_eq ?_) hn.le))
  rw [avg_add, avg_add, avg_add, avg_add, avg_smul, avg_smul, avg_const]

/-! ### The logarithm of the cycle series -/

noncomputable def lfun (b : ℕ) (π : Equiv.Perm (Pt n d)) (i : ℕ) : ℝ :=
  ∑ C ∈ CL b π, Real.log (1 + gg (b := b) (dl n d i) π C) - ∑ ℓ : Fin b, la d ℓ * dl n d i ℓ

noncomputable def NN (b : ℕ) (κ : ℝ) (π : Equiv.Perm (Pt n d)) : ℝ :=
  ∑ ℓ : Fin b, (|XX b ℓ π - la d ℓ| * κ ^ (2 * ((ℓ : ℕ) + 1)) +
    XX b ℓ π * κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2))

lemma lfun_norm {R κ : ℝ} (hR : 1 ≤ R) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hv : nnorm n R (vv n d) ≤ κ) (π : Equiv.Perm (Pt n d)) : nnorm n R (lfun b π) ≤ NN b κ π := by
  have hR0 : 0 ≤ R := by linarith
  have hκ2 : κ ^ 2 < 1 := pow_lt_one₀ hκ0 hκ1 (by norm_num)
  have hdl : ∀ ℓ, nnorm n R (fun i => dl n d i ℓ) ≤ κ ^ (2 * (ℓ + 1)) := fun ℓ =>
    (nnorm_pow_le hR _ _).trans (pow_le_pow_left₀ (nnorm_nonneg hR0 _) hv _)
  have e : lfun b π = fun i => ∑ ℓ : Fin b, (XX b ℓ π - la d ℓ) * dl n d i ℓ +
      ∑ C ∈ CL b π, (Real.log (1 + gg (b := b) (dl n d i) π C) - gg (b := b) (dl n d i) π C) := by
    funext i
    have h1 := (sum_gg (b := b) (dl n d i) π).trans (sum_om _ _)
    rw [lfun, sum_sub_distrib, h1]
    simp only [sub_mul, sum_sub_distrib]
    rw [sum_congr rfl fun (ℓ : Fin b) _ => mul_comm (XX b ℓ π) (dl n d i ℓ)]; ring
  rw [e]
  refine (nnorm_add_le hR0 _ _).trans ?_
  rw [NN, sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine (nnorm_sum_le hR0 _ _).trans (sum_le_sum fun ℓ _ => ?_)
    rw [nnorm_smul]; exact mul_le_mul_of_nonneg_left (hdl ℓ) (abs_nonneg _)
  · have h2 : ∑ ℓ : Fin b, XX b ℓ π * κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2) =
        ∑ C ∈ CL b π, gg (b := b) (fun ℓ => κ ^ (4 * (ℓ + 1))) π C / (1 - κ ^ 2) := by
      rw [← sum_div, ← sum_div, sum_gg, sum_om]
      congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [h2]
    refine (nnorm_sum_le hR0 _ _).trans (sum_le_sum fun C hC => ?_)
    obtain ⟨ℓ, θ, h0, h1, h⟩ := gg_eq π hC
    simp only [h]
    have h3 : nnorm n R (fun i => θ * dl n d i ℓ) ≤ θ * κ ^ (2 * ((ℓ : ℕ) + 1)) := by
      rw [nnorm_smul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left (hdl ℓ) h0.le
    have h5 : θ * κ ^ (2 * ((ℓ : ℕ) + 1)) ≤ κ ^ 2 := by
      calc _ ≤ 1 * κ ^ 2 := mul_le_mul h1 (pow_le_pow_of_le_one hκ0 hκ1.le (by omega))
            (by positivity) zero_le_one
        _ = _ := one_mul _
    refine (nnorm_log_sub_le hR _ h3 (h5.trans_lt hκ2)).trans ?_
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    calc (θ * κ ^ (2 * ((ℓ : ℕ) + 1))) ^ 2 = θ ^ 2 * κ ^ (4 * ((ℓ : ℕ) + 1)) := by
          rw [mul_pow, ← pow_mul]; congr 2; ring
      _ ≤ θ * κ ^ (4 * ((ℓ : ℕ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith

lemma avg_NN (hd : 3 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hq : ((d : ℝ) - 1) * κ ^ 2 < 1) :
    ∀ b : ℕ, ∀ᶠ n : ℕ in atTop, avg (n := n) (d := d) (fun π => (1 - bad b π) * NN b κ π) ≤
      (1 + 1 / (1 - κ ^ 2)) * (1 - ((d : ℝ) - 1) * κ ^ 2)⁻¹ := by
  intro b
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hκ2 : κ ^ 2 < 1 := pow_lt_one₀ hκ0 hκ1 (by norm_num)
  set q := ((d : ℝ) - 1) * κ ^ 2 with hqdef
  have hq0 : 0 ≤ q := by positivity
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ ℓ ∈ (univ : Finset (Fin b)), avg (n := n) (d := d)
      (fun π => (1 - bad b π) * |XX b ℓ π - la d ℓ|) ≤ √(2 * la d ℓ) := by
    rw [Filter.eventually_all_finset]; intro ℓ _; exact XX_var hd ℓ.2
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ ℓ ∈ (univ : Finset (Fin b)), avg (n := n) (d := d) (XX b ℓ) ≤
      2 * la d ℓ := by
    rw [Filter.eventually_all_finset]; intro ℓ _
    filter_upwards [(avg_XX hd ℓ.2).1.eventually_lt_const
      (show la d ℓ < 2 * la d ℓ by linarith [la_pos hd (ℓ : ℕ)])] with n hn using hn.le
  filter_upwards [h1, h2] with n h1 h2
  have hla : ∀ ℓ : ℕ, 2 * la d ℓ ≤ (((d : ℝ) - 1) ^ (ℓ + 1)) ^ 2 := by
    intro ℓ
    have h0 : (0 : ℝ) ≤ ℓ := by positivity
    have e : 2 * la d ℓ = ((d : ℝ) - 1) ^ (2 * (ℓ + 1)) / ((ℓ : ℝ) + 1) := by
      rw [la]; field_simp
    rw [e, ← pow_mul, mul_comm (ℓ + 1) 2]
    exact div_le_self (by positivity) (by linarith)
  calc _ ≤ avg (n := n) (d := d) (fun π => ∑ ℓ : Fin b,
        (κ ^ (2 * ((ℓ : ℕ) + 1)) * ((1 - bad b π) * |XX b ℓ π - la d ℓ|) +
          κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2) * XX b ℓ π)) := by
        refine avg_mono fun π => ?_
        rw [NN, mul_sum]
        refine sum_le_sum fun ℓ _ => ?_
        have hX := XX_nonneg (b := b) ℓ π
        have h3 : 0 ≤ XX b ℓ π * κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2) :=
          div_nonneg (by positivity) (by linarith)
        have h4 : κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2) * XX b ℓ π =
          XX b ℓ π * κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2) := by ring
        rw [h4]
        rcases bad_cases (b := b) π with h | h
        · rw [h.1]; linarith
        · rw [h]; linarith
    _ = ∑ ℓ : Fin b, (κ ^ (2 * ((ℓ : ℕ) + 1)) * avg (n := n) (d := d)
          (fun π => (1 - bad b π) * |XX b ℓ π - la d ℓ|) +
          κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2) * avg (n := n) (d := d) (XX b ℓ)) := by
        rw [avg_sum]; exact sum_congr rfl fun ℓ _ => by rw [avg_add, avg_smul, avg_smul]
    _ ≤ ∑ ℓ : Fin b, (1 + 1 / (1 - κ ^ 2)) * q ^ (ℓ : ℕ) := by
        refine sum_le_sum fun ℓ _ => ?_
        have hqs : q ^ ((ℓ : ℕ) + 1) ≤ q ^ (ℓ : ℕ) := pow_le_pow_of_le_one hq0 hq.le (by omega)
        have a1 : κ ^ (2 * ((ℓ : ℕ) + 1)) * √(2 * la d ℓ) ≤ q ^ ((ℓ : ℕ) + 1) := by
          have : √(2 * la d ℓ) ≤ ((d : ℝ) - 1) ^ ((ℓ : ℕ) + 1) :=
            Real.sqrt_le_iff.2 ⟨by positivity, hla ℓ⟩
          calc _ ≤ κ ^ (2 * ((ℓ : ℕ) + 1)) * ((d : ℝ) - 1) ^ ((ℓ : ℕ) + 1) := by gcongr
            _ = _ := by rw [hqdef, mul_pow, ← pow_mul]; ring
        have a2 : κ ^ (4 * ((ℓ : ℕ) + 1)) * (2 * la d ℓ) ≤ q ^ ((ℓ : ℕ) + 1) := by
          calc _ ≤ κ ^ (4 * ((ℓ : ℕ) + 1)) * (((d : ℝ) - 1) ^ ((ℓ : ℕ) + 1)) ^ 2 := by
                have := hla ℓ; gcongr
            _ = (q ^ ((ℓ : ℕ) + 1)) ^ 2 := by
                rw [hqdef, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
                  show 4 * ((ℓ : ℕ) + 1) = 2 * ((ℓ : ℕ) + 1) * 2 by ring]; ring
            _ ≤ _ := by
                have h5 : q ^ ((ℓ : ℕ) + 1) ≤ 1 := pow_le_one₀ hq0 hq.le
                have h6 : 0 ≤ q ^ ((ℓ : ℕ) + 1) := by positivity
                nlinarith
        have hk : 0 < 1 - κ ^ 2 := by linarith
        calc _ ≤ κ ^ (2 * ((ℓ : ℕ) + 1)) * √(2 * la d ℓ) +
              κ ^ (4 * ((ℓ : ℕ) + 1)) / (1 - κ ^ 2) * (2 * la d ℓ) := by
              have := h1 ℓ (mem_univ _); have := h2 ℓ (mem_univ _)
              gcongr
          _ = κ ^ (2 * ((ℓ : ℕ) + 1)) * √(2 * la d ℓ) +
              (κ ^ (4 * ((ℓ : ℕ) + 1)) * (2 * la d ℓ)) / (1 - κ ^ 2) := by ring
          _ ≤ q ^ (ℓ : ℕ) + q ^ (ℓ : ℕ) / (1 - κ ^ 2) := by
              gcongr
              · exact a1.trans hqs
              · exact a2.trans hqs
          _ = _ := by ring
    _ ≤ _ := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun ℓ => q ^ ℓ) b, ← tsum_geometric_of_lt_one hq0 hq]
        refine mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hq0 hq).sum_le_tsum _ fun _ _ => by positivity) ?_
        have : 0 < 1 - κ ^ 2 := by linarith
        positivity

/-- the exponential of `lfun` on good configurations with few cycles -/
lemma exp_lfun (hd : 3 ≤ d) {π : Equiv.Perm (Pt n d)} (hG : Good b π) {m : ℕ} (hm : YY b π < m) {i : ℕ}
    (hi : i ≤ n) : Real.exp (lfun b π i) =
      Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d i ℓ) * psi b m (dl n d i) π := by
  have hc : #(CL b π) < m := by
    have h1 : (#(pr b π) : ℝ) < m := hm
    exact card_image_le.trans_lt (by exact_mod_cast h1)
  rw [psi_good hG, Lt_eq_prod hc, lfun, sub_eq_neg_add, Real.exp_add, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun C hC => Real.exp_log ?_
  obtain ⟨ℓ, θ, h0, h1, h⟩ := gg_eq π hC
  rw [h]
  have := mul_nonneg h0.le (dl_bounds hd hi (ℓ : ℕ)).1
  linarith

open Classical in
/-- indicator of the failure of the bound -/
noncomputable def failK (R K : ℝ) (π : Equiv.Perm (Pt n d)) : ℝ :=
  if (∀ i ≤ n, 0 < W π i) ∧ nnorm n R (fun i => Real.log (W π i)) ≤ K then 0 else 1

set_option maxHeartbeats 2000000 in
theorem log_tight (hd : 3 ≤ d) : ∃ R : ℝ, 1 < R ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, avg (n := n) (d := d) (failK R K) ≤ ε := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨R₁, CW, hR₁, hCW, htight⟩ := tightness hd
  -- the radius
  obtain ⟨R₂, hR2, hR21, hR2d, hE⟩ : ∃ R : ℝ, 1 < R ∧ R ≤ R₁ ∧ R < d - 1 ∧
      Real.exp (1 / (1 - R / (d - 1)) * (R - 1)) ^ 2 < 2 := by
    have hc : ContinuousAt (fun R : ℝ => Real.exp (1 / (1 - R / ((d : ℝ) - 1)) * (R - 1)) ^ 2) 1 := by
      have : (1 : ℝ) - 1 / ((d : ℝ) - 1) ≠ 0 := by
        have : 1 / ((d : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      fun_prop (disch := assumption)
    have h1 : ∀ᶠ R in 𝓝 (1 : ℝ), Real.exp (1 / (1 - R / ((d : ℝ) - 1)) * (R - 1)) ^ 2 < 2 :=
      hc.eventually_lt continuousAt_const (by simp)
    have h2 : ∀ᶠ R in 𝓝 (1 : ℝ), R < (d : ℝ) - 1 := eventually_lt_nhds (by linarith)
    have h4 : ∀ᶠ R in 𝓝 (1 : ℝ), R < R₁ := eventually_lt_nhds hR₁
    have h3 : ∀ᶠ R in 𝓝[>] (1 : ℝ), 1 < R := eventually_mem_nhdsWithin
    obtain ⟨R, a, e, b, c⟩ := (h3.and ((h4.and (h2.and h1)).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨R, a, e.le, b, c⟩
  set E := Real.exp (1 / (1 - R₂ / ((d : ℝ) - 1)) * (R₂ - 1)) with hEdef
  set κ := E / ((d : ℝ) - 1) with hκ
  have hD : 0 < (d : ℝ) - 1 := by linarith
  have hE0 : 0 < E := Real.exp_pos _
  have hκ0 : 0 ≤ κ := by positivity
  have hq : ((d : ℝ) - 1) * κ ^ 2 < 1 := by
    have : ((d : ℝ) - 1) * κ ^ 2 = E ^ 2 / (d - 1) := by rw [hκ]; field_simp
    rw [this, div_lt_one hD]; linarith
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one hD]; nlinarith
  have hκ2 : κ ^ 2 < 1 := pow_lt_one₀ hκ0 hκ1 (by norm_num)
  set K₀ := (1 + 1 / (1 - κ ^ 2)) * (1 - ((d : ℝ) - 1) * κ ^ 2)⁻¹ with hK₀
  have hK₀0 : 0 < K₀ := by
    have a1 : 0 < 1 - κ ^ 2 := by linarith
    have a2 : 0 < 1 - ((d : ℝ) - 1) * κ ^ 2 := by linarith
    positivity
  refine ⟨(1 + R₂) / 2, by linarith, fun ε hε => ?_⟩
  set R := (1 + R₂) / 2 with hRdef
  have hR1 : 1 < R := by rw [hRdef]; linarith
  have hRR : R < R₂ := by rw [hRdef]; linarith
  set Kl := 5 * K₀ / ε with hKl
  have hKl0 : 0 < Kl := by positivity
  set KW := 5 * CW / ε with hKW
  have hKW0 : 0 < KW := by positivity
  refine ⟨Kl + 1, by linarith, ?_⟩
  -- finitely many points control the norm
  obtain ⟨P, δ, hP, hδ, hcontrol⟩ := norm_control hR1.le hRR
    (show 0 < KW + Real.exp Kl by positivity) (show 0 < Real.exp (-Kl) / 2 by positivity)
  set ε' := δ ^ 2 * ε / (5 * (#P + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hB : ∀ᶠ b : ℕ in atTop, ∀ p ∈ P, ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      avg (n := n) (d := d) (fun π => (1 - bad b π) *
        (W π (pt p n) - Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d (pt p n) ℓ) *
          psi b m (dl n d (pt p n)) π) ^ 2) ≤ ε' := by
    rw [Filter.eventually_all_finset]
    exact fun p hp => approx hd (hP p hp).1 (hP p hp).2 hε'0
  obtain ⟨b, hb⟩ := hB.exists
  obtain ⟨CY, hCY, hY⟩ := YY_moment hd b 1 (zero_le_one (α := ℝ))
  have hM : ∀ᶠ m : ℕ in atTop, (0 < m ∧ 5 * CY / ε ≤ m) ∧ ∀ p ∈ P, ∀ᶠ n : ℕ in atTop,
      avg (n := n) (d := d) (fun π => (1 - bad b π) *
        (W π (pt p n) - Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d (pt p n) ℓ) *
          psi b m (dl n d (pt p n)) π) ^ 2) ≤ ε' := by
    refine Filter.Eventually.and ((eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)) ?_
    rw [Filter.eventually_all_finset]; exact hb
  obtain ⟨m, ⟨hm0, hmY⟩, hm⟩ := hM.exists
  obtain ⟨Cb, hCb, hbad⟩ := bad_small (d := d) hd b
  have hbad' : ∀ᶠ n : ℕ in atTop, avg (n := n) (d := d) (bad b) ≤ ε / 5 := by
    filter_upwards [hbad, (tendsto_const_div_atTop_nhds_zero_nat Cb).eventually_lt_const
      (show 0 < ε / 5 by positivity)] with n h1 h2 using h1.trans h2.le
  have hP' : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, avg (n := n) (d := d) (fun π => (1 - bad b π) *
        (W π (pt p n) - Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d (pt p n) ℓ) *
          psi b m (dl n d (pt p n)) π) ^ 2) ≤ ε' := by
    rw [Filter.eventually_all_finset]; exact hm
  filter_upwards [hcontrol, hbad', hP', hY, avg_NN hd hκ0 hκ1 hq b, eventually_gt_atTop 0]
    with n hcontrol hbad hP' hY hNN hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set Q : ℝ → Equiv.Perm (Pt n d) → ℝ := fun p π => (1 - bad b π) *
        (W π (pt p n) - Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d (pt p n) ℓ) *
          psi b m (dl n d (pt p n)) π) ^ 2 with hQ
  have hgood0 : ∀ π : Equiv.Perm (Pt n d), 0 ≤ 1 - bad b π := by
    intro π; rcases bad_cases (b := b) π with h | h
    · rw [h.1]; norm_num
    · rw [h]; norm_num
  have hQ0 : ∀ p π, 0 ≤ Q p π := fun p π => mul_nonneg (hgood0 π) (sq_nonneg _)
  have hNN0 : ∀ π : Equiv.Perm (Pt n d), 0 ≤ NN b κ π := by
    intro π
    refine sum_nonneg fun ℓ _ => ?_
    have := XX_nonneg (b := b) ℓ π
    have h1 : 0 < 1 - κ ^ 2 := by linarith
    positivity
  have hbad0 : ∀ π : Equiv.Perm (Pt n d), 0 ≤ bad b π := by
    intro π; rcases bad_cases (b := b) π with h | h
    · rw [h.1]
    · rw [h]; norm_num
  -- the union bound
  have hpt : ∀ π : Equiv.Perm (Pt n d), failK R (Kl + 1) π ≤
      bad b π + (1 / Kl * ((1 - bad b π) * NN b κ π) + (1 / KW * nnorm n R₁ (W π) +
        (1 / (m : ℝ) * (1 + 1 * YY b π) ^ 1 + ∑ p ∈ P, 1 / δ ^ 2 * Q p π))) := by
    intro π
    have t2 : 0 ≤ 1 / Kl * ((1 - bad b π) * NN b κ π) :=
      mul_nonneg (by positivity) (mul_nonneg (hgood0 π) (hNN0 π))
    have t3 : 0 ≤ 1 / KW * nnorm n R₁ (W π) :=
      mul_nonneg (by positivity) (nnorm_nonneg (by linarith) _)
    have t4 : 0 ≤ 1 / (m : ℝ) * (1 + 1 * YY b π) ^ 1 := by
      have := YY_nonneg (b := b) π; positivity
    have t5 : ∀ p ∈ P, 0 ≤ 1 / δ ^ 2 * Q p π := fun p _ => mul_nonneg (by positivity) (hQ0 p π)
    have t5' := sum_nonneg t5
    by_contra hcon
    push Not at hcon
    have hf1 : failK R (Kl + 1) π ≤ 1 := by unfold failK; split_ifs <;> norm_num
    -- the configuration is good
    have hG : bad b π = 0 ∧ Good b π := by
      rcases bad_cases (b := b) π with h | h
      · exact h
      · rw [h] at hcon; linarith
    rw [hG.1, sub_zero, one_mul] at t2 hcon
    have g2 : NN b κ π < Kl := by
      have : 1 / Kl * NN b κ π < 1 := by linarith
      rwa [one_div_mul_eq_div, div_lt_one hKl0] at this
    have g3 : nnorm n R₁ (W π) < KW := by
      have : 1 / KW * nnorm n R₁ (W π) < 1 := by linarith
      rwa [one_div_mul_eq_div, div_lt_one hKW0] at this
    have g4 : YY b π < m := by
      have : 1 / (m : ℝ) * (1 + 1 * YY b π) ^ 1 < 1 := by linarith
      rw [one_div_mul_eq_div, div_lt_one hm', pow_one, one_mul] at this; linarith
    have g5 : ∀ p ∈ P, |W π (pt p n) - Real.exp (lfun b π (pt p n))| ≤ δ := by
      intro p hp
      have h1 := (single_le_sum t5 hp).trans_lt (show ∑ p ∈ P, 1 / δ ^ 2 * Q p π < 1 by linarith)
      rw [one_div_mul_eq_div, div_lt_one (by positivity)] at h1
      simp only [hQ, hG.1, sub_zero, one_mul] at h1
      rw [exp_lfun hd hG.2 g4 (pt_le (hP p hp).2.le n)]
      exact (abs_lt_of_sq_lt_sq h1 hδ.le).le
    have hl : nnorm n R₂ (lfun b π) ≤ Kl :=
      (lfun_norm hR2.le hκ0 hκ1 (nnorm_vv hd hn hR2.le hR2d) π).trans g2.le
    have hlR : nnorm n R (lfun b π) ≤ Kl := (nnorm_mono (by linarith) hRR.le _).trans hl
    -- the difference is small in norm
    have hf : nnorm n R (fun i => W π i - Real.exp (lfun b π i)) ≤ Real.exp (-Kl) / 2 := by
      refine hcontrol _ ?_ g5
      refine (nnorm_sub_le (by linarith) _ _).trans (add_le_add ?_ ?_)
      · exact (nnorm_mono (by linarith) hR21 _).trans g3.le
      · exact (nnorm_exp_le hR2.le _).trans (Real.exp_le_exp.2 hl)
    set v : ℕ → ℝ := fun i => (W π i - Real.exp (lfun b π i)) * Real.exp (-1 * lfun b π i) with hv
    have hvn : nnorm n R v ≤ 1 / 2 := by
      have h1 : nnorm n R (fun i => Real.exp (-1 * lfun b π i)) ≤ Real.exp Kl := by
        refine (nnorm_exp_le hR1.le _).trans (Real.exp_le_exp.2 ?_)
        rw [nnorm_smul]; simpa using hlR
      calc _ ≤ _ := nnorm_mul_le hR1.le _ _
        _ ≤ Real.exp (-Kl) / 2 * Real.exp Kl :=
            mul_le_mul hf h1 (nnorm_nonneg (by linarith) _) (by positivity)
        _ = 1 / 2 := by rw [div_mul_eq_mul_div, ← Real.exp_add]; simp
    have hWv : ∀ i, W π i = Real.exp (lfun b π i) * (1 + v i) := by
      intro i
      have : Real.exp (-1 * lfun b π i) = (Real.exp (lfun b π i))⁻¹ := by
        rw [neg_one_mul, Real.exp_neg]
      simp only [hv, this]
      have := (Real.exp_pos (lfun b π i)).ne'
      field_simp; ring
    have hv1 : ∀ i ≤ n, 0 < 1 + v i := by
      intro i hi
      have := abs_le.1 ((abs_le_nnorm hR1.le v hi).trans hvn)
      linarith [this.1]
    have hsucc : failK R (Kl + 1) π = 0 := by
      refine if_pos ⟨fun i hi => ?_, ?_⟩
      · rw [hWv]; exact mul_pos (Real.exp_pos _) (hv1 i hi)
      · rw [nnorm_congr (g := fun i => lfun b π i + Real.log (1 + v i)) fun i hi => by
          rw [hWv, Real.log_mul (Real.exp_pos _).ne' (hv1 i hi).ne', Real.log_exp]]
        refine (nnorm_add_le (by linarith) _ _).trans (add_le_add hlR ?_)
        refine (nnorm_log_le hR1.le v (by linarith)).trans ?_
        rw [div_le_one (by linarith)]; linarith
    rw [hsucc] at hcon
    linarith
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_add, avg_add, avg_add, avg_smul, avg_smul, avg_smul, avg_sum]
  have s2 : 1 / Kl * avg (n := n) (d := d) (fun π => (1 - bad b π) * NN b κ π) ≤ ε / 5 := by
    calc _ ≤ 1 / Kl * K₀ := by gcongr
      _ = _ := by rw [hKl]; field_simp
  have s3 : 1 / KW * avg (n := n) (d := d) (fun π => nnorm n R₁ (W π)) ≤ ε / 5 := by
    calc _ ≤ 1 / KW * CW := by gcongr; exact htight n
      _ = _ := by rw [hKW]; field_simp
  have s4 : 1 / (m : ℝ) * avg (n := n) (d := d) (fun π => (1 + 1 * YY b π) ^ 1) ≤ ε / 5 := by
    calc _ ≤ 1 / (m : ℝ) * CY := by gcongr
      _ ≤ _ := by
          rw [one_div_mul_eq_div, div_le_iff₀ hm']
          rw [div_le_iff₀ hε] at hmY; linarith
  have s5 : ∑ p ∈ P, avg (n := n) (d := d) (fun π => 1 / δ ^ 2 * Q p π) ≤ ε / 5 := by
    calc _ ≤ ∑ _p ∈ P, 1 / δ ^ 2 * ε' := by
          refine sum_le_sum fun p hp => ?_
          rw [avg_smul]; exact mul_le_mul_of_nonneg_left (hP' p hp) (by positivity)
      _ = #P * (1 / δ ^ 2 * ε') := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (#P + 1) * (1 / δ ^ 2 * ε') := by gcongr; linarith
      _ = _ := by rw [hε']; field_simp
  linarith

end MatchingPositivity
