module

public import ArcMarginals.Realization.Couplings.Mass

@[expose] public section

/-!
# Dispersion from the local norm, limits, monotonicity of the mass coefficients
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Couplings

open Finset Matrix Filter Topology Toolbox.Circuits

/-! ## One step of `Dm W h` on a polynomial set -/

section Step

variable {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ]
  {W : ρ → χ → ℝ} {a D cd b : ℝ} {nn : ℕ → ℕ} {n C : ℕ}

lemma le_of_sq_bound {Y X b : ℝ} (hY : 0 ≤ Y) (hX : 0 ≤ X) (h : Y ^ 2 ≤ b ^ 2 * X * Y) : Y ≤ b ^ 2 * X := by
  rcases hY.eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (sq_nonneg _) hX
  exact le_of_mul_le_mul_right (by rwa [← sq]) h0

/-- The local norm bounds one step `x ↦ A x` for `x` supported on a polynomial set. -/
lemma step_right (hW : Dispersed a D cd nn n W) (h : ρ ≃ χ) (hn : nn C ≤ n) (hn1 : (1 : ℝ) ≤ n)
    (hD : 0 ≤ D) (T : Finset ρ) (hT : (T.card : ℝ) * (n : ℝ) ^ D ≤ (n : ℝ) ^ C) (x : ρ → ℝ)
    (hx : ∀ v ∉ T, x v = 0) :
    ∑ u, (∑ v, W u (h v) * x v) ^ 2 ≤ (cd * (n : ℝ) ^ (-a)) ^ 2 * ∑ v ∈ T, x v ^ 2 := by
  classical
  set y : ρ → ℝ := fun u => ∑ v, W u (h v) * x v with hy
  set S := univ.filter fun u => ∃ v ∈ T, W u (h v) ≠ 0 with hS
  have hyT : ∀ u, y u = ∑ v ∈ T, W u (h v) * x v := fun u =>
    (sum_subset (subset_univ T) fun v _ hv => by rw [hx v hv, mul_zero]).symm
  have hy0 : ∀ u ∉ S, y u = 0 := by
    intro u hu
    rw [hyT]
    refine sum_eq_zero fun v hv => ?_
    have : W u (h v) = 0 := by
      by_contra hc
      exact hu (mem_filter.2 ⟨mem_univ _, v, hv, hc⟩)
    rw [this, zero_mul]
  have hSc : (S.card : ℝ) ≤ (n : ℝ) ^ C := by
    refine le_trans ?_ hT
    have hsub : S ⊆ T.biUnion fun v => univ.filter fun u => W u (h v) ≠ 0 := by
      intro u hu
      obtain ⟨v, hv, h'⟩ := (mem_filter.1 hu).2
      exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _, h'⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    calc (S.card : ℝ) ≤ ∑ v ∈ T, ((univ.filter fun u => W u (h v) ≠ 0).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ _v ∈ T, (n : ℝ) ^ D := sum_le_sum fun v _ => hW.col_deg (h v)
      _ = T.card * (n : ℝ) ^ D := by rw [sum_const, nsmul_eq_mul]
  have hTc : (T.card : ℝ) ≤ (n : ℝ) ^ C :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hn1 hD)).trans hT
  have himg : ((T.image h).card : ℝ) ≤ (n : ℝ) ^ C := by
    rw [card_image_of_injective _ h.injective]; exact hTc
  have key := hW.localNorm C hn S (T.image h) hSc himg y (fun c => x (h.symm c))
  have e1 : ∑ u ∈ S, ∑ c ∈ T.image h, W u c * y u * x (h.symm c) = ∑ u ∈ S, y u ^ 2 := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_image h.injective.injOn, sq]
    conv_rhs => arg 2; rw [hyT u]
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by rw [Equiv.symm_apply_apply]; ring
  have e2 : ∑ c ∈ T.image h, x (h.symm c) ^ 2 = ∑ v ∈ T, x v ^ 2 := by
    rw [sum_image h.injective.injOn]
    exact sum_congr rfl fun v _ => by rw [Equiv.symm_apply_apply]
  have e3 : ∑ u, y u ^ 2 = ∑ u ∈ S, y u ^ 2 :=
    (sum_subset (subset_univ S) fun u _ hu => by rw [hy0 u hu, zero_pow two_ne_zero]).symm
  rw [e1, e2] at key
  show ∑ u, y u ^ 2 ≤ _
  rw [e3]
  exact le_of_sq_bound (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (key.trans_eq (by ring))

/-- The same for the transpose. -/
lemma step_left (hW : Dispersed a D cd nn n W) (h : ρ ≃ χ) (hn : nn C ≤ n) (hn1 : (1 : ℝ) ≤ n)
    (hD : 0 ≤ D) (T : Finset ρ) (hT : (T.card : ℝ) * (n : ℝ) ^ D ≤ (n : ℝ) ^ C) (x : ρ → ℝ)
    (hx : ∀ u ∉ T, x u = 0) :
    ∑ v, (∑ u, W u (h v) * x u) ^ 2 ≤ (cd * (n : ℝ) ^ (-a)) ^ 2 * ∑ u ∈ T, x u ^ 2 := by
  classical
  set y : ρ → ℝ := fun v => ∑ u, W u (h v) * x u with hy
  set S := univ.filter fun v => ∃ u ∈ T, W u (h v) ≠ 0 with hS
  have hyT : ∀ v, y v = ∑ u ∈ T, W u (h v) * x u := fun v =>
    (sum_subset (subset_univ T) fun u _ hu => by rw [hx u hu, mul_zero]).symm
  have hy0 : ∀ v ∉ S, y v = 0 := by
    intro v hv
    rw [hyT]
    refine sum_eq_zero fun u hu => ?_
    have : W u (h v) = 0 := by
      by_contra hc
      exact hv (mem_filter.2 ⟨mem_univ _, u, hu, hc⟩)
    rw [this, zero_mul]
  have hSc : (S.card : ℝ) ≤ (n : ℝ) ^ C := by
    refine le_trans ?_ hT
    have hsub : S ⊆ T.biUnion fun u => univ.filter fun v => W u (h v) ≠ 0 := by
      intro v hv
      obtain ⟨u, hu, h'⟩ := (mem_filter.1 hv).2
      exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, h'⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∀ u, ((univ.filter fun v => W u (h v) ≠ 0).card : ℝ) ≤ (n : ℝ) ^ D := by
      intro u
      refine le_trans ?_ (hW.row_deg u)
      refine Nat.cast_le.2 (card_le_card_of_injOn h (fun v hv => ?_) h.injective.injOn)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
    calc (S.card : ℝ) ≤ ∑ u ∈ T, ((univ.filter fun v => W u (h v) ≠ 0).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ _u ∈ T, (n : ℝ) ^ D := sum_le_sum fun u _ => h2 u
      _ = T.card * (n : ℝ) ^ D := by rw [sum_const, nsmul_eq_mul]
  have hTc : (T.card : ℝ) ≤ (n : ℝ) ^ C :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hn1 hD)).trans hT
  have himg : ((S.image h).card : ℝ) ≤ (n : ℝ) ^ C := by
    rw [card_image_of_injective _ h.injective]; exact hSc
  have key := hW.localNorm C hn T (S.image h) hTc himg x (fun c => y (h.symm c))
  have e1 : ∑ u ∈ T, ∑ c ∈ S.image h, W u c * x u * y (h.symm c) = ∑ v ∈ S, y v ^ 2 := by
    simp only [sum_image h.injective.injOn, Equiv.symm_apply_apply]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sq]
    conv_rhs => arg 2; rw [hyT v]
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have e2 : ∑ c ∈ S.image h, y (h.symm c) ^ 2 = ∑ v ∈ S, y v ^ 2 := by
    rw [sum_image h.injective.injOn]
    exact sum_congr rfl fun v _ => by rw [Equiv.symm_apply_apply]
  have e3 : ∑ v, y v ^ 2 = ∑ v ∈ S, y v ^ 2 :=
    (sum_subset (subset_univ S) fun v _ hv => by rw [hy0 v hv, zero_pow two_ne_zero]).symm
  rw [e1, e2] at key
  show ∑ v, y v ^ 2 ≤ _
  rw [e3]
  exact le_of_sq_bound (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (key.trans_eq (by ring))

/-- **Dispersion**: after `j` steps the entries are at most `(cd n^{-a})^j`. -/
lemma entry_pow (hW : Dispersed a D cd nn n W) (h : ρ ≃ χ) (hn : nn C ≤ n) (hn1 : (1 : ℝ) ≤ n)
    (hD : 0 ≤ D) (hcd : 0 ≤ cd) (A : Matrix ρ ρ ℝ) (hA : ∀ u v, A u v = W u (h v)) (j : ℕ)
    (hj : (n : ℝ) ^ (D * j) ≤ (n : ℝ) ^ C) (u v : ρ) : (A ^ j) u v ≤ (cd * (n : ℝ) ^ (-a)) ^ j := by
  classical
  set b := cd * (n : ℝ) ^ (-a) with hb
  have hb0 : 0 ≤ b := mul_nonneg hcd (by positivity)
  have hnD : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow hn1 hD
  have main : ∀ k ≤ j, ∃ T : Finset ρ, (T.card : ℝ) ≤ ((n : ℝ) ^ D) ^ k ∧
      (∀ w ∉ T, (A ^ k) w v = 0) ∧ ∑ w ∈ T, (A ^ k) w v ^ 2 ≤ (b ^ 2) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{v}, by simp, fun w hw => ?_, by simp⟩
      rw [pow_zero, Matrix.one_apply_ne (by simpa using hw)]
    | succ k ih =>
      intro hk
      obtain ⟨T, hTc, hT0, hTn⟩ := ih (by omega)
      set T' := univ.filter fun w => ∃ t ∈ T, W w (h t) ≠ 0 with hT'
      have hstep : ∀ w, (A ^ (k + 1)) w v = ∑ t, W w (h t) * (A ^ k) t v := fun w => by
        rw [pow_succ', Matrix.mul_apply]
        exact sum_congr rfl fun t _ => by rw [hA]
      have hzero : ∀ w ∉ T', (A ^ (k + 1)) w v = 0 := by
        intro w hw
        rw [hstep]
        refine sum_eq_zero fun t _ => ?_
        by_cases ht : t ∈ T
        · have : W w (h t) = 0 := by
            by_contra hc
            exact hw (mem_filter.2 ⟨mem_univ _, t, ht, hc⟩)
          rw [this, zero_mul]
        · rw [hT0 t ht, mul_zero]
      have hTD : (T.card : ℝ) * (n : ℝ) ^ D ≤ (n : ℝ) ^ C := by
        refine (mul_le_mul_of_nonneg_right hTc (by positivity)).trans (le_trans ?_ hj)
        rw [← pow_succ, ← Real.rpow_natCast ((n : ℝ) ^ D), ← Real.rpow_mul (Nat.cast_nonneg _)]
        refine Real.rpow_le_rpow_of_exponent_le hn1 (mul_le_mul_of_nonneg_left ?_ hD)
        exact_mod_cast hk
      refine ⟨T', ?_, hzero, ?_⟩
      · have hsub : T' ⊆ T.biUnion fun t => univ.filter fun w => W w (h t) ≠ 0 := by
          intro w hw
          obtain ⟨t, ht, h'⟩ := (mem_filter.1 hw).2
          exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨mem_univ _, h'⟩⟩
        have h1 := (card_le_card hsub).trans card_biUnion_le
        calc (T'.card : ℝ) ≤ ∑ t ∈ T, ((univ.filter fun w => W w (h t) ≠ 0).card : ℝ) := by
              exact_mod_cast h1
          _ ≤ ∑ _t ∈ T, (n : ℝ) ^ D := sum_le_sum fun t _ => hW.col_deg (h t)
          _ = T.card * (n : ℝ) ^ D := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) ^ D) ^ (k + 1) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_right hTc (by positivity)
      · have h1 := step_right hW h hn hn1 hD T hTD (fun t => (A ^ k) t v) hT0
        rw [← hb] at h1
        refine (sum_le_sum_of_subset_of_nonneg (subset_univ T') fun _ _ _ => sq_nonneg _).trans ?_
        simp only [hstep]
        refine h1.trans ?_
        rw [pow_succ' (b ^ 2)]
        exact mul_le_mul_of_nonneg_left hTn (sq_nonneg _)
  obtain ⟨T, -, hT0, hTn⟩ := main j le_rfl
  by_cases hu : u ∈ T
  · have h1 : (A ^ j) u v ^ 2 ≤ (b ^ j) ^ 2 := by
      refine (single_le_sum (f := fun w => (A ^ j) w v ^ 2) (fun _ _ => sq_nonneg _) hu).trans
        (hTn.trans_eq ?_)
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    exact (abs_le_of_sq_le_sq' h1 (pow_nonneg hb0 _)).2
  · rw [hT0 u hu]; exact pow_nonneg hb0 _

/-- Entry bounds propagate to later times. -/
lemma entry_later {A : Matrix ρ ρ ℝ} (h0 : ∀ u v, 0 ≤ A u v) (hrow : ∀ u, ∑ v, A u v = 1) {k t : ℕ}
    (hkt : k ≤ t) {η : ℝ} (h : ∀ u v, (A ^ k) u v ≤ η) (u v : ρ) : (A ^ t) u v ≤ η := by
  induction t, hkt using Nat.le_induction generalizing u with
  | base => exact h u v
  | succ t _ ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (h0 u w)).trans_eq ?_
    rw [← sum_mul, hrow, one_mul]

end Step

/-! ## Limits -/

lemma tendsto_one_sub_pow {L k : ℕ → ℕ} {c : ℝ} (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hk : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 c)) :
    Tendsto (fun n => (1 - 1 / (L n : ℝ)) ^ (k n)) atTop (𝓝 (Real.exp (-c))) := by
  have h1 := (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp hL
  have h2 := (Real.continuous_exp.tendsto _).comp (hk.mul h1)
  rw [mul_neg_one] at h2
  refine h2.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 1] with n hn
  have h0 : (0 : ℝ) < L n := by linarith
  have hz : 0 < 1 - 1 / (L n : ℝ) := by
    rw [sub_pos, div_lt_one h0]; exact hn
  simp only [Function.comp_apply]
  rw [show (1 : ℝ) + -1 / (L n : ℝ) = 1 - 1 / (L n : ℝ) by ring, ← mul_assoc,
    div_mul_cancel₀ _ h0.ne', Real.exp_nat_mul, Real.exp_log hz]

lemma tendsto_up_lo {L : ℕ → ℕ} {e δ τ : ℕ → ℝ} (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 0))
    (hτ0 : ∀ n, 0 ≤ τ n) (heτ : Tendsto (fun n => e n / τ n) atTop (𝓝 0)) :
    Tendsto (fun n => massUp (L n) (1 - 1 / (L n : ℝ)) (e n) (δ n) (τ n)) atTop (𝓝 theta) ∧
    Tendsto (fun n => massLo (L n) (1 - 1 / (L n : ℝ)) (e n) (δ n) (τ n)) atTop (𝓝 theta) := by
  have hinv : Tendsto (fun n => 1 / (L n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hL
  have hpos : ∀ᶠ n in atTop, (1 : ℝ) ≤ L n := hL.eventually_ge_atTop 1
  -- the four exponents
  have k1 : Tendsto (fun n => (((L n - 1 : ℕ)) : ℝ) / L n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hpos] with n hn
    have h1 : 1 ≤ L n := by exact_mod_cast hn
    have h0 : (L n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub h1, Nat.cast_one, sub_div, div_self h0]
  have k4 : Tendsto (fun n => (((2 * L n : ℕ)) : ℝ) / L n) atTop (𝓝 2) := by
    refine (tendsto_const_nhds (x := (2 : ℝ))).congr' ?_
    filter_upwards [hpos] with n hn
    have h0 : (L n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have k2 : Tendsto (fun n => (((⌈(2 + τ n) * (L n : ℝ)⌉₊ + 1 : ℕ)) : ℝ) / L n) atTop (𝓝 2) := by
    have lo : Tendsto (fun n => 2 + τ n) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hτ
    have hi : Tendsto (fun n => 2 + τ n + 2 * (1 / (L n : ℝ))) atTop (𝓝 2) := by
      simpa using lo.add (hinv.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [hpos] with n hn
      have h0 : (0 : ℝ) < L n := by linarith
      rw [le_div_iff₀ h0]; push_cast
      linarith [Nat.le_ceil ((2 + τ n) * (L n : ℝ))]
    · filter_upwards [hpos] with n hn
      have h0 : (0 : ℝ) < L n := by linarith
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ (2 + τ n) * (L n : ℝ) from
        mul_nonneg (by linarith [hτ0 n]) h0.le)
      rw [div_le_iff₀ h0]; push_cast
      have e1 : (2 + τ n + 2 * (1 / (L n : ℝ))) * L n = (2 + τ n) * L n + 2 := by field_simp
      rw [e1]; linarith
  have k3 : Tendsto (fun n => (((L n + ⌈τ n * (L n : ℝ)⌉₊ : ℕ)) : ℝ) / L n) atTop (𝓝 1) := by
    have lo : Tendsto (fun n => 1 + τ n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hτ
    have hi : Tendsto (fun n => 1 + τ n + 1 / (L n : ℝ)) atTop (𝓝 1) := by
      simpa using lo.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [hpos] with n hn
      have h0 : (0 : ℝ) < L n := by linarith
      rw [le_div_iff₀ h0]; push_cast
      linarith [Nat.le_ceil (τ n * (L n : ℝ))]
    · filter_upwards [hpos] with n hn
      have h0 : (0 : ℝ) < L n := by linarith
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ τ n * (L n : ℝ) from mul_nonneg (hτ0 n) h0.le)
      rw [div_le_iff₀ h0]; push_cast
      have e1 : (1 + τ n + 1 / (L n : ℝ)) * L n = L n + τ n * L n + 1 := by field_simp
      rw [e1]; linarith
  have p1 := tendsto_one_sub_pow hL k1
  have p2 := tendsto_one_sub_pow hL k2
  have p3 := tendsto_one_sub_pow hL k3
  have p4 := tendsto_one_sub_pow hL k4
  have h3e : Tendsto (fun n => 3 * e n / τ n) atTop (𝓝 0) := by
    have := heτ.const_mul 3
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  constructor
  · have := (he.const_add 1).mul (((hδ.const_add 1).mul (p1.sub p2)).add h3e)
    have e1 : (1 + 0) * ((1 + 0) * (Real.exp (-1) - Real.exp (-2)) + 0) = theta := by
      unfold theta; ring
    rw [e1] at this
    exact this
  · have hz : Tendsto (fun n => 1 - 1 / (L n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hex := (Real.continuous_exp.tendsto _).comp he.neg
    have := (hex.mul hz).mul (((((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).sub (he.const_mul 3)).mul
      (p3.sub p4)).sub h3e)
    have e1 : Real.exp (-0) * 1 * ((1 - 0 - 3 * 0) * (Real.exp (-1) - Real.exp (-2)) - 0) = theta := by
      unfold theta; rw [neg_zero, Real.exp_zero]; ring
    rw [e1] at this
    exact this

/-! ## Monotonicity in the error parameter -/

lemma massUp_mono {L : ℕ} {z e E δ τ : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hL : 1 ≤ L) (he : 0 ≤ e)
    (heE : e ≤ E) (hδ : 0 ≤ δ) (hτ : 0 < τ) : massUp L z e δ τ ≤ massUp L z E δ τ := by
  have h1 : z ^ (⌈(2 + τ) * (L : ℝ)⌉₊ + 1) ≤ z ^ (L - 1) := by
    refine pow_le_pow_of_le_one hz0 hz1 ?_
    have h2 : (L : ℝ) ≤ (2 + τ) * L := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
    have h3 : L ≤ ⌈(2 + τ) * (L : ℝ)⌉₊ := by exact_mod_cast h2.trans (Nat.le_ceil _)
    omega
  have h4 : 0 ≤ (1 + δ) * (z ^ (L - 1) - z ^ (⌈(2 + τ) * (L : ℝ)⌉₊ + 1)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold massUp
  refine mul_le_mul (by linarith) (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hτ.le))
    (add_nonneg h4 (div_nonneg (by linarith) hτ.le)) (by linarith)

lemma massLo_anti {L : ℕ} {z e E δ τ : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (heE : e ≤ E) (hτ : 0 < τ)
    (hτL : τ * (L : ℝ) ≤ L)
    (hpos : 0 ≤ (1 - δ - 3 * E) * (z ^ (L + ⌈τ * (L : ℝ)⌉₊) - z ^ (2 * L)) - 3 * E / τ) :
    massLo L z E δ τ ≤ massLo L z e δ τ := by
  have h1 : z ^ (2 * L) ≤ z ^ (L + ⌈τ * (L : ℝ)⌉₊) := by
    refine pow_le_pow_of_le_one hz0 hz1 ?_
    have : ⌈τ * (L : ℝ)⌉₊ ≤ L := Nat.ceil_le.2 hτL
    omega
  unfold massLo
  refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hz0)
    (sub_le_sub (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      (div_le_div_of_nonneg_right (by linarith) hτ.le)) hpos
    (mul_nonneg (Real.exp_pos _).le hz0)

end Realization.Couplings
