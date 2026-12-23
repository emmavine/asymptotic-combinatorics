module

public import OneFactorizations.ClusterExpansion.Analytic

@[expose] public section

/-!
# The zero-free disc

The polynomial of all matchings has a holomorphic logarithm on a large disc, hence `ZeroFree`.
-/

namespace OneFactorizations.ClusterExpansion

open Finset Matrix Equiv Filter Metric OneFactorizations.Common
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ}

/-! ## The matching polynomial as a moment -/

/-- The weighted sum of the matchings of `U`. -/
def mh (W : Fin N → Fin N → ℂ) (U : Finset (Fin N)) : ℂ :=
  ∑ σ ∈ mOn U, ∏ v ∈ U.filter (fun v => v < σ v), W v (σ v)

/-- The indicator exponent vector. -/
def ind (U : Finset (Fin N)) : Fin N → ℕ := fun a => if a ∈ U then 1 else 0

lemma mh_edge (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) {U : Finset (Fin N)}
    {c d : Fin N} (hcd : c ≠ d) (hc : c ∈ U) (hd : d ∈ U) :
    ∑ σ ∈ (mOn U).filter (fun σ => σ c = d), ∏ v ∈ U.filter (fun v => v < σ v), W v (σ v) =
      W c d * mh W (U \ {c, d}) := by
  unfold mh
  rw [mul_sum]
  refine sum_bij' (fun σ _ => swap c d * σ) (fun τ _ => swap c d * τ) (fun σ hσ => ?_)
    (fun τ hτ => ?_) (fun σ _ => swap_mul_self_mul c d σ) (fun τ _ => swap_mul_self_mul c d τ)
    (fun σ hσ => ?_)
  · rw [mem_filter] at hσ
    exact swap_mul_mem hσ.1 hcd hc hσ.2
  · rw [mem_filter]
    exact swap_mul_mem' hcd hc hd hτ
  · rw [mem_filter] at hσ
    obtain ⟨hσ, hσc⟩ := hσ
    set τ := swap c d * σ with hτ
    have hτm : τ ∈ mOn (U \ {c, d}) := swap_mul_mem hσ hcd hc hσc
    have hσd : σ d = c := (mOn_eq_iff hσ).1 hσc
    have hστ : σ = swap c d * τ := (swap_mul_self_mul c d σ).symm
    have hfix : ∀ v, v ≠ c → v ≠ d → σ v = τ v := by
      intro v h1 h2
      rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne]
      · intro h
        exact h2 (by rw [← (mem_mOn.1 hσ).1 v, h, hσc])
      · intro h
        exact h1 (by rw [← (mem_mOn.1 hσ).1 v, h, hσd])
    set m := min c d with hm
    have hmU : m ∈ U := by
      rcases min_choice c d with h | h <;> rw [hm, h] <;> assumption
    have hmlt : m < σ m ∧ W m (σ m) = W c d := by
      rcases lt_or_gt_of_ne hcd with h | h
      · rw [hm, min_eq_left h.le, hσc]; exact ⟨h, rfl⟩
      · rw [hm, min_eq_right h.le, hσd]; exact ⟨h, hW _ _⟩
    have hset : U.filter (fun v => v < σ v) =
        insert m ((U \ {c, d}).filter fun v => v < τ v) := by
      ext v
      rw [mem_insert, mem_filter, mem_filter, Finset.mem_sdiff, mem_insert, mem_singleton]
      by_cases hv : v = c ∨ v = d
      · have hiff : (v ∈ U ∧ v < σ v) ↔ v = m := by
          constructor
          · rintro ⟨-, h⟩
            rcases hv with rfl | rfl
            · rw [hσc] at h; rw [hm, min_eq_left h.le]
            · rw [hσd] at h; rw [hm, min_eq_right h.le]
          · rintro rfl
            exact ⟨hmU, hmlt.1⟩
        rw [hiff]
        exact ⟨Or.inl, fun h => h.elim id fun h => absurd hv h.1.2⟩
      · rw [not_or] at hv
        rw [hfix v hv.1 hv.2]
        have hvm : v ≠ m := by
          rcases min_choice c d with h | h <;> rw [hm, h]
          exacts [hv.1, hv.2]
        simp [hv.1, hv.2, hvm]
    have hmnot : m ∉ (U \ {c, d}).filter fun v => v < τ v := by
      rw [mem_filter, Finset.mem_sdiff, mem_insert, mem_singleton]
      rintro ⟨⟨-, h⟩, -⟩
      exact h (min_choice c d)
    rw [hset, prod_insert hmnot, hmlt.2]
    congr 1
    refine prod_congr rfl fun v hv => ?_
    rw [mem_filter, Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at hv
    rw [hfix v hv.1.2.1 hv.1.2.2]

lemma haf_ind (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) (U : Finset (Fin N)) :
    haf W (ind U) = mh W U := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · have : ind (∅ : Finset (Fin N)) = 0 := by funext a; simp [ind]
      rw [this, haf_zero, mh, mOn_empty, sum_singleton, filter_empty, prod_empty]
    have h1 : ind U = ind (U.erase c) + e1 c := by
      funext a
      by_cases ha : a = c
      · subst ha; simp [ind, hc]
      · simp [ind, e1, ha, Pi.single_eq_of_ne ha]
    have h2 : mh W U = ∑ d ∈ U.erase c, W c d * mh W (U \ {c, d}) := by
      have h3 : ∀ σ ∈ mOn U, σ c ∈ U.erase c := fun σ hσ =>
        mem_erase.2 ⟨((mem_mOn.1 hσ).2 c).2 hc, mOn_apply_mem hσ hc⟩
      unfold mh
      rw [← sum_fiberwise_of_maps_to h3]
      refine sum_congr rfl fun d hd => ?_
      rw [mem_erase] at hd
      exact mh_edge W hW hd.1.symm hc hd.2
    rw [h2, h1, haf_wick W hW]
    symm
    refine sum_subset_zero_on_sdiff (subset_univ _) (fun d hd => ?_) fun d hd => ?_
    · have : d ∉ U.erase c := (Finset.mem_sdiff.1 hd).2
      simp [ind, this]
    · have hdc := ne_of_mem_erase hd
      have hdU := mem_of_mem_erase hd
      have e2 : ind (U.erase c) d = 1 := by simp [ind, hd]
      have e3 : ind (U.erase c) - e1 d = ind (U \ {c, d}) := by
        funext a
        by_cases had : a = d
        · subst had; simp [ind, e1, hdc, hdU]
        · by_cases hac : a = c
          · subst hac; simp [ind, e1, Pi.single_eq_of_ne had]
          · simp [ind, e1, hac, had, Pi.single_eq_of_ne had]
      have h4 : U \ {c, d} ⊂ U :=
        (ssubset_iff_of_subset sdiff_subset).2 ⟨c, hc, by simp⟩
      rw [e2, e3, ih _ h4, Nat.cast_one, mul_one]

lemma E_one (W : Fin N → Fin N → ℂ) :
    E W (fun _ => one) = ∑ U : Finset (Fin N), haf W (ind U) := by
  have hinj : Set.InjOn (ind (N := N)) (univ : Finset (Finset (Fin N))) := by
    intro U _ V _ h
    ext a
    have := congrFun h a
    unfold ind at this
    split_ifs at this <;> simp_all
  unfold E
  rw [tsum_eq_sum (s := univ.image (ind (N := N))), sum_image hinj]
  · refine sum_congr rfl fun U _ => ?_
    rw [prod_eq_one, one_mul]
    intro a _
    unfold ind one
    split_ifs <;> first | rfl | omega
  · intro n hn
    have : ∃ a, ¬n a ≤ 1 := by
      by_contra h
      push Not at h
      apply hn
      refine mem_image.2 ⟨univ.filter fun a => n a = 1, mem_univ _, ?_⟩
      funext a
      have := h a
      unfold ind
      simp only [mem_filter, mem_univ, true_and]
      split_ifs <;> omega
    obtain ⟨a, ha⟩ := this
    rw [prod_eq_zero (mem_univ a) (if_neg ha), zero_mul]

/-! ## The holomorphic logarithm, for one matrix -/

theorem core (B : Matrix (Fin N) (Fin N) ℂ) (hsym : Bᵀ = B) (hrow0 : ∀ d, ∑ c, B c d = 0)
    (hrow : ∀ a, ∑ b, ‖B a b‖ ≤ 2) (β0 : ℝ) (hB : ‖B‖ ≤ β0) (R w ρ L : ℝ) (K : ℕ)
    (hR : 1 ≤ 2 * R) (hw : w = R * β0) (hw0 : 0 < w) (hw1 : w ≤ 1 / 2)
    (hρ : ρ = Real.sqrt (6 * w)) (hρ1 : ρ ≤ 1 / 16) (hLρ : 256 * L * ρ ≤ 1)
    (hL : (∑ i ∈ range K, (2 * R) ^ (i + 1)) + Real.sqrt N * w ^ K * (2 * w) ≤ L) :
    ∃ f : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ f z) ∧
      ∀ z ∈ ball (0 : ℂ) R, E (fun a b => z * B a b) (fun _ : Fin N => one) = Complex.exp (f z) ∧
        ‖f z‖ ≤ N * (w + 384 * ρ ^ 3) := by
  have hR0 : 0 < R := by linarith
  have hβ0 : 0 ≤ β0 := (norm_nonneg _).trans hB
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.2 (by linarith)
  set δ := 2 * w with hδd
  have hδ : 0 < δ := by positivity
  have hρδ : Real.sqrt (Real.exp 1 * δ) ≤ ρ := by
    rw [hρ]
    refine Real.sqrt_le_sqrt ?_
    have := Real.exp_one_lt_d9
    rw [hδd]
    nlinarith
  set U := ball (0 : ℂ) R with hU
  have hUo : IsOpen U := isOpen_ball
  set Ω : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => z • B with hΩ
  set T : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => Ring.inverse (1 + z • B) * B with hT
  set Γ : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => z • T z with hΓ
  have hΩn : ∀ z ∈ U, ‖Ω z‖ ≤ w := fun z hz => by
    rw [hΩ, hw, norm_smul]
    exact mul_le_mul (mem_ball_zero_iff.1 hz).le hB (norm_nonneg _) hR0.le
  have hunit : ∀ z ∈ U, IsUnit (1 + z • B) := fun z hz => by
    have h : ‖-(Ω z)‖ < 1 := by rw [norm_neg]; linarith [hΩn z hz]
    have := isUnit_one_sub_of_norm_lt_one h
    rwa [sub_neg_eq_add] at this
  have hTeq : ∀ z ∈ U, (1 + z • B) * T z = B := fun z hz => by
    rw [hT]; exact Ring.mul_inverse_cancel_left _ _ (hunit z hz)
  have hΓeq : ∀ z ∈ U, (1 + z • B) * Γ z = z • B := fun z hz => by
    rw [hΓ]
    simp only [Matrix.mul_smul]
    rw [hTeq z hz]
  have hTn : ∀ z ∈ U, ‖T z‖ ≤ 2 * β0 := fun z hz => by
    have h1 : T z = B - Ω z * T z := by
      have := hTeq z hz
      rw [add_mul, one_mul] at this
      exact eq_sub_of_add_eq this
    have h2 : ‖T z‖ ≤ β0 + w * ‖T z‖ := by
      conv_lhs => rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add hB
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hΩn z hz) (norm_nonneg _))))
    have h3 := mul_le_mul_of_nonneg_right hw1 (norm_nonneg (T z))
    linarith
  have hΓn : ∀ z ∈ U, ‖Γ z‖ ≤ δ := fun z hz => by
    rw [hΓ, norm_smul, hδd, hw]
    have h := mul_le_mul (mem_ball_zero_iff.1 hz).le (hTn z hz) (norm_nonneg _) hR0.le
    linarith
  have hΓsym : ∀ z ∈ U, (Γ z)ᵀ = Γ z := fun z hz => by
    have h1 := hΓeq z hz
    have h2 : (Γ z)ᵀ * (1 + z • B) = z • B := by
      have hs : (z • B)ᵀ = z • B := by rw [Matrix.transpose_smul, hsym]
      have hs1 : (1 + z • B)ᵀ = 1 + z • B := by
        rw [Matrix.transpose_add, Matrix.transpose_one, hs]
      calc (Γ z)ᵀ * (1 + z • B) = (Γ z)ᵀ * (1 + z • B)ᵀ := by rw [hs1]
        _ = ((1 + z • B) * Γ z)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = z • B := by rw [h1, hs]
    have h3 : (1 + z • B) * (z • B) = (z • B) * (1 + z • B) := by
      rw [add_mul, mul_add, one_mul, mul_one]
    have h4 : Γ z * (1 + z • B) = z • B := by
      apply (hunit z hz).mul_left_cancel
      rw [← mul_assoc, h1, h3]
    exact (hunit z hz).mul_right_cancel (h2.trans h4.symm)
  -- extended by symmetrisation outside the disc
  set G : ℂ → Fin N → Fin N → ℂ := fun z a b => (Γ z a b + Γ z b a) / 2 with hG
  have hGsym : ∀ z a b, G z a b = G z b a := fun z a b => by simp only [hG, add_comm]
  have hGΓ : ∀ z ∈ U, G z = fun a b => Γ z a b := fun z hz => by
    funext a b
    have : Γ z b a = Γ z a b := congrFun (congrFun (hΓsym z hz) a) b
    simp only [hG, this, add_self_div_two]
  have hΓdiff : ∀ a b, DifferentiableOn ℂ (fun z => Γ z a b) U := by
    intro a b z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hA : DifferentiableAt ℂ (fun z : ℂ => 1 + z • B) z :=
      (differentiableAt_id.smul_const B).const_add 1
    have hinv : DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 + z • B)) z := by
      have hi : DifferentiableAt ℂ Ring.inverse (1 + z • B) :=
        differentiableAt_inverse (𝕜 := ℂ) (hunit z hz)
      exact DifferentiableAt.comp (f := fun z : ℂ => 1 + z • B) z hi hA
    have h : DifferentiableAt ℂ Γ z := differentiableAt_id.smul (hinv.mul_const B)
    exact ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.differentiableAt).comp z h
  have hGdiff : ∀ a b, DifferentiableOn ℂ (fun z => G z a b) U := fun a b =>
    ((hΓdiff a b).add (hΓdiff b a)).div_const 2
  have hGbd : ∀ z ∈ U, Bd (G z) δ := fun z hz => by
    rw [hGΓ z hz]; exact bd_of_norm _ (hΓn z hz)
  -- absolute row sums
  have hGrow : ∀ z ∈ U, ∀ c, ∑ d, ‖G z c d‖ ≤ L := by
    intro z hz c
    rw [hGΓ z hz]
    have hz' := (mem_ball_zero_iff.1 hz).le
    have hΩrow : ∀ a, ∑ b, ‖Ω z a b‖ ≤ 2 * R := fun a => by
      simp only [hΩ, Matrix.smul_apply, smul_eq_mul, norm_mul, ← mul_sum]
      rw [mul_comm 2 R]
      exact mul_le_mul hz' (hrow a) (sum_nonneg fun _ _ => norm_nonneg _) hR0.le
    have hΩrow' : ∀ a, ∑ b, ‖(-Ω z) a b‖ ≤ 2 * R := fun a => by
      simpa only [Matrix.neg_apply, norm_neg] using hΩrow a
    have hfix : Γ z = Ω z + (-Ω z) * Γ z := by
      have := hΓeq z hz
      rw [add_mul, one_mul] at this
      rw [neg_mul, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq this
    have hex := expand (Ω z) (Γ z) hfix K
    have hentry : ∀ d, ‖Γ z c d‖ ≤ (∑ i ∈ range K, ‖((-Ω z) ^ i * Ω z) c d‖) +
        ‖((-Ω z) ^ K * Γ z) c d‖ := by
      intro d
      conv_lhs => rw [hex]
      rw [Matrix.add_apply, Matrix.sum_apply]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    refine (sum_le_sum fun d _ => hentry d).trans (le_trans ?_ hL)
    rw [sum_add_distrib, sum_comm]
    refine add_le_add (sum_le_sum fun i _ =>
      row_pow _ _ (by positivity) hΩrow' hΩrow i c) ?_
    refine (row_le_norm _ c).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h1 : ‖(-Ω z) ^ K * Γ z‖ ≤ ‖(-Ω z) ^ K‖ * ‖Γ z‖ := norm_mul_le _ _
    have h2 : ‖(-Ω z) ^ K‖ ≤ w ^ K := by
      rcases Nat.eq_zero_or_pos K with h0 | h0
      · subst h0
        rw [pow_zero, pow_zero]
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN
          have : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
          rw [this, norm_zero]; exact zero_le_one
        · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
          exact norm_one.le
      · refine (norm_pow_le' _ h0).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ K)
        rw [norm_neg]; exact hΩn z hz
    exact h1.trans (mul_le_mul h2 (hΓn z hz) (norm_nonneg _) (pow_nonneg hw0.le _))
  -- the data of the cluster estimate
  have hL0 : 256 * L * ρ ≤ 1 := hLρ
  set S : ∀ z ∈ U, Setup N := fun z hz => mkSetup (G z) (hGsym z) δ ρ L (hGbd z hz) hδ hρδ hρ0
    hρ1 (hGrow z hz) hL0 with hS
  have hadm : Adm ρ us := (mkSetup (N := N) (G 0) (hGsym 0) δ ρ L
    (hGbd 0 (mem_ball_self hR0)) hδ hρδ hρ0 hρ1 (hGrow 0 (mem_ball_self hR0)) hL0).adm_u
  set X : Finset (Fin N) → ℂ → ℂ := fun V z => Xi (G z) us V with hX
  have hXne : ∀ z ∈ U, ∀ V, X V z ≠ 0 := fun z hz V => (S z hz).Xi_ne_zero V
  have hXr : ∀ z ∈ U, ∀ V : Finset (Fin N), ∀ a ∈ V,
      ‖X V z - X (V.erase a) z‖ ≤ 256 * ρ ^ 3 * ‖X (V.erase a) z‖ :=
    fun z hz V a ha => (S z hz).Xi_ratio V a ha
  have hXd : ∀ V : Finset (Fin N), DifferentiableOn ℂ (X V) U := by
    intro V
    refine series_diff G hGsym hUo hGdiff hδ hGbd hρδ _ fun a => ?_
    unfold phi
    split_ifs
    exacts [hadm, Adm_single _ _]
  -- the determinant factor
  have hg : Adm2 ρ gs := adm2_of_bound gs_bound hρ0.le (by linarith)
  have hg' : Adm2 (2 * ρ) gs := adm2_of_bound gs_bound (by positivity) (by linarith)
  have hen : Adm2 ρ en := adm2_of_bound en_bound hρ0.le (by linarith)
  set Bf : Fin N → Fin N → ℂ := fun a b => B a b with hBf
  have hBsym : ∀ a b, B a b = B b a := fun a b => congrFun (congrFun hsym b) a
  set W : ℂ → Fin N → Fin N → ℂ := fun z a b => z * B a b with hW
  have hWsym : ∀ z a b, W z a b = W z b a := fun z a b => by simp only [hW, hBsym a b]
  have hWbd : ∀ z ∈ U, Bd (W z) δ := fun z hz =>
    bd_of_norm (Ω z) ((hΩn z hz).trans (by linarith))
  set D : ℂ → ℂ := fun z => mom (W z) gs 0 with hD
  set F : (Fin N → ℕ) → ℂ → ℂ := fun p z => (∏ a, gs (p a)) * haf (W z) p with hF
  have hDF : D = fun z => ∑' p, F p z := by
    funext z; simp only [hD, mom, zero_add, hF]
  have hWdiff : ∀ a b, DifferentiableOn ℂ (fun z => W z a b) U := fun a b =>
    (differentiable_id.mul_const (B a b)).differentiableOn
  have hFd : ∀ p, DifferentiableOn ℂ (F p) U := fun p =>
    (haf_diff W hWsym hWdiff p).const_mul _
  set u : (Fin N → ℕ) → ℝ := fun p => ∏ a, ‖gs (p a)‖ * beta ρ (p a) with hu
  have hadmg : Adm ρ gs := (mkSetup (N := N) (G 0) (hGsym 0) δ ρ L
    (hGbd 0 (mem_ball_self hR0)) hδ hρδ hρ0 hρ1 (hGrow 0 (mem_ball_self hR0)) hL0).adm_of_two hg
  have hus : Summable u := summable_weights hρ0.le fun _ => hadmg
  have hFle : ∀ p, ∀ z ∈ U, ‖F p z‖ ≤ u p := fun p z hz =>
    norm_term_le hδ (hWbd z hz) hρδ (fun _ => gs) p
  have hDd : DifferentiableOn ℂ D U := by
    rw [hDF]; exact Complex.differentiableOn_tsum_of_summable_norm hus hFd hUo hFle
  have hD0 : D 0 = 1 := by
    rw [hDF]
    dsimp only
    rw [tsum_eq_single 0]
    · simp [hF, haf_zero, gs]
    · intro p hp
      have h : haf (W 0) p = 0 := by
        rw [show W 0 = fun a b => 0 * Bf a b from rfl, haf_smul]
        rcases Nat.eq_zero_or_pos (sz p / 2) with h0 | h0
        · have h1 : sz p ≠ 0 := fun h => hp (funext fun a => by
            have := (sum_eq_zero_iff.1 h) a (mem_univ a); exact this)
          have h2 : sz p % 2 ≠ 0 := by omega
          rw [haf, if_neg h2, mul_zero]
        · rw [zero_pow h0.ne', zero_mul]
      simp [hF, h]
  -- the logarithmic derivative of `D`
  set τ : ℂ → ℂ := fun z => -(∑ c, T z c c) / 2 with hτ
  have hTdiff : ∀ a b, DifferentiableOn ℂ (fun z => T z a b) U := by
    intro a b z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hA : DifferentiableAt ℂ (fun z : ℂ => 1 + z • B) z :=
      (differentiableAt_id.smul_const B).const_add 1
    have hinv : DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 + z • B)) z := by
      have hi : DifferentiableAt ℂ Ring.inverse (1 + z • B) :=
        differentiableAt_inverse (𝕜 := ℂ) (hunit z hz)
      exact DifferentiableAt.comp (f := fun z : ℂ => 1 + z • B) z hi hA
    have h : DifferentiableAt ℂ T z := hinv.mul_const B
    exact ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.differentiableAt).comp z h
  have hτd : DifferentiableOn ℂ τ U :=
    ((DifferentiableOn.fun_sum fun c _ => hTdiff c c).neg).div_const 2
  have hDz : ∀ z ∈ U, z * deriv D z = z * (τ z * D z) := by
    intro z hz
    have hder := (Complex.hasSum_deriv_of_summable_norm hus hFd hUo hFle hz).mul_left z
    rw [← hDF] at hder
    have hterm : ∀ p, z * deriv (F p) z = ∑ c, (1 / 2 : ℂ) * ((∏ a, gs (p a)) * p c *
        haf (W z) p) := by
      intro p
      have e : F p = fun z => (∏ a, gs (p a)) * haf Bf p * z ^ (sz p / 2) := by
        funext y
        have e0 : haf (W y) p = y ^ (sz p / 2) * haf Bf p := haf_smul Bf y p
        simp only [hF]
        rw [e0]
        ring
      have e2 : haf (W z) p = z ^ (sz p / 2) * haf Bf p := haf_smul Bf z p
      have e3 : ∑ c, (1 / 2 : ℂ) * ((∏ a, gs (p a)) * p c * haf (W z) p) =
          (sz p : ℂ) / 2 * ((∏ a, gs (p a)) * haf (W z) p) := by
        unfold sz
        rw [Nat.cast_sum, sum_div, sum_mul]
        exact sum_congr rfl fun c _ => by ring
      rw [e3, e, ((hasDerivAt_pow (sz p / 2) z).const_mul _).deriv, e2]
      by_cases hpar : sz p % 2 = 0
      · obtain ⟨r, hr⟩ : ∃ r, sz p = 2 * r := ⟨sz p / 2, by omega⟩
        have h1 : sz p / 2 = r := by omega
        rw [h1, hr]
        push_cast
        rcases r with _ | r
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; ring
      · have : haf Bf p = 0 := by rw [haf, if_neg hpar]
        simp [this]
    have hsc : ∀ c : Fin N, Summable fun p : Fin N → ℕ => (∏ a, gs (p a)) * p c * haf (W z) p := by
      intro c
      refine Summable.of_norm_bounded (summable_weights2 hρ0.le fun _ : Fin N => hg) fun p => ?_
      have h5 : (p c : ℝ) ≤ ∏ a, (2 : ℝ) ^ p a := by
        have h6 : (p c : ℝ) ≤ 2 ^ p c := by exact_mod_cast (Nat.lt_two_pow_self).le
        refine h6.trans ?_
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ one_le_two
          (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ c))
      have h9 : 0 ≤ ∏ a, ‖gs (p a)‖ := prod_nonneg fun a _ => norm_nonneg _
      rw [norm_mul, norm_mul, norm_prod, Complex.norm_natCast, prod_mul_distrib,
        prod_mul_distrib]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 h9) (haf_bound hδ (hWbd z hz) hρδ p)
        (norm_nonneg _) (mul_nonneg h9 (prod_nonneg fun a _ => by positivity))).trans_eq ?_
      ring
    have hL1 : ∀ c : Fin N, ∑' p : Fin N → ℕ, (∏ a, gs (p a)) * p c * haf (W z) p =
        -(G z c c * D z) := by
      intro c
      have h1 := sum_gs_shift (W z) (e1 c) c
      have h2 : ∀ p : Fin N → ℕ, e1 c + p - e1 c = p := fun p => by
        funext a; simp
      simp only [h2] at h1
      rw [h1]
      have h3 : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, W z c d * (v d - y d)) →
          ∀ c, y c = ∑ d, G z c d * v d := by
        intro y v h c
        have h4 : (1 + z • B) *ᵥ y = (z • B) *ᵥ v := by
          funext a
          rw [add_mulVec, one_mulVec, Pi.add_apply]
          have h5 : ((z • B) *ᵥ v) a - ((z • B) *ᵥ y) a = y a := by
            conv_rhs => rw [h a]
            simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, hW, ← sum_sub_distrib]
            exact sum_congr rfl fun d _ => by ring
          linear_combination -h5
        have h6 : y = Γ z *ᵥ v := by
          have h7 : (1 + z • B) *ᵥ y = (1 + z • B) *ᵥ (Γ z *ᵥ v) := by
            rw [h4, mulVec_mulVec, hΓeq z hz]
          obtain ⟨q, hq⟩ := hunit z hz
          have h8 := congrArg (fun t => (↑q⁻¹ : Matrix (Fin N) (Fin N) ℂ) *ᵥ t) h7
          simp only [mulVec_mulVec, ← mul_assoc] at h8 ⊢
          rw [← hq] at h8
          simpa only [Units.inv_mul, one_mul, one_mulVec] using h8
        rw [hGΓ z hz]
        exact congrFun h6 c
      rw [mom_gauss (hWsym z) (hGsym z) hδ (hWbd z hz) hρδ hρ0 hg hg' h3]
      have h9 : haf (G z) (e1 c + e1 c) = G z c c := by
        rw [haf_wick _ (hGsym z), sum_eq_single c]
        · simp [haf_zero]
        · intro d _ hd
          simp [Pi.single_eq_of_ne hd]
        · simp
      rw [h9]
      simp only [hD]
      ring
    have hsum : HasSum (fun p => z * deriv (F p) z)
        (∑ c, (1 / 2 : ℂ) * -(G z c c * D z)) := by
      simp only [hterm]
      refine hasSum_sum fun c _ => ?_
      rw [← hL1 c]
      exact ((hsc c).hasSum).mul_left _
    rw [hder.unique hsum]
    have h10 : ∀ c, G z c c = z * T z c c := fun c => by
      rw [hGΓ z hz]; simp [hΓ]
    simp only [h10, hτ]
    rw [neg_div, neg_mul, mul_neg, sum_div, sum_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by ring
  have hDeriv : ∀ z ∈ U, deriv D z = τ z * D z := by
    have hc1 : ContinuousOn (deriv D) U := (hDd.deriv hUo).continuousOn
    have hc2 : ContinuousOn (fun z => τ z * D z) U := (hτd.mul hDd).continuousOn
    have hne : ∀ z ∈ U, z ≠ 0 → deriv D z = τ z * D z := fun z hz h0 =>
      mul_left_cancel₀ h0 (hDz z hz)
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    swap
    · exact hne z hz h0
    have hU0 : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds hz
    have t1 := (hc1.continuousAt hU0).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have t2 := (hc2.continuousAt hU0).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [nhdsWithin_le_nhds hU0, self_mem_nhdsWithin] with y hy hy0
    exact hne y hy hy0
  obtain ⟨g, hgd⟩ := hτd.isExactOn_ball
  set k : ℂ → ℂ := fun z => g z - g 0 with hk
  have hkd : ∀ z ∈ U, HasDerivAt k (τ z) z := fun z hz => (hgd z hz).sub_const _
  have h0U : (0 : ℂ) ∈ U := mem_ball_self hR0
  have hDk : ∀ z ∈ U, D z = Complex.exp (k z) := by
    intro z hz
    set h : ℂ → ℂ := fun z => D z * Complex.exp (-k z) with hh
    have hhd : ∀ y ∈ U, HasDerivAt h 0 y := by
      intro y hy
      have h1 : HasDerivAt D (τ y * D y) y := by
        rw [← hDeriv y hy]
        exact (hDd.differentiableAt (hUo.mem_nhds hy)).hasDerivAt
      refine (h1.mul (hkd y hy).neg.cexp).congr_deriv ?_
      rw [Pi.neg_apply]; ring
    have h2 : h z = h 0 := hUo.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun y hy => (hhd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hhd y hy).deriv) hz h0U
    have h3 : h 0 = 1 := by simp [hh, hD0, hk]
    rw [h3, hh] at h2
    have h4 := congrArg (· * Complex.exp (k z)) h2
    simpa only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
      one_mul] using h4
  have hkn : ∀ z ∈ U, ‖k z‖ ≤ N * w := by
    intro z hz
    have hτn : ∀ y ∈ U, ‖τ y‖ ≤ N * β0 := by
      intro y hy
      have h1 : ∀ c, ‖T y c c‖ ≤ 2 * β0 := fun c => by
        refine le_trans ?_ (hTn y hy)
        have h3 := Matrix.l2_opNorm_mulVec (T y) (WithLp.toLp 2 (Pi.single c 1))
        have h4 : ‖(WithLp.toLp 2 (Pi.single c (1 : ℂ)) : EuclideanSpace ℂ (Fin N))‖ = 1 := by
          rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
        rw [h4, mul_one] at h3
        refine le_trans ?_ h3
        refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ c)
        simp [mulVec_single]
      rw [hτ, norm_div, norm_neg, Complex.norm_two, div_le_iff₀ two_pos]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ => h1 c).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h5 := (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hkd y hy).hasDerivWithinAt) hτn h0U hz
    have h6 : k 0 = 0 := by simp [hk]
    rw [h6, sub_zero, sub_zero] at h5
    refine h5.trans ?_
    rw [hw, mul_assoc, mul_comm R]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hβ0)
      (Nat.cast_nonneg _)
  -- the logarithm of `Ξ`, one site at a time
  set V : ℕ → Finset (Fin N) := fun i => univ.filter fun a => a.val < i with hV
  set ℓ : ℕ → ℂ → ℂ := fun i z => Complex.log (X (V (i + 1)) z / X (V i) z) with hℓ
  have hratio : ∀ z ∈ U, ∀ i ∈ range N,
      ‖X (V (i + 1)) z / X (V i) z - 1‖ ≤ 256 * ρ ^ 3 := by
    intro z hz i hi
    rw [mem_range] at hi
    have hmem : (⟨i, hi⟩ : Fin N) ∈ V (i + 1) := by simp [hV]
    have he : (V (i + 1)).erase ⟨i, hi⟩ = V i := by
      ext a
      simp only [hV, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
      omega
    have h := hXr z hz _ _ hmem
    rw [he] at h
    have h0 := hXne z hz (V i)
    rw [div_sub_one h0, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
    exact h
  have hsmall : 256 * ρ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hρ0.le hρ1 3
    norm_num at this
    linarith
  have hprod : ∀ z ∈ U, ∀ m, m ≤ N → Complex.exp (∑ i ∈ range m, ℓ i z) = X (V m) z := by
    intro z hz m
    induction m with
    | zero =>
      intro _
      have : V 0 = ∅ := by simp [hV]
      rw [sum_range_zero, Complex.exp_zero, this]
      simp only [hX, Xi, E]
      rw [tsum_eq_single 0]
      · simp [phi, haf_zero]
      · intro n hn
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
        have : phi us ∅ 0 a (n a) = 0 := by
          simp only [phi, notMem_empty, if_false]
          exact Pi.single_eq_of_ne ha _
        rw [prod_eq_zero (mem_univ a) this, zero_mul]
    | succ m ih =>
      intro hm
      rw [sum_range_succ, Complex.exp_add, ih (by omega), hℓ]
      dsimp only
      rw [Complex.exp_log (div_ne_zero (hXne z hz _) (hXne z hz _)),
        mul_div_cancel₀ _ (hXne z hz _)]
  refine ⟨fun z => k z + ∑ i ∈ range N, ℓ i z, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · refine (hkd z hz).differentiableAt.add (DifferentiableAt.fun_sum fun i hi => ?_)
    have hd : ∀ W, DifferentiableAt ℂ (X W) z := fun W => (hXd W).differentiableAt (hUo.mem_nhds hz)
    refine ((hd _).div (hd _) (hXne z hz _)).clog ?_
    have h := Complex.mem_slitPlane_of_norm_lt_one
      (z := X (V (i + 1)) z / X (V i) z - 1) (lt_of_le_of_lt (hratio z hz i hi)
        (lt_of_le_of_lt hsmall (by norm_num)))
    rwa [add_sub_cancel] at h
  · have hVN : V N = univ := by
      ext a; simp [hV]
    rw [Complex.exp_add, ← hDk z hz, hprod z hz N le_rfl, hVN]
    have hone : Adm2 ρ one := adm2_one _
    have husA : Adm2 ρ us := (S z hz).u_sum
    have h1 : E (W z) (fun _ => one) = E (W z) (fun _ => conv one en) := by
      rw [E_conv hδ (hWbd z hz) hρδ one en hone hen]
      refine tsum_congr fun n => ?_
      rw [mom_en (hWsym z) (fun d => ?_) hδ (hWbd z hz) hρδ hen]
      simp only [hW, ← mul_sum, hrow0, mul_zero]
    have h2 : E (W z) (fun _ => conv us gs) = D z * E (G z) (fun _ => us) := by
      rw [E_conv hδ (hWbd z hz) hρδ us gs husA hg]
      unfold E
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have h3 : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, W z c d * (v d - y d)) →
          ∀ c, y c = ∑ d, G z c d * v d := by
        intro y v h c
        have h4 : (1 + z • B) *ᵥ y = (z • B) *ᵥ v := by
          funext a
          rw [add_mulVec, one_mulVec, Pi.add_apply]
          have h5 : ((z • B) *ᵥ v) a - ((z • B) *ᵥ y) a = y a := by
            conv_rhs => rw [h a]
            simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, hW, ← sum_sub_distrib]
            exact sum_congr rfl fun d _ => by ring
          linear_combination -h5
        have h6 : y = Γ z *ᵥ v := by
          have h7 : (1 + z • B) *ᵥ y = (1 + z • B) *ᵥ (Γ z *ᵥ v) := by
            rw [h4, mulVec_mulVec, hΓeq z hz]
          obtain ⟨q, hq⟩ := hunit z hz
          have h8 := congrArg (fun t => (↑q⁻¹ : Matrix (Fin N) (Fin N) ℂ) *ᵥ t) h7
          simp only [mulVec_mulVec, ← mul_assoc] at h8 ⊢
          rw [← hq] at h8
          simpa only [Units.inv_mul, one_mul, one_mulVec] using h8
        rw [hGΓ z hz]
        exact congrFun h6 c
      rw [mom_gauss (hWsym z) (hGsym z) hδ (hWbd z hz) hρδ hρ0 hg hg' h3]
      simp only [hD]
      ring
    have h9 : X univ z = E (G z) (fun _ => us) := by
      simp only [hX, Xi]
      congr 1
      funext a
      simp [phi]
    rw [h9, ← h2, conv_us_gs, ← h1]
  · have h1 : ∀ i ∈ range N, ‖ℓ i z‖ ≤ 384 * ρ ^ 3 := by
      intro i hi
      have h := hratio z hz i hi
      have h2 := Complex.norm_log_one_add_half_le_self (h.trans hsmall)
      rw [add_sub_cancel] at h2
      refine h2.trans ?_
      linarith
    refine (norm_add_le _ _).trans ?_
    have h3 := (norm_sum_le (range N) fun i => ℓ i z).trans (sum_le_sum h1)
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    refine (add_le_add (hkn z hz) h3).trans_eq ?_
    ring

/-! ## Application to the regular graphs -/

/-- `B = Y / N` as a complex matrix. -/
def Bmat (G : SimpleGraph (Fin N)) (p : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun u v => ((Ymat G p u v / N : ℝ) : ℂ)

lemma Ymat_symm (G : SimpleGraph (Fin N)) (p : ℝ) (u v : Fin N) : Ymat G p u v = Ymat G p v u := by
  simp only [Ymat, G.adj_comm u v, eq_comm]

lemma aeval_rookPoly (G : SimpleGraph (Fin N)) (p : ℝ) (z : ℂ) :
    Polynomial.aeval z (rookPoly G p) = E (fun a b => z * Bmat G p a b) (fun _ => one) := by
  have hsym : ∀ a b, z * Bmat G p a b = z * Bmat G p b a := fun a b => by
    simp only [Bmat, of_apply, Ymat_symm G p a b]
  rw [E_one]
  unfold rookPoly rookTerm
  rw [map_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [haf_ind _ hsym, mh, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun v _ => ?_
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, mul_comm]
  rfl

lemma Ymat_row {n j : ℕ} (hj : 0 < j) (hjd : j ≤ dg n) (G : SimpleGraph (Fin (2 * n)))
    (hG : G ∈ regs (2 * n) j) (u : Fin (2 * n)) :
    ∑ v, Ymat G (pdens n j) u v = 0 ∧
      ∑ v, |Ymat G (pdens n j) u v| ≤ 2 * ((2 * n : ℕ) : ℝ) := by
  have hdg : 0 < dg n := lt_of_lt_of_le hj hjd
  have hdeg : (univ.filter (G.Adj u)).card = j := (mem_filter.1 hG).2 u
  set p := pdens n j with hp
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hd0 : (0 : ℝ) < dg n := by exact_mod_cast hdg
  have hpinv : p⁻¹ = dg n / j := by rw [hp, pdens, inv_div]
  have hp1 : 1 ≤ p⁻¹ := by
    rw [hpinv, one_le_div hj0]
    exact_mod_cast hjd
  have hsplit : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ v, f (Ymat G p u v) =
      j * f (p⁻¹ - 1) + (dg n - j) * f (-1) := by
    intro f f0
    have hu : f (Ymat G p u u) = 0 := by simp [Ymat, f0]
    rw [← sum_erase_add _ _ (mem_univ u), hu, add_zero,
      ← sum_filter_add_sum_filter_not (univ.erase u) (G.Adj u)]
    have e1' : (univ.erase u).filter (G.Adj u) = univ.filter (G.Adj u) := by
      ext v
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
    have hcard : ((univ.erase u).filter fun v => ¬G.Adj u v).card = dg n - j := by
      have h := card_filter_add_card_filter_not (s := univ.erase u) (G.Adj u)
      rw [e1', hdeg, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at h
      unfold dg at hjd ⊢
      omega
    have h1 : ∑ v ∈ (univ.erase u).filter (G.Adj u), f (Ymat G p u v) = j * f (p⁻¹ - 1) := by
      rw [e1', sum_congr rfl (g := fun _ => f (p⁻¹ - 1)), sum_const, hdeg, nsmul_eq_mul]
      intro v hv
      have hv' := (mem_filter.1 hv).2
      simp [Ymat, G.ne_of_adj hv', hv']
    have h2 : ∑ v ∈ (univ.erase u).filter (fun v => ¬G.Adj u v), f (Ymat G p u v) =
        (dg n - j) * f (-1) := by
      rw [sum_congr rfl (g := fun _ => f (-1)), sum_const, hcard, nsmul_eq_mul,
        Nat.cast_sub hjd]
      intro v hv
      rw [mem_filter, mem_erase] at hv
      simp [Ymat, hv.1.1.symm, hv.2]
    rw [h1, h2]
  have hjp : (j : ℝ) * p⁻¹ = dg n := by rw [hpinv]; field_simp
  constructor
  · rw [hsplit (fun x => x) rfl]
    linear_combination hjp
  · have hsp := hsplit (fun x => |x|) abs_zero
    rw [hsp, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p⁻¹ - 1), abs_neg, abs_one]
    have h1 : (dg n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show dg n ≤ 2 * n by unfold dg; omega)
    have h2 : (j : ℝ) * (p⁻¹ - 1) = dg n - j := by linear_combination hjp
    rw [h2, mul_one]
    linarith

lemma norm_Bmat {n j : ℕ} (G : SimpleGraph (Fin (2 * n))) (h : NormBound n j G) :
    ‖Bmat G (pdens n j)‖ ≤ (j : ℝ) ^ (-(1 / 3 : ℝ)) := by
  set c := (j : ℝ) ^ (-(1 / 3 : ℝ)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
  have key : ∑ u, ‖(Bmat G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 ≤ c ^ 2 * ∑ u, ‖x.ofLp u‖ ^ 2 := by
    have h1 : ∀ u, ‖(Bmat G (pdens n j) *ᵥ x.ofLp) u‖ ^ 2 =
        (∑ v, Ymat G (pdens n j) u v / (2 * n : ℕ) * (x.ofLp v).re) ^ 2 +
        (∑ v, Ymat G (pdens n j) u v / (2 * n : ℕ) * (x.ofLp v).im) ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      simp only [mulVec, dotProduct, Bmat, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : ∀ u, ‖x.ofLp u‖ ^ 2 = (x.ofLp u).re ^ 2 + (x.ofLp u).im ^ 2 := by
      intro u
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    simp only [h1, h2, sum_add_distrib, mul_add]
    exact add_le_add (h fun v => (x.ofLp v).re) (h fun v => (x.ofLp v).im)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) key)).trans_eq ?_
  · exact sum_congr rfl fun u _ => by rw [ofLp_toEuclideanCLM]
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0]

/-- The polynomial of all matchings has a small holomorphic logarithm on a large disc. -/
theorem rookDisc : RookDisc := by
  set η : ℝ := 1 / 20000 with hη
  refine ⟨η, by norm_num [hη], fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 500 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = K * 4 ^ K := ⟨_, rfl⟩
  -- the conditions, for large `x = j`
  have hpow : ∀ a : ℝ, a < 0 → ∀ c : ℝ, ∀ t > (0 : ℝ),
      ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ t := by
    intro a ha c t ht
    have h := (tendsto_rpow_neg_atTop (y := -a) (by linarith)).const_mul c
    rw [neg_neg, mul_zero] at h
    exact h.eventually_le_const ht
  have hbig : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      2 * x ^ (η - 1 / 3) ≤ 1 / 2 ∧
      Real.sqrt 12 * x ^ ((η - 1 / 3) / 2) ≤ 1 / 16 ∧
      256 * Real.sqrt 12 * x ^ (1 / 20 + (η - 1 / 3) / 2) ≤ 1 ∧
      C + 1 ≤ x ^ (1 / 40 : ℝ) ∧
      2 ^ 602 * x ^ (100 + (η - 1 / 3) * 501) ≤ 1 ∧
      2 * x ^ (η - 1 / 3) + 384 * Real.sqrt 12 ^ 3 * x ^ ((η - 1 / 3) / 2 * 3) ≤ ε := by
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hpow (η - 1 / 3) (by norm_num [hη]) 2 (1 / 2) (by norm_num),
      hpow ((η - 1 / 3) / 2) (by norm_num [hη]) (Real.sqrt 12) (1 / 16) (by norm_num),
      hpow (1 / 20 + (η - 1 / 3) / 2) (by norm_num [hη]) (256 * Real.sqrt 12) 1 one_pos,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_ge_atTop (C + 1),
      hpow (100 + (η - 1 / 3) * 501) (by norm_num [hη]) (2 ^ 602) 1 one_pos,
      hpow (η - 1 / 3) (by norm_num [hη]) 2 (ε / 2) hε2,
      hpow ((η - 1 / 3) / 2 * 3) (by norm_num [hη]) (384 * Real.sqrt 12 ^ 3) (ε / 2) hε2]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, by linarith⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hbig
  have hb : ∀ᶠ n in atTop, x0 ≤ (bsize n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_bsize).eventually_ge_atTop x0
  filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0 j hj hjd G hG hNB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx0 (j : ℝ) (hn.trans (by exact_mod_cast hj))
  set x : ℝ := (j : ℝ) with hx
  have hx0' : 0 < x := lt_of_lt_of_le one_pos h1
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := hx0'
    exact_mod_cast this
  have hN0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  -- the size of `N` in terms of `j`
  have hNx : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ 2 ^ 100 * x ^ (100 : ℕ) := by
    have h8 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * x := by
      have h9 := Nat.lt_floor_add_one (((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200))
      have h10 : (bsize n : ℝ) ≤ x := by rw [hx]; exact_mod_cast hj
      have h11 : ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := h9
      linarith
    have h12 := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) h8 200
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le] at h12
    norm_num only at h12
    rw [Real.rpow_one] at h12
    rw [Real.sqrt_le_left (by positivity)]
    refine h12.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  set R : ℝ := 2 * x ^ η with hR
  set β0 : ℝ := x ^ (-(1 / 3 : ℝ)) with hβ
  set w : ℝ := 2 * x ^ (η - 1 / 3) with hw
  have hxη : 1 ≤ x ^ η := Real.one_le_rpow h1 (by norm_num [hη])
  have hwR : w = R * β0 := by
    rw [hw, hR, hβ, mul_assoc, ← Real.rpow_add hx0', ← sub_eq_add_neg]
  have hw0 : 0 < w := by rw [hw]; exact mul_pos two_pos (Real.rpow_pos_of_pos hx0' _)
  set ρ : ℝ := Real.sqrt (6 * w) with hρ
  have hρx : ρ = Real.sqrt 12 * x ^ ((η - 1 / 3) / 2) := by
    have e : 6 * w = 12 * x ^ (η - 1 / 3) := by rw [hw]; ring
    rw [hρ, e, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ (η - 1 / 3)),
      ← Real.rpow_mul hx0'.le, mul_one_div]
  set L : ℝ := x ^ (1 / 20 : ℝ) with hL
  have hLρ : 256 * L * ρ ≤ 1 := by
    have e : 256 * L * ρ = 256 * Real.sqrt 12 * x ^ (1 / 20 + (η - 1 / 3) / 2) := by
      rw [hL, hρx, Real.rpow_add hx0']; ring
    rw [e]; exact h4
  have hrowL : (∑ i ∈ range K, (2 * R) ^ (i + 1)) + Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ L := by
    have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
    have hs1 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ C * x ^ (1 / 40 : ℝ) := by
      have h9 : ∑ i ∈ range K, (2 * R) ^ (i + 1) ≤ K * (2 * R) ^ K := by
        refine (sum_le_sum fun i hi => pow_le_pow_right₀ h2R (mem_range.1 hi)).trans_eq ?_
        rw [sum_const, card_range, nsmul_eq_mul]
      have h10 : (x ^ η) ^ K = x ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0'.le]
        congr 1
        rw [hη, hK]; norm_num
      have h11 : (2 * R) ^ K = 4 ^ K * x ^ (1 / 40 : ℝ) := by
        rw [hR, ← mul_assoc, mul_pow, h10, show (2 : ℝ) * 2 = 4 by norm_num]
      refine h9.trans_eq ?_
      rw [h11, hC, mul_assoc]
    have hs2 : Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ 1 := by
      have h9 : Real.sqrt ((2 * n : ℕ) : ℝ) * w ^ K * (2 * w) ≤ 2 ^ 100 * x ^ (100 : ℕ) * w ^ K * (2 * w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNx (pow_nonneg hw0.le _))
          (by positivity)
      have h10 : x ^ (100 : ℕ) * (x ^ (η - 1 / 3)) ^ 501 = x ^ (100 + (η - 1 / 3) * 501) := by
        rw [← Real.rpow_natCast x 100, ← Real.rpow_natCast (x ^ (η - 1 / 3)) 501,
          ← Real.rpow_mul hx0'.le, ← Real.rpow_add hx0']
        norm_num only
      have h11 : 2 ^ 100 * x ^ (100 : ℕ) * w ^ K * (2 * w) =
          2 ^ 100 * 2 * 2 ^ 501 * (x ^ (100 : ℕ) * (x ^ (η - 1 / 3)) ^ 501) := by
        have e : w ^ K * (2 * w) = 2 * w ^ 501 := by
          rw [show (501 : ℕ) = K + 1 by omega, pow_succ w K]; ring
        have e' : w ^ 501 = 2 ^ 501 * (x ^ (η - 1 / 3)) ^ 501 := by rw [hw, mul_pow]
        rw [mul_assoc (2 ^ 100 * x ^ (100 : ℕ)), e, e']
        ring
      have h12 : (2 : ℝ) ^ 100 * 2 * 2 ^ 501 = 2 ^ 602 := by
        rw [show (602 : ℕ) = 100 + 1 + 501 from rfl, pow_add, pow_add, pow_one]
      refine h9.trans ?_
      rw [h11, h10, h12]
      exact h6
    have h17 : C * x ^ (1 / 40 : ℝ) + 1 ≤ L := by
      have h18 : 1 ≤ x ^ (1 / 40 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      have h19 : L = x ^ (1 / 40 : ℝ) * x ^ (1 / 40 : ℝ) := by
        rw [hL, ← Real.rpow_add hx0']; norm_num
      have h20 := mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h18)
      rw [h19]
      linarith
    linarith
  have hρ1 : ρ ≤ 1 / 16 := hρx ▸ h3
  -- the matrix
  set p := pdens n j with hp
  have hrows := Ymat_row hj0 hjd G hG
  have hBsym : (Bmat G p)ᵀ = Bmat G p := by
    ext a b
    simp only [transpose_apply, Bmat, of_apply, Ymat_symm G p a b]
  have hrow0 : ∀ d, ∑ c, Bmat G p c d = 0 := fun d => by
    simp only [Bmat, of_apply, Ymat_symm G p _ d]
    rw [← Complex.ofReal_sum, ← sum_div, (hrows d).1, zero_div, Complex.ofReal_zero]
  have hrow : ∀ a, ∑ b, ‖Bmat G p a b‖ ≤ 2 := fun a => by
    simp only [Bmat, of_apply, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      ← sum_div]
    rw [div_le_iff₀ hN0]
    exact (hrows a).2
  have h2R : 1 ≤ 2 * R := by rw [hR]; linarith
  obtain ⟨f, hf, hR'⟩ := core (Bmat G p) hBsym hrow0 hrow β0 (norm_Bmat G hNB) R w ρ L K h2R hwR
    hw0 h2 hρ hρ1 hLρ hrowL
  have hin : ∀ z : ℂ, ‖z‖ ≤ x ^ η → z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff, hR]
    linarith
  refine ⟨f, fun z hz => hf z (hin z hz), fun z hz => ?_⟩
  obtain ⟨e, hb'⟩ := hR' z (hin z hz)
  refine ⟨(aeval_rookPoly G p z).trans e, hb'.trans ?_⟩
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h7) (Nat.cast_nonneg _)
  have e3 : ρ ^ 3 = Real.sqrt 12 ^ 3 * x ^ ((η - 1 / 3) / 2 * 3) := by
    rw [hρx, mul_pow, ← Real.rpow_natCast (x ^ ((η - 1 / 3) / 2)) 3, ← Real.rpow_mul hx0'.le]
    norm_num only
  rw [e3, hw]
  ring

/-- The zero-free statement. -/
theorem stepZeroFree : StepZeroFree := stepZeroFree_of_rook rookDisc

end

end OneFactorizations.ClusterExpansion

