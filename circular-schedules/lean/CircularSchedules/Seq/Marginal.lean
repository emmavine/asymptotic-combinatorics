module

public import CircularSchedules.Seq.Tuples

/-! # Proof of `SeqMarginal` -/

@[expose] public section

namespace CircularSchedules.Seq
open Finset Equiv Schedules Sequential Filter
open scoped Classical Topology

noncomputable section

variable {N n : ℕ}

lemma available_eq {l : ℕ} (σ : Fin l → Perm (Fin N)) (i : Fin l) :
    available σ i = (nxt fun j : Fin i => σ (Fin.castLE i.2.le j)).card := by
  unfold available nxt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg card (filter_congr fun a _ => and_congr_right fun _ => ?_)
  constructor
  · intro h j v; exact h _ (by exact j.2) v
  · intro h j hj v; exact h ⟨j, hj⟩ v

lemma sched_pre {l : ℕ} {σ : Fin l → Perm (Fin N)} (h : IsSchedule σ) (i : Fin l) :
    IsSchedule fun j : Fin i => σ (Fin.castLE i.2.le j) :=
  ⟨fun j => h.1 _, fun j j' hj => h.2 _ _ fun q => hj (Fin.castLE_injective _ q)⟩

/-- Reordering the rounds. -/
lemma card_reindex {K r : ℕ} (t : Fin K ↪ Fin (K + r)) (τ : Fin K → Perm (Fin N)) :
    ((tuples N (K + r)).filter fun σ => ∀ i, σ (t i) = τ i).card =
      ((tuples N (K + r)).filter fun σ => ∀ i : Fin K, σ (Fin.castAdd r i) = τ i).card := by
  obtain ⟨g, hg⟩ : ∃ g : Perm (Fin (K + r)), ∀ i : Fin K, g (Fin.castAdd r i) = t i := by
    let f : Fin (K + r) → Fin (K + r) := fun x => if h : (x : ℕ) < K then t ⟨x, h⟩ else x
    have inj : Set.InjOn f (univ.image (Fin.castAdd r) : Finset (Fin (K + r))) := by
      intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      simp only [f, Fin.val_castAdd, a.2, b.2, dif_pos] at hxy
      have q : a = b := Fin.ext (congrArg Fin.val (t.injective hxy))
      rw [q]
    obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (α := Fin (K + r)) (t := (univ : Finset (Fin (K + r))))
      (by rw [card_univ]) (subset_univ _) inj
    refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun i => ?_⟩
    have := hg (Fin.castAdd r i) (mem_image_of_mem _ (mem_univ i))
    simp only [f, Fin.val_castAdd, i.2, dif_pos] at this
    simpa using this
  have sch : ∀ (g : Perm (Fin (K + r))) (σ : Fin (K + r) → Perm (Fin N)), IsSchedule σ → IsSchedule (σ ∘ g) := fun g σ h =>
    ⟨fun i => h.1 _, fun i j hij => h.2 _ _ fun q => hij (g.injective q)⟩
  refine card_bij (fun σ _ => σ ∘ g) (fun σ hσ => ?_) (fun σ _ σ' _ e => ?_) fun σ hσ => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, sch g σ (mem_filter.1 h1).2⟩, fun i => by
      change σ (g _) = _; rw [hg]; exact h2 i⟩
  · exact funext fun x => by have := congrFun e (g.symm x); simpa using this
  · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    refine ⟨σ ∘ g.symm, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, sch g.symm σ (mem_filter.1 h1).2⟩, fun i => ?_⟩, ?_⟩
    · change σ (g.symm _) = _; rw [← hg, Equiv.symm_apply_apply]; exact h2 i
    · funext x; simp

lemma zz_pos (hl : 1000000 ≤ N) (hn : N = 2 * n) {t : ℕ} (ht : t + 3 ≤ N) : 0 < zz N t := by
  refine mul_pos ?_ (prod_pos fun s hs => gg_pos (by have := mem_range.1 hs; omega))
  have : (nxt (N := N) (m := 0) Fin.elim0).Nonempty := by
    rw [nxt_eq (sched_zero _)]
    refine pm_nonempty (d := 0) (by rw [card_univ, Fintype.card_fin]; exact ⟨n, by omega⟩) (fun a _ => ?_)
      (by rw [card_univ, Fintype.card_fin]; omega)
    refine Nat.le_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ h => h.2 ?_))
    exact (host_adj (sched_zero _)).2 ⟨h.1.symm, fun i => i.elim0⟩
  exact_mod_cast card_pos.2 this

/-- The law of `K` given rounds, for a given size. -/
lemma marginal_bound (hn : N = 2 * n) (hl : 1000000 ≤ N) {K r : ℕ} (hs : 1000 * (K + r + 1) ≤ N)
    (x1 : xx N (K + r) ≤ 1 / 2) (t : Fin K ↪ Fin (K + r)) (τ : Fin K → Perm (Fin N)) :
    (∑ σ : Fin (K + r) → Perm (Fin N), if ∀ i, σ (t i) = τ i then seqLaw N (K + r) σ else 0) ≤
      Real.exp (4 * xx N (K + r) * ((K + r : ℕ) : ℝ) ^ 2) * if IsSchedule τ then ((tuples N K).card : ℝ)⁻¹ else 0 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set X := xx N (K + r) with hX
  have x0 : 0 ≤ X := by rw [hX]; unfold xx; positivity
  by_cases hτ : IsSchedule τ
  swap
  · rw [if_neg hτ, mul_zero]
    refine le_of_eq (sum_eq_zero fun σ _ => ?_)
    split_ifs with h
    · unfold seqLaw
      rw [if_neg fun hσ => hτ ⟨fun i => h i ▸ hσ.1 _, fun i j hij => by
        rw [← h i, ← h j]; exact hσ.2 _ _ fun q => hij (t.injective q)⟩]
    · rfl
  rw [if_pos hτ]
  have zp : ∀ i < (K + r), 0 < zz N i := fun i hi => zz_pos hl hn (by omega)
  have a0 : 0 < (1 - X) ^ (K + r) := pow_pos (by linarith) _
  have b0 : 0 < (1 + X) ^ (K + r) := pow_pos (by linarith) _
  have law : ∀ σ : Fin (K + r) → Perm (Fin N), IsSchedule σ → seqLaw N (K + r) σ ≤ ∏ i ∈ range (K + r), (zz N i * (1 - X) ^ (K + r))⁻¹ := by
    intro σ hσ
    unfold seqLaw
    rw [if_pos hσ, ← Fin.prod_univ_eq_prod_range (fun i => (zz N i * (1 - X) ^ (K + r))⁻¹)]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [available_eq]
    refine inv_anti₀ (mul_pos (zp i i.2) a0) ?_
    refine le_trans ?_ (nxt_card hn hl hs (by linarith) i i.2.le _ (sched_pre hσ i)).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) i.2.le) (zp i i.2).le
  have cnt := ext_count hn hl hs (by linarith) τ r le_rfl
  have cK : ((tuples N K).card : ℝ) ≤ ∏ i ∈ range K, (zz N i * (1 + X) ^ (K + r)) := by
    have h1 := ext_count hn hl hs (by linarith : xx N (K + r) ≤ 1) (K := 0) Fin.elim0 K (by omega)
    have h2 : ((tuples N (0 + K)).filter fun σ => ∀ i : Fin 0, σ (Fin.castAdd K i) = Fin.elim0 i).card = (tuples N K).card := by
      rw [filter_true_of_mem fun σ _ i => i.elim0]
      exact congrArg (fun k => (tuples N k).card) (Nat.zero_add K)
    rw [h2] at h1
    simpa only [Nat.zero_add] using h1
  have tpos : (0 : ℝ) < (tuples N K).card := by exact_mod_cast card_pos.2 ⟨τ, mem_filter.2 ⟨mem_univ _, hτ⟩⟩
  have L0 : 0 ≤ ∏ i ∈ range (K + r), (zz N i * (1 - X) ^ (K + r))⁻¹ :=
    prod_nonneg fun i hi => (inv_pos.2 (mul_pos (zp i (mem_range.1 hi)) a0)).le
  -- the ratio of the two error factors
  have rat : (1 + X) ^ (K + r) / (1 - X) ^ (K + r) ≤ Real.exp (4 * X * ((K + r : ℕ) : ℝ)) := by
    rw [← div_pow, show 4 * X * ((K + r : ℕ) : ℝ) = ((K + r : ℕ) : ℝ) * (4 * X) by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ (K + r)
    refine le_trans ?_ (by linarith [Real.add_one_le_exp (4 * X)] : 1 + 4 * X ≤ _)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have rat1 : 1 ≤ (1 + X) ^ (K + r) / (1 - X) ^ (K + r) := by
    rw [one_le_div a0]; exact pow_le_pow_left₀ (by linarith) (by linarith) (K + r)
  calc _ ≤ ∑ σ : Fin (K + r) → Perm (Fin N), if σ ∈ (tuples N (K + r)).filter (fun σ => ∀ i, σ (t i) = τ i) then
          ∏ i ∈ range (K + r), (zz N i * (1 - X) ^ (K + r))⁻¹ else 0 := sum_le_sum fun σ _ => by
        by_cases h1 : IsSchedule σ
        · by_cases h2 : ∀ i, σ (t i) = τ i
          · have m : σ ∈ (tuples N (K + r)).filter (fun σ => ∀ i, σ (t i) = τ i) :=
              mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
            rw [if_pos h2, if_pos m]; exact law σ h1
          · rw [if_neg h2, if_neg fun q => h2 (mem_filter.1 q).2]
        · have : seqLaw N (K + r) σ = 0 := by unfold seqLaw; rw [if_neg h1]
          rw [this, ite_self]; split_ifs
          exacts [L0, le_rfl]
    _ = ((tuples N (K + r)).filter fun σ => ∀ i, σ (t i) = τ i).card * ∏ i ∈ range (K + r), (zz N i * (1 - X) ^ (K + r))⁻¹ := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ (∏ i ∈ range r, (zz N (K + i) * (1 + X) ^ (K + r))) * ∏ i ∈ range (K + r), (zz N i * (1 - X) ^ (K + r))⁻¹ := by
        rw [card_reindex t τ]; exact mul_le_mul_of_nonneg_right cnt L0
    _ = (∏ i ∈ range K, (zz N i * (1 + X) ^ (K + r))⁻¹) * (((1 + X) ^ (K + r) / (1 - X) ^ (K + r)) ^ (K + r)) := by
        have e1 : ∏ i ∈ range (K + r), (zz N i * (1 - X) ^ (K + r))⁻¹ =
            (∏ i ∈ range (K + r), (zz N i * (1 + X) ^ (K + r))⁻¹) * ((1 + X) ^ (K + r) / (1 - X) ^ (K + r)) ^ (K + r) := by
          have c : ((1 + X) ^ (K + r) / (1 - X) ^ (K + r)) ^ (K + r) = ∏ _i ∈ range (K + r), ((1 + X) ^ (K + r) / (1 - X) ^ (K + r)) := by
            rw [prod_const, card_range]
          rw [c, ← prod_mul_distrib]
          exact prod_congr rfl fun i hi => by
            have := (zp i (mem_range.1 hi)).ne'
            field_simp
        rw [e1, prod_range_add]
        have e2 : (∏ i ∈ range r, (zz N (K + i) * (1 + X) ^ (K + r))) * ∏ i ∈ range r, (zz N (K + i) * (1 + X) ^ (K + r))⁻¹ = 1 := by
          rw [← prod_mul_distrib]
          exact prod_eq_one fun i hi => mul_inv_cancel₀ (mul_pos (zp _ (by have := mem_range.1 hi; omega)) b0).ne'
        calc _ = (∏ i ∈ range K, (zz N i * (1 + X) ^ (K + r))⁻¹) * ((∏ i ∈ range r, (zz N (K + i) * (1 + X) ^ (K + r))) *
              ∏ i ∈ range r, (zz N (K + i) * (1 + X) ^ (K + r))⁻¹) * ((1 + X) ^ (K + r) / (1 - X) ^ (K + r)) ^ (K + r) := by ring
          _ = _ := by rw [e2, mul_one]
    _ ≤ ((tuples N K).card : ℝ)⁻¹ * Real.exp (4 * X * ((K + r : ℕ) : ℝ)) ^ (K + r) := by
        refine mul_le_mul ?_ (pow_le_pow_left₀ (by linarith) rat (K + r)) (by positivity) (by positivity)
        rw [prod_inv_distrib]
        exact inv_anti₀ tpos cK
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm]; congr 2; ring

theorem seqMarginal : SeqMarginal := by
  intro K ε hε
  -- the numbers
  have lim : Tendsto (fun x : ℝ => 640000 * x ^ (-(0.05) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.05)).const_mul 640000
  have lim2 : Tendsto (fun x : ℝ => x ^ (-(0.35) : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have ev : ∀ᶠ x : ℝ in atTop, 640000 * x ^ (-(0.05) : ℝ) ≤ min (ε / 2) (1 / 2) ∧ x ^ (-(0.35) : ℝ) ≤ 1 / 2000 ∧ 1000000 ≤ x :=
    (lim.eventually (ge_mem_nhds (by positivity))).and
      ((lim2.eventually (ge_mem_nhds (by norm_num))).and (eventually_ge_atTop _))
  have cast : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 (cast.eventually ev)
  refine ⟨n₀, fun n hn t τ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h0 n hn
  set x : ℝ := ((2 * n : ℕ) : ℝ) with hx
  have x0 : 0 < x := by linarith
  have hK : K ≤ 2 * ss n := by simpa using Fintype.card_le_of_embedding t
  obtain ⟨r, hr⟩ : ∃ r, 2 * ss n = K + r := ⟨2 * ss n - K, by omega⟩
  have l1 : ((2 * ss n : ℕ) : ℝ) ≤ x ^ (0.65 : ℝ) := by
    have := Nat.floor_le (a := x ^ (0.65 : ℝ) / 2) (by positivity)
    have e : ((2 * ss n : ℕ) : ℝ) = 2 * ((⌊x ^ (0.65 : ℝ) / 2⌋₊ : ℕ) : ℝ) := by unfold ss; rw [Nat.cast_mul, ← hx]; norm_num
    rw [e]; linarith
  have y1 : 1 ≤ x ^ (0.65 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have l2 : ((2 * ss n : ℕ) : ℝ) + 1 ≤ 2 * x ^ (0.65 : ℝ) := by linarith
  have e65 : x ^ (0.65 : ℝ) = x * x ^ (-(0.35) : ℝ) := by
    rw [← Real.rpow_one_add' x0.le (by norm_num)]; norm_num
  have hs : 1000 * (2 * ss n + 1) ≤ 2 * n := by
    have : 1000 * (((2 * ss n : ℕ) : ℝ) + 1) ≤ x := by
      calc _ ≤ 1000 * (2 * x ^ (0.65 : ℝ)) := by linarith
        _ = 2000 * (x * x ^ (-(0.35) : ℝ)) := by rw [e65]; ring
        _ ≤ 2000 * (x * (1 / 2000)) := by gcongr
        _ = x := by ring
    rw [hx] at this; exact_mod_cast this
  have cube : x ^ (0.65 : ℝ) * x ^ (0.65 : ℝ) * x ^ (0.65 : ℝ) = x ^ 2 * x ^ (-(0.05) : ℝ) := by
    rw [← Real.rpow_add x0, ← Real.rpow_add x0, ← Real.rpow_natCast x 2, ← Real.rpow_add x0]; norm_num
  have key : 4 * xx (2 * n) (2 * ss n) * ((2 * ss n : ℕ) : ℝ) ^ 2 ≤ 640000 * x ^ (-(0.05) : ℝ) := by
    unfold xx
    rw [← hx]
    calc _ = 160000 * (((2 * ss n : ℕ) : ℝ) + 1) * ((2 * ss n : ℕ) : ℝ) ^ 2 / x ^ 2 := by ring
      _ ≤ 160000 * (2 * x ^ (0.65 : ℝ)) * (x ^ (0.65 : ℝ)) ^ 2 / x ^ 2 := by gcongr
      _ = 320000 * (x ^ (0.65 : ℝ) * x ^ (0.65 : ℝ) * x ^ (0.65 : ℝ)) / x ^ 2 := by ring
      _ = 320000 * x ^ (-(0.05) : ℝ) := by rw [cube]; field_simp
      _ ≤ _ := by have : 0 ≤ x ^ (-(0.05) : ℝ) := by positivity
                  linarith
  have xs : xx (2 * n) (2 * ss n) ≤ 1 / 2 := by
    have q : x ^ (0.65 : ℝ) ≤ x := by
      rw [e65]; exact mul_le_of_le_one_right x0.le (h2.trans (by norm_num))
    unfold xx
    rw [← hx, div_le_iff₀ (by positivity)]
    calc _ ≤ 40000 * (2 * x) := by linarith
      _ ≤ 1 / 2 * x ^ 2 := by nlinarith
  have big : 1000000 ≤ 2 * n := by rw [hx] at h3; exact_mod_cast h3
  revert t
  rw [hr] at hs xs key ⊢
  intro t
  refine (marginal_bound rfl big hs xs t τ).trans (mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> positivity))
  have k2 := key.trans h1
  have k0 : 0 ≤ 4 * xx (2 * n) (K + r) * ((K + r : ℕ) : ℝ) ^ 2 := by unfold xx; positivity
  have := Real.abs_exp_sub_one_le (x := 4 * xx (2 * n) (K + r) * ((K + r : ℕ) : ℝ) ^ 2)
    (by rw [abs_of_nonneg k0]; linarith [k2.trans (min_le_right _ _)])
  rw [abs_of_nonneg k0] at this
  linarith [(abs_le.1 this).2, k2.trans (min_le_left _ _)]

end
end CircularSchedules.Seq
