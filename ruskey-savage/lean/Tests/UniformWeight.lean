module

public import RuskeySavage.Statements.Selection
public import RuskeySavage.Basic.Asymptotics
public import RuskeySavage.Statements.ForestReserveGrid
public import RuskeySavage.Statements.FlowAndPaths

@[expose] public section

/-!
# Perfect matchings with the uniform weight satisfy the statements up to the flow theorem

For every perfect matching `M` in case (a) and `n` large, `x = 0`, `k = 0`, `𝓑 = ∅` and the uniform weight
`Y = 1/(n-1)` form a selection datum, and the law concentrated at `(∅, ∅)` satisfies (T1) to (T4) and (T6). So the
hypotheses (D1) to (D4) are not contradictory, and neither are these conclusions.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-- The uniform weight on the free edges. -/
noncomputable def unifW (M : Finset (Sym2 (V n))) : Sym2 (V n) → ℝ :=
  fun e => if e ∈ freeE M then 1 / ((n : ℝ) - 1) else 0

lemma deg_freeE_perfect {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) (v : V n) :
    deg (freeE M) v = n - 1 := by
  classical
  have hdisj : Disjoint (freeE M) M := by
    rw [Finset.disjoint_left]; intro e he; exact (mem_freeE.1 he).2
  have hall : deg (freeE M ∪ M) v = n := by
    have hcard : deg (freeE M ∪ M) v = (univ.filter fun i : Fin n => True).card := by
      unfold deg
      symm
      refine card_bij (fun i _ => s(v, fl i v)) ?_ ?_ ?_
      · intro i _
        refine mem_filter.2 ⟨?_, Sym2.mem_mk_left _ _⟩
        by_cases h : s(v, fl i v) ∈ M
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_freeE.2 ⟨edge_flip_mem i v, h⟩)
      · intro i _ i' _ h
        exact flip_inj_left (Sym2.congr_right.1 h)
      · intro e he
        obtain ⟨he, hv⟩ := mem_filter.1 he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
        have hadj : (Q n).Adj v w := by
          rcases mem_union.1 he with h | h
          · exact (mem_freeE.1 h).1
          · exact hM.1.1 _ h
        obtain ⟨i, rfl⟩ := adj_iff_flip.1 hadj
        exact ⟨i, by simp, rfl⟩
    rw [hcard]; simp
  rw [deg_union_of_disjoint hdisj, hM.2 v] at hall
  omega

lemma wdeg_unifW {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) (hn : 2 ≤ n)
    (v : V n) : wdeg (unifW M) v = 1 := by
  have h1 : wdeg (unifW M) v = 1 / ((n : ℝ) - 1) * wdeg (indic (freeE M)) v := by
    unfold wdeg unifW indic
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by split_ifs <;> simp
  have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h3 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [h1, wdeg_indic, deg_freeE_perfect hM, h2]
  field_simp

lemma wdeg_zero (v : V n) : wdeg (fun _ : Sym2 (V n) => (0 : ℝ)) v = 0 := by simp [wdeg]

lemma wsupp_zero : wsupp (fun _ : Sym2 (V n) => (0 : ℝ)) = ∅ := by
  ext e; simp [mem_wsupp]

/-- **Check**: the data (D1) to (D4) are realizable. -/
theorem drawData_perfect : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : Finset (Sym2 (V n)),
    IsPerfectMatchingOf (Q n) M → InCase M none →
      DrawData 2 M none (fun _ => 0) (fun _ => 0) (unifW M) ∅ := by
  have hq : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) - 1) ≤ qP n ^ 50 ∧
      (1 : ℝ) / ((n : ℝ) - 1) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_rpow_le (show (0 : ℝ) < (1 / 2) ^ 51 by positivity)
      (show (-1 : ℝ) < -(1 / 2000) by norm_num), eventually_ge_atTop 2,
      eventually_rpow_le (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (-1 : ℝ) < -(1 / 2) by norm_num)] with n h1 h2 h3
    have hn1 : 1 ≤ n := by omega
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
    have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have e1 : (1 : ℝ) / ((n : ℝ) - 1) ≤ 2 * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_le_iff₀ (by linarith)]
      have : 2 * (n : ℝ)⁻¹ * (n - 1) = 2 - 2 * (n : ℝ)⁻¹ := by field_simp
      rw [this]
      have : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2'
      linarith
    have e2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ)) ^ 50 ≤ qP n ^ 50 :=
      pow_le_pow_left₀ (by positivity) (by linarith [(qP_bounds hn1).2]) 50
    have e3 : ((n : ℝ) ^ (-(1 / 100000) : ℝ)) ^ 50 = (n : ℝ) ^ (-(1 / 2000) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnp.le]; norm_num
    rw [mul_pow, e3] at e2
    refine ⟨?_, by linarith⟩
    calc _ ≤ 2 * (n : ℝ) ^ (-1 : ℝ) := e1
      _ ≤ 2 * ((1 / 2) ^ 51 * (n : ℝ) ^ (-(1 / 2000) : ℝ)) := by linarith
      _ = (1 / 2) ^ 50 * (n : ℝ) ^ (-(1 / 2000) : ℝ) := by ring
      _ ≤ _ := e2
  have hδ : ∀ᶠ n : ℕ in atTop, 10 * deltaP n ≤ 1 := by
    filter_upwards [eventually_rpow_le (show (0 : ℝ) < 1 / 10 by norm_num)
      (show (-(6 / 1000) : ℝ) < 0 by norm_num)] with n h
    rw [deltaP_eq]; rw [Real.rpow_zero] at h; linarith
  obtain ⟨n₀, h₀⟩ := exists_forall_ge (hq.and (hδ.and (eventually_ge_atTop 2)))
  refine ⟨n₀, fun n hn M hM hc => ?_⟩
  obtain ⟨⟨h1, h1'⟩, h2, h3⟩ := h₀ n hn
  have hb : ∀ v, bdem M v = 1 := fun v => by unfold bdem; rw [hM.2 v]
  have hh : holes M = ∅ := by
    ext v; simp [holes, uncovered, hM.2 v]
  have hsp : specialEnds M (fun _ => 0) = ∅ := by
    classical
    ext v; simp [specialEnds]
  have hw := fun v => wdeg_unifW hM h3 v
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h3
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) - 1) := one_div_pos.2 (by linarith)
  have hmax : IsMaximalMatchingOf (Q n) M := by
    refine ⟨hM.1, fun e he hne hbad => ?_⟩
    induction e using Sym2.ind with
    | h u v =>
      have := hbad.2 u
      rw [deg_insert hne, if_pos (Sym2.mem_mk_left _ _), hM.2 u] at this
      omega
  refine
    { maximal := hmax, inCase := hc, BB_sub := empty_subset _, order := fun _ _ _ _ _ => le_rfl,
      x_weight := ⟨fun _ => le_rfl, fun _ _ => rfl⟩, x_grid := fun _ => ⟨0, by simp⟩,
      x_forest := by rw [wsupp_zero]; intro S hS hne; exact absurd (subset_empty.1 hS) hne.ne_empty,
      x_rank := fun _ _ _ => rfl, x_special := fun v hv => by rw [hsp] at hv; exact absurd hv (notMem_empty v),
      x_hole := fun v hv => by rw [hh] at hv; exact absurd hv (notMem_empty v),
      x_covered := fun v _ => by rw [wdeg_zero]; norm_num,
      x_level := fun u v h => by rw [wsupp_zero] at h; exact absurd h (notMem_empty _),
      Y_weight := ⟨fun e => by unfold unifW; split_ifs <;> [exact hpos.le; exact le_rfl],
        fun e he => if_neg he⟩,
      Y_deg := fun v => by rw [hw, hb, wdeg_zero]; norm_num,
      Y_low := fun v => by rw [hw]; exact h2, Y_high := fun v => by rw [hw]; norm_num,
      Y_floor := ?_, Y_quot := ?_, Y_quot_off := ?_, extremes := ?_ }
  · intro e he
    rw [unifW, if_pos he]
    calc (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
  · intro u v
    rw [hw, hw, mul_one, mul_one]
    unfold unifW; split_ifs
    · exact h1
    · exact pow_nonneg (qP_pos n).le _
  · intro u v _ _
    rw [hw, hw, mul_one, mul_one]
    rename_i hfree _
    rw [unifW, if_pos hfree]
    exact h1'
  · intro G hG _
    rw [wsupp_zero, subset_empty] at hG
    subst hG
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro u - ⟨-, g, hg, -⟩; exact absurd hg (notMem_empty g)
    · rintro u - ⟨-, g, hg, -⟩; exact absurd hg (notMem_empty g)
    · rintro u - ⟨-, g, hg, -⟩; exact absurd hg (notMem_empty g)
    · rintro u v - - - - ⟨-, g, hg, -⟩; exact absurd hg (notMem_empty g)
    · rintro u v - - - - ⟨-, g, hg, -⟩; exact absurd hg (notMem_empty g)

/-- Check of the boundary formula: for the degrees of a weight, `μ_r(A) = Y[A] - Y[Aᶜ]`. -/
theorem muOf_wdeg {R : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} (hY : IsWeight R Y)
    (hR : ∀ v, s(v, v) ∉ R) (A : Finset (V n)) :
    muOf (wdeg Y) A = massIn Y A - massIn Y Aᶜ := by
  classical
  have hin : ∀ A : Finset (V n), ∑ u ∈ A, ∑ v ∈ A, Y s(u, v) = 2 * massIn Y A := by
    intro A
    have h := sum_sum_mk (f := restrictTo Y A) (fun v => by
      rw [restrictTo_mk]; split_ifs
      · exact hY.off _ (hR v)
      · rfl)
    have e1 : ∑ e, restrictTo Y A e = massIn Y A := by
      unfold restrictTo massIn; rw [sum_filter]
    rw [e1] at h
    rw [← h]
    have e2 : ∀ u v, restrictTo Y A s(u, v) =
        if u ∈ A then (if v ∈ A then Y s(u, v) else 0) else 0 := by
      intro u v; rw [restrictTo_mk]; by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> simp [h1, h2]
    simp_rw [e2]
    rw [← sum_filter_add_sum_filter_not univ (fun u => u ∈ A)]
    rw [sum_eq_zero (s := univ.filter fun u => ¬ u ∈ A) (fun u hu => by
      simp [(mem_filter.1 hu).2]), add_zero]
    rw [filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun u hu => ?_
    simp only [hu, if_true]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hsplit : ∀ A : Finset (V n), ∑ u ∈ A, wdeg Y u =
      ∑ u ∈ A, ∑ v ∈ A, Y s(u, v) + ∑ u ∈ A, ∑ v ∈ Aᶜ, Y s(u, v) := by
    intro A
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => (sum_add_sum_compl A fun v => Y s(u, v)).symm
  have hcross : ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜᶜ, Y s(u, v) = ∑ u ∈ A, ∑ v ∈ Aᶜ, Y s(u, v) := by
    rw [compl_compl, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
  have h1 := hsplit A
  have h2 := hsplit Aᶜ
  rw [hcross] at h2
  rw [hin A] at h1
  rw [hin Aᶜ] at h2
  have h3 : ∑ v, wdeg Y v = ∑ u ∈ A, wdeg Y u + ∑ u ∈ Aᶜ, wdeg Y u :=
    (sum_add_sum_compl A _).symm
  unfold muOf
  linarith

/-- **Check**: for these data, the law concentrated at `(∅, ∅)` satisfies (T1), (T2), (T3), (T4) and (T6), for
all constants `c, C > 0`. -/
theorem lawT_perfect {M : Finset (Sym2 (V n))} (hn : 2 ≤ n) (hM : IsPerfectMatchingOf (Q n) M)
    {c C : ℝ} (hC : 0 < C) : LawT c C M (fun _ => 0) (fun _ => 0) (unifW M) ∅ (dirac (∅, ∅)) := by
  classical
  have hb : ∀ v, bdem M v = 1 := fun v => by unfold bdem; rw [hM.2 v]
  have hw := fun v => wdeg_unifW hM hn v
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) - 1) := one_div_pos.2 (by linarith)
  have hWt : IsWeight (freeE M) (unifW M) :=
    ⟨fun e => by unfold unifW; split_ifs <;> [exact hpos.le; exact le_rfl], fun e he => if_neg he⟩
  have hd0 : ∀ v : V n, deg (∅ : Finset (Sym2 (V n))) v = 0 := fun v => by simp [deg]
  have hdOf : dOf M ∅ = wdeg (unifW M) := by
    funext v; rw [dOf, hb, hd0, hw]; norm_num
  have hsupp : ∀ ω ∈ (dirac ((∅, ∅) : DrawState n)).supp, ω = (∅, ∅) := fun ω hω =>
    mem_singleton.1 hω
  refine ⟨⟨fun ω _ => by simp [dirac], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ω hω; rw [hsupp ω hω]; exact empty_subset _
  · intro ω hω v; rw [hsupp ω hω]; simp [hd0]
  · intro e _; rw [dirac_prob]; simp
  · intro ω hω; rw [hsupp ω hω]; exact empty_subset _
  · intro ω hω t ht; rw [hsupp ω hω] at ht; exact absurd ht (notMem_empty t)
  · intro a
    rw [dirac_expec]
    simp only [hd0, wdeg_zero, Nat.cast_zero, sub_self, mul_zero, sum_const_zero]
    exact Real.exp_le_exp.2 (mul_nonneg (by norm_num) (sum_nonneg fun v _ => sq_nonneg _))
  · intro A l
    rw [dirac_expec, hdOf, muOf_wdeg hWt (fun v h =>
      not_isDiag_of_edge (mem_freeE.1 h).1 (Sym2.mk_isDiag_iff.2 rfl)), sub_self, mul_zero]
    exact Real.exp_le_exp.2 (by positivity)
  · intro L _ _ _ y hy z hz
    have hell : ∀ e, prodEnds (ellOf M (∅ : Finset (Sym2 (V n))) (unifW M)) e = 1 := by
      intro e
      induction e using Sym2.ind with
      | h u v => rw [prodEnds_mk, ellOf, ellOf, hdOf, hw, hw]; norm_num
    rw [dirac_prob, if_neg]
    · positivity
    · simp only [inter_empty, sdiff_empty, hell, mul_one, not_lt]
      have h0 : 0 ≤ ∑ e ∈ L, y e := sum_nonneg fun e _ => (hy e).1
      have hz0 : 0 ≤ C * zetaP n := mul_nonneg hC.le (Real.rpow_nonneg (qP_pos n).le _)
      nlinarith
  · intro ω hω
    obtain rfl := hsupp ω hω
    intro u p hp
    exfalso
    -- `M` alone has no cycle
    have hac : IsAcyc (M ∪ (∅ : Finset (Sym2 (V n)))) := by
      rw [union_empty]; exact deg_le_one_isAcyc hM.1.2
    exact (isAcyc_iff_isAcyclic (fun e he => by
      rw [union_empty] at he; exact not_isDiag_of_edge (hM.1.1 e he))).1 hac p hp

/-- **Check**: there are perfect matchings in case (a). Direction `1` on the half `x₀ = 0`, direction `2` on the
other half. -/
theorem exists_perfect_inCase (n : ℕ) (hn : 3 ≤ n) :
    ∃ M : Finset (Sym2 (V n)), IsPerfectMatchingOf (Q n) M ∧ InCase M none := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  let c : V n → Fin n := fun v => if v i0 = false then i1 else i2
  have hc0 : ∀ v, c v ≠ i0 := fun v => by
    simp only [c]; split_ifs; exacts [h01.symm, h02.symm]
  have hcfl : ∀ v, c (fl (c v) v) = c v := fun v => by
    have : (fl (c v) v) i0 = v i0 := flip_apply_ne (hc0 v).symm v
    simp only [c] at this ⊢; rw [this]
  let M : Finset (Sym2 (V n)) := univ.image fun v => s(v, fl (c v) v)
  have hmem : ∀ v i, s(v, fl i v) ∈ M ↔ i = c v := by
    intro v i
    constructor
    · intro h
      obtain ⟨w, -, hw⟩ := mem_image.1 h
      rcases Sym2.eq_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at h2; exact (flip_inj_left h2).symm
      · have h3 : c v = c w := by rw [← h2]; exact hcfl w
        have h4 : fl (c w) v = w := by
          rw [← h2]; exact RuskeySavage.flip_flip _ _
        rw [h3]
        exact (flip_inj_left (v := v) (h4.trans h1)).symm
    · rintro rfl; exact mem_image_of_mem _ (mem_univ v)
  have hdeg : ∀ v, deg M v = 1 := by
    intro v
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, fl (c v) v), ?_⟩
    ext e
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨w, -, rfl⟩ := mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · rfl
      · rw [hcfl w]
        simp only [fl, RuskeySavage.flip_flip]; rw [Sym2.eq_swap]
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ v), Sym2.mem_mk_left _ _⟩
  refine ⟨M, ⟨⟨fun e he => ?_, fun v => (hdeg v).le⟩, hdeg⟩, fun i => ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.1 he
    exact edge_flip_mem _ v
  · -- at least a quarter of the vertices give a free edge of direction `i`
    obtain ⟨S, hS1, hS2, hS3⟩ : ∃ S : Finset (V n), (∀ v ∈ S, i ≠ c v) ∧ (∀ v ∈ S, v i = false) ∧
        2 ^ n ≤ 4 * S.card := by
      have hcardV : (univ : Finset (V n)).card = 2 ^ n := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      by_cases hi : i = i0
      · subst hi
        refine ⟨univ.filter fun v => v i0 = false, fun v _ => (hc0 v).symm,
          fun v hv => (mem_filter.1 hv).2, ?_⟩
        have : (univ : Finset (V n)) ⊆ (univ.filter fun v => v i0 = false) ∪
            (univ.filter fun v => v i0 = false).image (fl i0) := by
          intro v _
          by_cases hv : v i0 = false
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ v, hv⟩)
          · refine mem_union_right _ (mem_image.2 ⟨fl i0 v, mem_filter.2 ⟨mem_univ _, ?_⟩,
              RuskeySavage.flip_flip _ _⟩)
            rw [fl, flip_apply_self]; simpa using hv
        have h := (card_le_card this).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left card_image_le _))
        rw [hcardV] at h; omega
      · let b : Bool := decide (i = i1)
        have hb : ∀ v : V n, v i0 = b → i ≠ c v := by
          intro v hv
          simp only [c, hv, b]
          by_cases h : i = i1
          · simp [h, h12]
          · simp [h]
        let S := univ.filter fun v : V n => v i0 = b ∧ v i = false
        refine ⟨S, fun v hv => hb v (mem_filter.1 hv).2.1, fun v hv => (mem_filter.1 hv).2.2, ?_⟩
        have : (univ : Finset (V n)) ⊆ (S ∪ S.image (fl i0)) ∪
            (S.image (fl i) ∪ (S.image (fl i)).image (fl i0)) := by
          intro v _
          have e1 : (fl i0 v) i0 = !v i0 := flip_apply_self _ _
          have e2 : (fl i0 v) i = v i := flip_apply_ne hi v
          have e3 : ∀ w : V n, (fl i w) i = !w i := fun w => flip_apply_self _ _
          have e4 : ∀ w : V n, (fl i w) i0 = w i0 := fun w => flip_apply_ne (Ne.symm hi) w
          have hinv : ∀ (j : Fin n) (w : V n), fl j (fl j w) = w := fun j w =>
            RuskeySavage.flip_flip j w
          have hne : ∀ x y : Bool, x ≠ y → (!x) = y := by decide
          by_cases h1 : v i0 = b <;> by_cases h2 : v i = false
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ v, h1, h2⟩))
          · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨fl i v,
              mem_filter.2 ⟨mem_univ _, by rw [e4, h1], by rw [e3]; exact hne _ _ h2⟩, hinv i v⟩))
          · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨fl i0 v,
              mem_filter.2 ⟨mem_univ _, by rw [e1]; exact hne _ _ h1, by rw [e2, h2]⟩, hinv i0 v⟩))
          · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨fl i0 v,
              mem_image.2 ⟨fl i (fl i0 v), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, hinv i _⟩, hinv i0 v⟩))
            · rw [e4, e1]; exact hne _ _ h1
            · rw [e3, e2]; exact hne _ _ h2
        have h := card_le_card this
        have h1 := card_union_le (S ∪ S.image (fl i0)) (S.image (fl i) ∪ (S.image (fl i)).image (fl i0))
        have h2 := card_union_le S (S.image (fl i0))
        have h3 := card_union_le (S.image (fl i)) ((S.image (fl i)).image (fl i0))
        have h4 : (S.image (fl i0)).card ≤ S.card := card_image_le
        have h5 : (S.image (fl i)).card ≤ S.card := card_image_le
        have h6 : ((S.image (fl i)).image (fl i0)).card ≤ (S.image (fl i)).card := card_image_le
        rw [hcardV] at h; omega
    have hle : S.card ≤ freeDir M i := by
      unfold freeDir Wcount
      refine card_le_card_of_injOn (fun v => s(v, fl i v)) ?_ ?_
      · intro v hv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨⟨edge_flip_mem i v, fun h => hS1 v hv ((hmem v i).1 h)⟩, v, rfl⟩
      · intro v hv w hw h
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · have e1 := hS2 v hv
          have e2 := hS2 w hw
          rw [h1, fl, flip_apply_self, e2] at e1
          exact absurd e1 (by decide)
    have h1 : ((2 : ℕ) ^ n : ℝ) ≤ 4 * freeDir M i := by
      have : 2 ^ n ≤ 4 * freeDir M i := hS3.trans (Nat.mul_le_mul_left 4 hle)
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ freeDir M i := Nat.cast_nonneg _
    push_cast at h1
    linarith

/-! ## The reserve, the ranks, the grid and the flow, for a perfect matching -/

lemma isWeight_unif {M : Finset (Sym2 (V n))} (hn : 2 ≤ n) : IsWeight (freeE M) (unifW M) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) - 1) := one_div_pos.2 (by linarith)
  exact ⟨fun e => by unfold unifW; split_ifs <;> [exact hpos.le; exact le_rfl], fun e he => if_neg he⟩

lemma isWeight_zero {R : Finset (Sym2 (V n))} : IsWeight R (fun _ => (0 : ℝ)) :=
  ⟨fun _ => le_rfl, fun _ _ => rfl⟩

lemma maximal_perfect {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) :
    IsMaximalMatchingOf (Q n) M := by
  refine ⟨hM.1, fun e he hne hbad => ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    have := hbad.2 u
    rw [deg_insert hne, if_pos (Sym2.mem_mk_left _ _), hM.2 u] at this
    omega

lemma isAcyc_wsupp_zero : IsAcyc (wsupp fun _ : Sym2 (V n) => (0 : ℝ)) := by
  rw [wsupp_zero]; intro S hS hne; exact absurd (subset_empty.1 hS) hne.ne_empty

/-- **Check, the reserve theorem**: for `M` perfect, the uniform weight is a reserve, `P = X`, for every `n ≥ 3` and
every `ρ` in
the allowed interval. -/
theorem reserveOK_perfect {M : Finset (Sym2 (V n))} (hn : 3 ≤ n) (hM : IsPerfectMatchingOf (Q n) M)
    {ρ : ℝ} (h1 : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ ρ) (h2 : ρ ≤ 1 / 2) :
    ReserveOK M ρ (unifW M) (unifW M) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hw := fun v => wdeg_unifW hM (by omega : 2 ≤ n) v
  have hρ0 : 0 < ρ := (Real.rpow_pos_of_pos hnp _).trans_le h1
  refine ⟨isWeight_unif (by omega), isWeight_unif (by omega), fun _ => le_rfl, fun v => ?_, fun v => ?_,
    fun u v => ?_⟩
  · rw [hw]; unfold bdem; rw [hM.2 v]; norm_num
  · rw [hw]; nlinarith
  · rw [hw, hw, mul_one, mul_one]
    -- `1/(n-1) ≤ 2/n ≤ 2 n^{-1/3} ≤ 2 ρ`
    have e1 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have e2 : 1 / ((n : ℝ) - 1) ≤ 2 * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_le_iff₀ (by linarith)]
      have : 2 * (n : ℝ)⁻¹ * (n - 1) = 2 - 2 * (n : ℝ)⁻¹ := by field_simp
      rw [this]
      have : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      linarith
    unfold unifW; split_ifs
    · linarith
    · positivity

/-- **Check, the ranks**: for `M` perfect, `f = 0`, `G₀` uniform, `B = 0`, all pairs saturated and `k = 0`
satisfy `RankData`, with `c = 1` and `C = 2`. This is the conclusion of `StepRanks` and of `StepOptimum`, and
the hypothesis of `StepExtremes`. -/
theorem rankData_perfect {M : Finset (Sym2 (V n))} (hn : 2 ≤ n) (hM : IsPerfectMatchingOf (Q n) M) :
    RankData 1 2 M (fun _ => 0) (unifW M) (fun _ => 0) univ (fun _ => 0) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by linarith
  have hw := fun v => wdeg_unifW hM hn v
  have hh : holes M = ∅ := by ext v; simp [holes, uncovered, hM.2 v]
  have hτ0 := tauP_pos hn1
  have hτ1 : tauP n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  refine
    { f_weight := isWeight_zero, G_weight := isWeight_unif hn, B_weight := isWeight_zero,
      f_forest := isAcyc_wsupp_zero,
      total := fun v => by rw [wdeg_zero, hw]; unfold bdem; rw [hM.2 v]; norm_num,
      G_low := fun e he => ?_, G_high := fun e => ?_,
      r_low := fun v => by rw [wdeg_zero, hw, one_mul, add_zero]; exact pow_le_one₀ hτ0.le hτ1,
      B_quot := fun u v => by rw [wdeg_zero, wdeg_zero, hw, hw]; positivity,
      Sat_covered := fun v _ => by rw [hh]; exact notMem_empty v, Sat_pair := fun _ _ _ _ => mem_univ _,
      f_sat := fun v _ => by rw [wdeg_zero]; exact hτ0.le,
      f_hole := fun v hv => by rw [hh] at hv; exact absurd hv (notMem_empty v),
      r_sat := fun v _ => by rw [wdeg_zero, hw]; linarith,
      rank_free := fun _ _ _ _ _ => ⟨le_rfl, fun _ => rfl⟩,
      rank_pair := fun u _ _ _ _ h => absurd (mem_univ u) h,
      rank_B := fun _ _ _ _ h => absurd rfl h }
  · rw [unifW, if_pos he]
    calc (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / n := one_div_le_one_div_of_le hnp (by nlinarith)
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
  · unfold unifW; split_ifs
    · rw [div_le_div_iff₀ (by linarith) hnp]; linarith
    · positivity

/-- **Check, the grid theorem**: for `M` perfect and `f = 0`, the conclusion of `StepGrid` holds with `x = 0`, `W = Y`
and
`η = 0`, for the uniform weight `Y`. -/
theorem grid_perfect {M : Finset (Sym2 (V n))} (hn : 2 ≤ n) (hM : IsPerfectMatchingOf (Q n) M)
    {B A ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε0 : 0 < ε) (hε : ε < 1 / 10) {K : ℕ}
    (hY : ∀ e ∈ freeE M, (n : ℝ) ^ (-B) ≤ unifW M e) (S : Finset (V n)) :
    ∃ x W : Sym2 (V n) → ℝ, IsWeight (freeE M) x ∧ wsupp x ⊆ wsupp (fun _ : Sym2 (V n) => (0 : ℝ)) ∧
      (∀ e, ∃ j : ℕ, x e = j * (1 / (K : ℝ))) ∧ (∀ v ∈ S, wdeg x v ≤ 1 / K) ∧
      (∀ v ∈ holes M, wdeg x v ≤ 1 + 1 / K) ∧ (∀ v, v ∉ holes M → wdeg x v ≤ 1) ∧
      IsWeight (freeE M) W ∧ (∀ v, wdeg W v = bdem M v - (1 - ε) * wdeg x v) ∧
      (∀ v, ε ≤ wdeg W v) ∧ (∀ e ∈ freeE M, (n : ℝ) ^ (-(6 * B + 4 * A + 11)) ≤ W e) ∧
      ∀ u v, W s(u, v) * (wdeg (unifW M) u * wdeg (unifW M) v) ≤
        (1 + 0) * unifW M s(u, v) * (wdeg W u * wdeg W v) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hw := fun v => wdeg_unifW hM hn v
  refine ⟨fun _ => 0, unifW M, isWeight_zero, Subset.refl _, fun _ => ⟨0, by simp⟩,
    fun v _ => by rw [wdeg_zero]; positivity, fun v _ => by rw [wdeg_zero]; positivity,
    fun v _ => by rw [wdeg_zero]; norm_num, isWeight_unif hn,
    fun v => by rw [hw, wdeg_zero]; unfold bdem; rw [hM.2 v]; norm_num,
    fun v => by rw [hw]; linarith, fun e he => ?_, fun u v => by rw [hw, hw]; linarith⟩
  exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans (hY e he)

/-- **Check, the flow theorem**: for `M` perfect, the state `(∅, ∅)` of `lawT_perfect` does have a flow: the
conclusion of
`StepFlow` holds there with the uniform weight, for every `B₁ ≥ 1`. -/
theorem flowOK_perfect {B₁ : ℝ} (hB : 1 ≤ B₁) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : Finset (Sym2 (V n)),
    IsPerfectMatchingOf (Q n) M → InCase M none → FlowOK B₁ M ∅ ∅ (unifW M) := by
  obtain ⟨n₀, h₀⟩ := drawData_perfect
  refine ⟨max 2 n₀, fun n hn M hM hc => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hD := h₀ n ((le_max_right _ _).trans hn) M hM hc
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnp : (0 : ℝ) < n := by linarith
  have hw := fun v => wdeg_unifW hM hn2 v
  have hq0 := qP_pos n
  have hq1 := qP_le_one n
  refine ⟨isWeight_unif hn2, fun v => ?_, fun e he => ?_, fun u v => ?_, fun u v h => ?_⟩
  · rw [hw, dOf]; unfold bdem; rw [hM.2 v]; simp [deg]
  · rw [unifW, if_pos he]
    calc (n : ℝ) ^ (-B₁) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
  · refine (hD.Y_quot u v).trans (mul_le_mul_of_nonneg_right ?_ (by rw [hw, hw]; norm_num))
    calc qP n ^ 50 ≤ qP n ^ 1 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
      _ ≤ 2 * qP n := by linarith
  · obtain ⟨-, a, b, -, -, ⟨g, hg, -⟩, -⟩ := mem_chords.1 h
    exact absurd hg (notMem_empty g)

end Combined
