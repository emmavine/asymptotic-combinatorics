module

public import RuskeySavage.Paths.OneRegion
public import Tests.UniformWeight

@[expose] public section

/-!
# Perfect matchings satisfy the hypotheses of the steps from the opening lemma to the levels theorem

For `M` perfect in case (a) and `n` large, with `F = ∅`, `P = M` and the uniform weight on the free edges:

* `openHyp_perfect`: the hypotheses of `StepOpen`;
* `forestState_perfect`: the hypothesis of `StepMarks`, and that of `StepPlaces`;
* `marks_perfect`: the conclusion (i), (ii) of `StepMarks`;
* `placesState_perfect`: the conclusion of `StepPlaces`;
* `finalData_perfect`: (F1) to (F4), the hypothesis of `StepLevels`.

The numbers of rows of lists 1 to 3 are proved (for every matching, with one region).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

section Lists

variable {M : Finset (Sym2 (V n))}

/-- A position has at most one prescribed direction. -/
lemma card_presc_le (hM : ∀ v, deg M v ≤ 1) (w : V n) :
    (univ.filter fun i : Fin n => s(w, fl i w) ∈ M).card ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  exact fl_inj (Sym2.congr_right.1 (eq_of_deg_le_one (hM w) (mem_filter.1 hi).2 (mem_filter.1 hj).2
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)))

lemma sum_tcount_le (hM : ∀ v, deg M v ≤ 1) (x : V n) : ∑ i, tcount M none i x ≤ n := by
  classical
  have h1 : ∀ i, tcount M none i x ≤
      ∑ j : Fin n, if s(fl j x, fl i (fl j x)) ∈ M then 1 else 0 := by
    intro i
    unfold tcount
    rw [← card_filter]
    exact card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.2⟩
  calc ∑ i, tcount M none i x
      ≤ ∑ i : Fin n, ∑ j : Fin n, if s(fl j x, fl i (fl j x)) ∈ M then 1 else 0 :=
        sum_le_sum fun i _ => h1 i
    _ = ∑ j : Fin n, ∑ i : Fin n, if s(fl j x, fl i (fl j x)) ∈ M then 1 else 0 := sum_comm
    _ ≤ ∑ _j : Fin n, 1 := sum_le_sum fun j _ => by
        rw [← card_filter]; exact card_presc_le hM (fl j x)
    _ = n := by simp

open Classical in
/-- At most four directions give a pair outside the detour graph. -/
lemma card_not_detour_le (hM : ∀ v, deg M v ≤ 1) (x : V n) :
    (univ.filter fun i : Fin n => ¬ Detour M none i x).card ≤ 4 := by
  classical
  have h3 : (univ.filter fun i : Fin n => n < 4 * tcount M none i x).card ≤ 3 := by
    by_contra hc
    push Not at hc
    set S := univ.filter fun i : Fin n => n < 4 * tcount M none i x with hS
    have h1 : S.card * (n + 1) ≤ ∑ i ∈ S, 4 * tcount M none i x := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 hi).2
    have h2 : ∑ i ∈ S, 4 * tcount M none i x ≤ 4 * n := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left 4 ((sum_le_sum_of_subset (subset_univ S)).trans (sum_tcount_le hM x))
    have h4 : 4 * (n + 1) ≤ S.card * (n + 1) := Nat.mul_le_mul_right _ hc
    omega
  have hsub : (univ.filter fun i : Fin n => ¬ Detour M none i x) ⊆
      (univ.filter fun i : Fin n => s(x, fl i x) ∈ M) ∪
        univ.filter fun i : Fin n => n < 4 * tcount M none i x := by
    intro i hi
    have hi := (mem_filter.1 hi).2
    by_contra hn
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hn
    exact hi ⟨by simp, mem_freeE.2 ⟨edge_flip_mem i x, hn.1⟩, hn.2⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := card_presc_le hM x
  omega

lemma card_filter_ge {p : Fin n → Prop} [DecidablePred p] {S : Finset (Fin n)}
    (h : (univ.filter fun i => ¬ p i) ⊆ S) : n ≤ (univ.filter p).card + S.card := by
  have h1 := card_le_card h
  have h2 : (univ.filter p).card + (univ.filter fun i => ¬ p i).card = n := by
    rw [card_filter_add_card_filter_not]; simp
  omega

lemma list1_ge (hM : ∀ v, deg M v ≤ 1) (x : V n) : n ≤ (list1 M none x).card + 4 := by
  classical
  have h := card_filter_ge (p := fun i => Detour M none i x) (Subset.refl _)
  have := card_not_detour_le hM x
  unfold list1
  convert h.trans (Nat.add_le_add_left this _) using 3

/-- Directions `j ≠ i` for which the translate of `{x, x^i}` is prescribed. -/
lemma card_trans_le (i : Fin n) (x : V n) :
    (univ.filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M).card = tcount M none i x := by
  classical
  unfold tcount
  congr 1
  ext j; simp

lemma list2_ge (hM : ∀ v, deg M v ≤ 1) {i : Fin n} {x : V n} (hg : GoodPair M none i x) :
    n ≤ 2 * (list2 M none i x).card + 18 := by
  classical
  have h2 : 2 * tcount M none i x ≤ n := by simpa [hdirs] using hg.2
  have h := card_filter_ge (p := fun j => j ≠ i ∧ Detour M none j x ∧ Detour M none j (fl i x) ∧
    s(fl j x, fl i (fl j x)) ∈ freeE M)
    (S := ({i} ∪ ((univ.filter fun j => ¬ Detour M none j x) ∪
      univ.filter fun j => ¬ Detour M none j (fl i x))) ∪
      univ.filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M) (by
    intro j hj
    have hj := (mem_filter.1 hj).2
    by_contra hn
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, not_or, not_not,
      not_and] at hn
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hn
    exact hj ⟨h1, h2, h3, mem_freeE.2 ⟨edge_flip_mem i _, h4 h1⟩⟩)
  have e1 := card_not_detour_le hM x
  have e2 := card_not_detour_le hM (fl i x)
  have e3 := card_trans_le (M := M) i x
  have e4 := card_union_le ({i} ∪ ((univ.filter fun j => ¬ Detour M none j x) ∪
      univ.filter fun j => ¬ Detour M none j (fl i x)))
      (univ.filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M)
  have e5 := card_union_le {i} ((univ.filter fun j => ¬ Detour M none j x) ∪
      univ.filter fun j => ¬ Detour M none j (fl i x))
  have e6 := card_union_le (univ.filter fun j => ¬ Detour M none j x)
      (univ.filter fun j => ¬ Detour M none j (fl i x))
  rw [card_singleton] at e5
  have e7 : (list2 M none i x).card = (univ.filter fun j => j ≠ i ∧ Detour M none j x ∧
      Detour M none j (fl i x) ∧ s(fl j x, fl i (fl j x)) ∈ freeE M).card := by
    unfold list2; congr!
  omega

lemma list3_ge (hM : ∀ v, deg M v ≤ 1) {i i' : Fin n} {x : V n} (hi : Detour M none i x)
    (hi' : Detour M none i' x) : n ≤ 2 * (list3 M none i i' x).card + 8 := by
  classical
  have h2 := hi.2.2
  have h2' := hi'.2.2
  set S₁ := univ.filter fun j : Fin n => s(fl i x, fl j (fl i x)) ∈ M with hS₁
  set S₂ := univ.filter fun j : Fin n => s(fl i' x, fl j (fl i' x)) ∈ M with hS₂
  set T₁ := univ.filter fun j : Fin n => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M with hT₁
  set T₂ := univ.filter fun j : Fin n => j ≠ i' ∧ s(fl j x, fl i' (fl j x)) ∈ M with hT₂
  have hadj : ∀ (i j : Fin n) (x : V n), s(fl j x, fl i (fl j x)) ∈ (Q n).edgeSet := fun i j x =>
    edge_flip_mem i _
  have h := card_filter_ge (p := fun j => j ∈ hdirs none ∧ j ≠ i ∧ j ≠ i' ∧
    s(fl i x, fl j (fl i x)) ∈ freeE M ∧ s(fl j (fl i x), fl j x) ∈ freeE M ∧
    s(fl j x, fl j (fl i' x)) ∈ freeE M ∧ s(fl j (fl i' x), fl i' x) ∈ freeE M)
    (S := ({i, i'} ∪ (S₁ ∪ S₂)) ∪ (T₁ ∪ T₂)) (by
    intro j hj
    have hj := (mem_filter.1 hj).2
    by_contra hn
    simp only [hS₁, hS₂, hT₁, hT₂, mem_union, mem_filter, mem_univ, true_and, mem_singleton,
      mem_insert, not_or, not_and] at hn
    obtain ⟨⟨⟨h1, h1'⟩, h3, h3'⟩, h4, h4'⟩ := hn
    refine hj ⟨by simp, h1, h1', mem_freeE.2 ⟨edge_flip_mem j _, h3⟩, ?_, ?_, ?_⟩
    · rw [Sym2.eq_swap, fl_comm j i]; exact mem_freeE.2 ⟨hadj i j x, h4 h1⟩
    · rw [fl_comm j i']; exact mem_freeE.2 ⟨hadj i' j x, h4' h1'⟩
    · rw [Sym2.eq_swap]; exact mem_freeE.2 ⟨edge_flip_mem j _, h3'⟩)
  have e1 : S₁.card ≤ 1 := card_presc_le hM (fl i x)
  have e2 : S₂.card ≤ 1 := card_presc_le hM (fl i' x)
  have e3 : T₁.card = tcount M none i x := card_trans_le i x
  have e4 : T₂.card = tcount M none i' x := card_trans_le i' x
  have e5 := card_union_le ({i, i'} ∪ (S₁ ∪ S₂)) (T₁ ∪ T₂)
  have e6 := card_union_le ({i, i'} : Finset (Fin n)) (S₁ ∪ S₂)
  have e7 := card_union_le S₁ S₂
  have e8 := card_union_le T₁ T₂
  have e9 : ({i, i'} : Finset (Fin n)).card ≤ 2 := card_le_two
  have e10 : (list3 M none i i' x).card = (univ.filter fun j => j ∈ hdirs none ∧ j ≠ i ∧ j ≠ i' ∧
      s(fl i x, fl j (fl i x)) ∈ freeE M ∧ s(fl j (fl i x), fl j x) ∈ freeE M ∧
      s(fl j x, fl j (fl i' x)) ∈ freeE M ∧ s(fl j (fl i' x), fl i' x) ∈ freeE M).card := by
    unfold list3; congr!
  omega

/-- List 4 has as many rows as there are free edges of this direction, with one region. -/
lemma freeDir_le_list4 (j : Bool) (i : Fin n) : freeDir M i ≤ (list4 M none j i).card := by
  classical
  have : freeDir M i ≤ ((list4 M none j i).image fun x => s(x, fl i x)).card := by
    unfold freeDir Wcount
    refine card_le_card fun e he => ?_
    obtain ⟨hf, v, rfl⟩ := (mem_filter.1 he).2
    refine mem_image.2 ?_
    by_cases hv : v i = false
    · exact ⟨v, mem_filter.2 ⟨mem_univ _, by simp, hv, mem_freeE.2 hf⟩, rfl⟩
    · have hv' : v i = true := by simpa using hv
      have e1 : s(fl i v, fl i (fl i v)) = s(v, RuskeySavage.flip i v) := by
        simp only [fl, RuskeySavage.flip_flip]; exact Sym2.eq_swap
      refine ⟨fl i v, mem_filter.2 ⟨mem_univ _, by simp, by rw [fl, flip_apply_self, hv']; rfl, ?_⟩, e1⟩
      rw [e1]; exact mem_freeE.2 hf
  exact this.trans card_image_le

end Lists

section Perfect

lemma marked_empty (M : Finset (Sym2 (V n))) : marked M ∅ = univ := by
  ext v; simp [mem_marked, deg]

lemma two_mul_card_perfect {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) :
    2 * M.card = 2 ^ n := by
  rw [← ForestPieces.sum_deg_eq fun e he => not_isDiag_of_edge (hM.1.1 e he), sum_congr rfl fun v _ => hM.2 v]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; simp

lemma regSize_none : regSize (none : Option (Fin n)) = 2 ^ n := by simp [regSize, hdirs]

/-- **Check, the marking proposition (i), (ii).** All the positions are marked. -/
theorem marks_perfect {M : Finset (Sym2 (V n))} (hn : 40 ≤ n) (hM : IsPerfectMatchingOf (Q n) M)
    (hc : InCase M none) : Marks (1 / 100) M none (marked M ∅) ∅ := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn40 : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (7 / 10 : ℝ) ≤ n := by
    calc (n : ℝ) ^ (7 / 10 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have key : ∀ m : ℕ, n ≤ 2 * m + 18 → 1 / 100 * (n : ℝ) ^ (7 / 10 : ℝ) ≤ m := fun m hm => by
    have : (n : ℝ) ≤ 2 * m + 18 := by exact_mod_cast hm
    linarith
  have hneg : ∀ y : ℝ, 0 ≤ y → (n : ℝ) ^ (-y) ≤ 1 := fun y hy =>
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [marked_empty]
  refine
    { l1 := fun x => key _ ?_, l2 := fun i x hg => key _ ?_, l3 := fun x i i' _ hi hi' => key _ ?_,
      l4 := fun j i _ => ?_, one := fun _ => ?_, two_free := fun s hs => absurd hs (by simp),
      two_couple := fun s hs => absurd hs (by simp), two_disjoint := fun s hs => absurd hs (by simp),
      two_card := fun s hs => absurd hs (by simp) }
  · have := list1_ge hM.1.2 x
    simp only [mem_univ, filter_true]; omega
  · have := list2_ge hM.1.2 hg
    simp only [mem_univ, and_self, filter_true]; omega
  · have := list3_ge hM.1.2 hi hi'
    simp only [mem_univ, and_self, filter_true]; omega
  · simp only [mem_univ, and_self, filter_true]
    have h1 : ((freeDir M i : ℕ) : ℝ) ≤ (list4 M none j i).card := by
      exact_mod_cast freeDir_le_list4 j i
    refine le_trans ?_ ((hc i).trans h1)
    rw [regSize_none]; push_cast
    have := hneg (1 / 5) (by norm_num)
    nlinarith
  · simp only [mem_univ, implies_true, filter_true]
    have h1 : (2 : ℝ) * M.card = 2 ^ n := by exact_mod_cast two_mul_card_perfect hM
    have := hneg (1 / 10) (by norm_num)
    nlinarith

lemma isLinearForest_perfect {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) :
    IsLinearForest M :=
  ⟨fun e he => not_isDiag_of_edge (hM.1.1 e he), fun v => by rw [hM.2 v]; norm_num,
    deg_le_one_isAcyc hM.1.2⟩

lemma isWeight_unifW {M : Finset (Sym2 (V n))} (hn : 2 ≤ n) : IsWeight (freeE M) (unifW M) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) - 1) := one_div_pos.2 (by linarith)
  exact ⟨fun e => by unfold unifW; split_ifs <;> [exact hpos.le; exact le_rfl], fun e he => if_neg he⟩

lemma unif_bounds (hn : 4 ≤ n) : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 / ((n : ℝ) - 1) ∧
    1 / ((n : ℝ) - 1) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  constructor
  · rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [Real.rpow_neg hnp.le, ← one_div]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnp _) ?_
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnp.le
    have h2 : (2 : ℝ) ≤ Real.sqrt n := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
      exact Real.sqrt_le_sqrt h4
    nlinarith

lemma quot_unifW {M : Finset (Sym2 (V n))} (hn : 4 ≤ n) (hM : IsPerfectMatchingOf (Q n) M) :
    QuotLe (unifW M) ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro u v
  rw [wdeg_unifW hM (by omega), wdeg_unifW hM (by omega), mul_one, mul_one]
  unfold unifW; split_ifs
  · exact (unif_bounds hn).2
  · positivity

/-- **Check, the proposition on paths and their ends.** The conclusion of `StepPlaces` is realizable. -/
theorem placesState_perfect {M : Finset (Sym2 (V n))} (hn : 4 ≤ n)
    (hM : IsPerfectMatchingOf (Q n) M) : PlacesState (1 / 2) 1 M ∅ M (unifW M) where
  sub := Subset.refl _
  le := subset_union_left
  forest := isLinearForest_perfect hM
  block := fun u v h => by rwa [union_empty]
  weight := isWeight_unifW (by omega)
  between := fun u v h => by
    refine if_neg fun hf => ?_
    rcases block_marked hM.1.2 (by rw [marked_empty]; exact mem_univ u) h with rfl | h'
    · exact not_isDiag_of_edge (mem_freeE.1 hf).1 (Sym2.mk_isDiag_iff.2 rfl)
    · exact (mem_freeE.1 hf).2 h'
  deg_eq := fun v => by rw [wdeg_unifW hM (by omega), hM.2 v]; norm_num
  quot := quot_unifW hn hM
  floor := fun u v hf _ _ _ => by rw [unifW, if_pos hf]; exact (unif_bounds hn).1
  intact := fun v _ e he _ => he

lemma chords_empty_right (M : Finset (Sym2 (V n))) (T : Finset (V n)) : chords M ∅ T = ∅ := by
  ext e; simp [mem_chords]

/-- **Check, the opening lemma and the marking proposition.** For all `ε`, `κ₀` and all `n ≥ 4`, `F = ∅` is a forest
state. -/
theorem forestState_perfect {M : Finset (Sym2 (V n))} (hn : 4 ≤ n)
    (hM : IsPerfectMatchingOf (Q n) M) (ε κ₀ : ℝ) :
    ForestState (1 / 2) 1 ε κ₀ M ∅ (unifW M) where
  F_free := empty_subset _
  forest := by rw [union_empty]; exact isLinearForest_perfect hM
  weight := isWeight_unifW (by omega)
  deg_eq := fun v => by
    rw [wdeg_unifW hM (by omega)]; unfold bdem; rw [hM.2 v]; simp [deg]
  floor := fun e hf => by rw [unifW, if_pos hf]; exact (unif_bounds hn).1
  quot := quot_unifW hn hM
  chord := fun u v h => by rw [chords_empty_right] at h; exact absurd h (notMem_empty _)

/-- **Check, the opening lemma.** The hypotheses of `StepOpen` are realizable, for all `H, p` and `C`. -/
theorem openHyp_perfect {M : Finset (Sym2 (V n))} {o : Option (Fin n)} (hn : 4 ≤ n)
    (hM : IsPerfectMatchingOf (Q n) M) (hc : InCase M o) (C : ℝ) (H p : ℕ) :
    OpenHyp (1 / 2) 1 C H p M o ∅ (unifW M) ∅ := by
  have hd0 : ∀ v : V n, deg (∅ : Finset (Sym2 (V n))) v = 0 := fun v => by simp [deg]
  refine
    { maximal := ⟨hM.1, fun e he hne hbad => ?_⟩, inCase := hc, sel_free := empty_subset _,
      sel_deg := fun v => by rw [hd0]; exact Nat.zero_le _, weight := isWeight_unifW (by omega),
      deg_eq := fun v => by
        rw [wdeg_unifW hM (by omega), dOf, hd0]; unfold bdem; rw [hM.2 v]; norm_num,
      floor := fun e hf => by rw [unifW, if_pos hf]; exact (unif_bounds hn).1,
      quot := quot_unifW hn hM, late := fun t ht => absurd ht (notMem_empty t), cycles := ?_,
      late_ball := fun v => by simp; positivity, late_vert := fun s hs => by simp; positivity,
      chord := fun u v h => by rw [chords_empty_right] at h; exact absurd h (notMem_empty _) }
  · induction e using Sym2.ind with
    | h u v =>
      have := hbad.2 u
      rw [deg_insert hne, if_pos (Sym2.mem_mk_left _ _), hM.2 u] at this
      omega
  · intro u q hq
    exfalso
    have hac : IsAcyc (M ∪ (∅ : Finset (Sym2 (V n)))) := by
      rw [union_empty]; exact deg_le_one_isAcyc hM.1.2
    exact (isAcyc_iff_isAcyclic (fun e he => by
      rw [union_empty] at he; exact not_isDiag_of_edge (hM.1.1 e he))).1 hac q hq

/-- **Check, the prepared linear forest and the levels theorem.** Every perfect matching in case (a) carries data (F1)
to (F4), with `P = M`. So the
hypothesis of `StepLevels` is realizable. -/
theorem finalData_perfect : ∃ a B C : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : Finset (Sym2 (V n)),
    IsPerfectMatchingOf (Q n) M → InCase M none → FinalData a B C M none M := by
  obtain ⟨a, B, C, ha, n₀, h⟩ := finalData_one_region (1 / 2) 1 (1 / 100) (by norm_num) (by norm_num)
  refine ⟨a, B, C, ha, max n₀ 40, fun n hn M hM hc => ?_⟩
  have h40 : 40 ≤ n := (le_max_right _ _).trans hn
  exact h n ((le_max_left _ _).trans hn) M ∅ M (unifW M) ∅ hM.1 (marks_perfect h40 hM hc)
    (placesState_perfect (by omega) hM)

/-- A perfect matching is maximal. -/
lemma maximal_of_perfect {M : Finset (Sym2 (V n))} (hM : IsPerfectMatchingOf (Q n) M) :
    IsMaximalMatchingOf (Q n) M := by
  refine ⟨hM.1, fun e he hne hbad => ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    have := hbad.2 u
    rw [deg_insert hne, if_pos (Sym2.mem_mk_left _ _), hM.2 u] at this
    omega

end Perfect

end Combined
