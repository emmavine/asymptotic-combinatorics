module

public import RuskeySavage.Basic.Regions

@[expose] public section

/-!
# The lemma on the lists: good pairs, transversality, sizes of the lists

The assertions of `Combined.ToolLists` are separate theorems here, with minimal
hypotheses: a matching (`deg M v ≤ 1`) suffices everywhere except for list 4, which uses `InCase`.
The article also says that the rows of a list are pairwise disjoint as sets of positions. That part is not
in `ToolLists`; it is proved here (`line1_injective`, `line2_disjoint`, `line3_disjoint`,
`line4_disjoint`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-! ## Flips -/

lemma fl_apply (i k : Fin n) (x : V n) : fl i x k = if k = i then !x i else x k := by
  unfold fl RuskeySavage.flip
  rw [Function.update_apply]

lemma fl_same (i : Fin n) (x : V n) : fl i x i = !x i := by simp [fl_apply]

lemma fl_other {i k : Fin n} (h : k ≠ i) (x : V n) : fl i x k = x k := by simp [fl_apply, h]

lemma fl_fl (i : Fin n) (x : V n) : fl i (fl i x) = x := RuskeySavage.flip_flip i x

lemma fl_comm (i j : Fin n) (x : V n) : fl i (fl j x) = fl j (fl i x) := by
  funext k
  simp only [fl_apply]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : i = j <;> simp_all

lemma fl_injective (i : Fin n) : Function.Injective (fl i : V n → V n) := fun x y h => by
  have := congrArg (fl i) h
  simpa only [fl_fl] using this

lemma fl_mem_edge (i : Fin n) (x : V n) : s(x, fl i x) ∈ (Q n).edgeSet := edge_flip_mem i x

/-- The number of horizontal directions is at least `n - 1`. -/
lemma card_hdirs_ge (o : Option (Fin n)) : n - 1 ≤ (hdirs o).card := by
  cases o with
  | none => simp [hdirs]
  | some s =>
    have : hdirs (some s) = univ.erase s := by ext i; simp [hdirs, eq_comm]
    rw [this, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]

lemma card_hdirs_le (o : Option (Fin n)) : (hdirs o).card ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-! ## At most one prescribed edge per vertex -/

lemma matched_unique {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {x : V n} {i j : Fin n}
    (hi : s(x, fl i x) ∈ M) (hj : s(x, fl j x) ∈ M) : i = j := by
  have h := card_le_one.1 (hM x) _ (mem_filter.2 ⟨hi, Sym2.mem_mk_left _ _⟩) _
    (mem_filter.2 ⟨hj, Sym2.mem_mk_left _ _⟩)
  exact flip_inj_left (Sym2.congr_right.1 h)

open Classical in
lemma card_matched_le {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (x : V n)
    (D : Finset (Fin n)) : (D.filter fun i => s(x, fl i x) ∈ M).card ≤ 1 :=
  card_le_one.2 fun _ hi _ hj => matched_unique hM (mem_filter.1 hi).2 (mem_filter.1 hj).2

/-! ## (i) -/

/-- **The lemma on the lists (i), first part**: `∑_i t_i(x) ≤ d`. -/
theorem sum_tcount_le {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (o : Option (Fin n))
    (x : V n) : ∑ i ∈ hdirs o, tcount M o i x ≤ (hdirs o).card := by
  classical
  simp only [tcount, card_filter]
  rw [sum_comm]
  calc ∑ j ∈ hdirs o, ∑ i ∈ hdirs o, (if j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M then 1 else 0)
      ≤ ∑ j ∈ hdirs o, 1 := sum_le_sum fun j _ => by
        rw [← card_filter]
        exact (card_le_card (filter_subset_filter _ (Finset.Subset.refl _) |>.trans
          fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, (mem_filter.1 hi).2.2⟩)).trans
          (card_matched_le hM (fl j x) (hdirs o))
    _ = (hdirs o).card := by simp

/-- **The lemma on the lists (i), second part**: the pairs that are not good form a matching. -/
theorem not_goodPair_unique {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {o : Option (Fin n)}
    {x : V n} {i i' : Fin n} (hi : i ∈ hdirs o) (hi' : i' ∈ hdirs o) (h : ¬ GoodPair M o i x)
    (h' : ¬ GoodPair M o i' x) : i = i' := by
  by_contra hne
  have h1 : (hdirs o).card < 2 * tcount M o i x := by
    by_contra hc; exact h ⟨hi, not_lt.1 hc⟩
  have h2 : (hdirs o).card < 2 * tcount M o i' x := by
    by_contra hc; exact h' ⟨hi', not_lt.1 hc⟩
  have h3 : tcount M o i x + tcount M o i' x ≤ ∑ k ∈ hdirs o, tcount M o k x := by
    rw [← sum_pair (f := fun k => tcount M o k x) hne]
    exact sum_le_sum_of_subset (by
      intro k hk
      rcases mem_insert.1 hk with rfl | hk
      · exact hi
      · rw [mem_singleton.1 hk]; exact hi')
  have := sum_tcount_le hM o x
  omega

open Classical in
/-- Fewer than four directions have `t_i(x) > n/4`. -/
lemma card_heavy_le {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (o : Option (Fin n))
    (x : V n) : ((hdirs o).filter fun i => n < 4 * tcount M o i x).card ≤ 3 := by
  by_contra hc
  set T := (hdirs o).filter fun i => n < 4 * tcount M o i x with hT
  have h1 : T.card * (n + 1) ≤ ∑ i ∈ T, 4 * tcount M o i x := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.1 hi).2
  have h2 : ∑ i ∈ T, 4 * tcount M o i x ≤ 4 * (hdirs o).card := by
    rw [← mul_sum]
    exact Nat.mul_le_mul_left 4
      ((sum_le_sum_of_subset (filter_subset _ _)).trans (sum_tcount_le hM o x))
  have h3 := card_hdirs_le o
  have h4 : 4 * (n + 1) ≤ T.card * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

lemma mem_list1 {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {x : V n} {i : Fin n} :
    i ∈ list1 M o x ↔ Detour M o i x := by classical simp [list1]

lemma detour_iff {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {x : V n} {i : Fin n} :
    Detour M o i x ↔ i ∈ hdirs o ∧ s(x, fl i x) ∉ M ∧ 4 * tcount M o i x ≤ n := by
  unfold Detour
  rw [mem_freeE]
  exact ⟨fun h => ⟨h.1, h.2.1.2, h.2.2⟩, fun h => ⟨h.1, ⟨fl_mem_edge i x, h.2.1⟩, h.2.2⟩⟩

lemma list1_subset (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (x : V n) :
    list1 M o x ⊆ hdirs o := fun _ hi => (mem_list1.1 hi).1

lemma card_sdiff_list1_le {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (o : Option (Fin n))
    (x : V n) : (hdirs o \ list1 M o x).card ≤ 4 := by
  classical
  have hsub : hdirs o \ list1 M o x ⊆ ((hdirs o).filter fun i => s(x, fl i x) ∈ M) ∪
      ((hdirs o).filter fun i => n < 4 * tcount M o i x) := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_sdiff.1 hi
    rw [mem_list1, detour_iff] at hn
    rw [mem_union, mem_filter, mem_filter]
    by_cases h1 : s(x, fl i x) ∈ M
    · exact Or.inl ⟨hi, h1⟩
    · exact Or.inr ⟨hi, not_le.1 fun h => hn ⟨hi, h1, h⟩⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_matched_le hM x (hdirs o)
  have h2 := card_heavy_le hM o x
  omega

/-- **The lemma on the lists (i), third part**: at most four directions give a pair outside the detour
graph. -/
theorem card_list1 {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (o : Option (Fin n))
    (x : V n) : (hdirs o).card ≤ (list1 M o x).card + 4 := by
  classical
  have h1 := card_sdiff_list1_le hM o x
  have h2 := card_sdiff_add_card_eq_card (list1_subset M o x)
  omega

/-! ## (ii) -/

/-- **The lemma on the lists (ii)**, list 1. -/
theorem list1_large {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (o : Option (Fin n))
    (hn : 40 ≤ n) (x : V n) : n ≤ 4 * (list1 M o x).card := by
  have h1 := card_list1 hM o x
  have h2 := card_hdirs_ge o
  omega

lemma mem_list2 {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {x : V n} {i j : Fin n} :
    j ∈ list2 M o i x ↔ j ≠ i ∧ Detour M o j x ∧ Detour M o j (fl i x) ∧
      s(fl j x, fl i (fl j x)) ∈ freeE M := by classical simp [list2]

/-- **The lemma on the lists (ii)**, list 2, for a good pair, free or prescribed. -/
theorem list2_large {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {o : Option (Fin n)}
    (hn : 40 ≤ n) {i : Fin n} {x : V n} (hg : GoodPair M o i x) :
    n ≤ 4 * (list2 M o i x).card := by
  classical
  have hsub : hdirs o ⊆ list2 M o i x ∪ ({i} ∪ ((hdirs o \ list1 M o x) ∪
      ((hdirs o \ list1 M o (fl i x)) ∪
        (hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M))) := by
    intro j hj
    by_contra hc
    simp only [mem_union, mem_singleton, mem_sdiff, mem_filter, not_or, not_and, not_not, hj,
      true_and, forall_true_left, mem_list1] at hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    exact h1 (mem_list2.2 ⟨h2, h3, h4, mem_freeE.2 ⟨fl_mem_edge i _, h5 h2⟩⟩)
  have h0 := card_le_card hsub
  have a1 := card_union_le (list2 M o i x) ({i} ∪ ((hdirs o \ list1 M o x) ∪
      ((hdirs o \ list1 M o (fl i x)) ∪
        (hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M)))
  have a2 := card_union_le ({i} : Finset (Fin n)) ((hdirs o \ list1 M o x) ∪
      ((hdirs o \ list1 M o (fl i x)) ∪
        (hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M))
  have a3 := card_union_le (hdirs o \ list1 M o x) ((hdirs o \ list1 M o (fl i x)) ∪
        (hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M)
  have a4 := card_union_le (hdirs o \ list1 M o (fl i x))
        ((hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M)
  have b1 := card_sdiff_list1_le hM o x
  have b2 := card_sdiff_list1_le hM o (fl i x)
  have b3 : 2 * ((hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M).card ≤
      (hdirs o).card := hg.2
  have b4 := card_singleton i
  have b5 := card_hdirs_ge o
  omega

lemma mem_list3 {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {x : V n} {i i' j : Fin n} :
    j ∈ list3 M o i i' x ↔ j ∈ hdirs o ∧ j ≠ i ∧ j ≠ i' ∧
    s(fl i x, fl j (fl i x)) ∈ freeE M ∧ s(fl j (fl i x), fl j x) ∈ freeE M ∧
    s(fl j x, fl j (fl i' x)) ∈ freeE M ∧ s(fl j (fl i' x), fl i' x) ∈ freeE M := by
  classical simp [list3]

/-- **The lemma on the lists (ii)**, list 3. -/
theorem list3_large {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {o : Option (Fin n)}
    (hn : 40 ≤ n) {i i' : Fin n} {x : V n} (hi : Detour M o i x) (hi' : Detour M o i' x) :
    n ≤ 4 * (list3 M o i i' x).card := by
  classical
  let T1 := (hdirs o).filter fun j => s(fl i x, fl j (fl i x)) ∈ M
  let T2 := (hdirs o).filter fun j => s(fl i' x, fl j (fl i' x)) ∈ M
  let T3 := (hdirs o).filter fun j => j ≠ i ∧ s(fl j x, fl i (fl j x)) ∈ M
  let T4 := (hdirs o).filter fun j => j ≠ i' ∧ s(fl j x, fl i' (fl j x)) ∈ M
  have hsub : hdirs o ⊆ list3 M o i i' x ∪ (({i, i'} ∪ (T1 ∪ T2)) ∪ (T3 ∪ T4)) := by
    intro j hj
    by_contra hc
    simp only [T1, T2, T3, T4, mem_union, mem_insert, mem_singleton, mem_filter, not_or, not_and,
      hj, true_and, forall_true_left] at hc
    obtain ⟨h1, ⟨⟨h2, h2'⟩, h3, h4⟩, h5, h6⟩ := hc
    refine h1 (mem_list3.2 ⟨hj, h2, h2', mem_freeE.2 ⟨fl_mem_edge j _, h3⟩, ?_, ?_, ?_⟩)
    · rw [fl_comm j i, Sym2.eq_swap]
      exact mem_freeE.2 ⟨fl_mem_edge i _, h5 h2⟩
    · rw [fl_comm j i']
      exact mem_freeE.2 ⟨fl_mem_edge i' _, h6 h2'⟩
    · rw [Sym2.eq_swap]
      exact mem_freeE.2 ⟨fl_mem_edge j _, h4⟩
  have h0 := card_le_card hsub
  have a1 := card_union_le (list3 M o i i' x) (({i, i'} ∪ (T1 ∪ T2)) ∪ (T3 ∪ T4))
  have a2 := card_union_le ({i, i'} ∪ (T1 ∪ T2)) (T3 ∪ T4)
  have a3 := card_union_le ({i, i'} : Finset (Fin n)) (T1 ∪ T2)
  have a4 := card_union_le T1 T2
  have a5 := card_union_le T3 T4
  have b0 : ({i, i'} : Finset (Fin n)).card ≤ 2 := card_le_two
  have b1 : T1.card ≤ 1 := card_matched_le hM (fl i x) (hdirs o)
  have b2 : T2.card ≤ 1 := card_matched_le hM (fl i' x) (hdirs o)
  have b3 : 4 * T3.card ≤ n := hi.2.2
  have b4 : 4 * T4.card ≤ n := hi'.2.2
  have b5 := card_hdirs_ge o
  omega

/-! ## (iii) -/

lemma mem_list4 {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool} {i : Fin n} {x : V n} :
    x ∈ list4 M o j i ↔ x ∈ region o j ∧ x i = false ∧ s(x, fl i x) ∈ freeE M := by
  classical simp [list4]

/-- The half `x_i = 0` of a region has `L/2` positions. -/
lemma two_mul_card_half {o : Option (Fin n)} {i : Fin n} (hi : i ∈ hdirs o) (j : Bool) :
    2 * ((region o j).filter fun x => x i = false).card = regSize o := by
  rw [← card_region o j,
    ← card_filter_add_card_filter_not (s := region o j) (fun x : V n => x i = false), two_mul]
  congr 1
  refine card_bij (fun x _ => fl i x) (fun x hx => ?_) (fun x _ y _ h => fl_injective i h)
    (fun y hy => ⟨fl i y, ?_, fl_fl i y⟩)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨(fl_mem_region hi).2 h1, by rw [fl_same, h2]; simp⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨(fl_mem_region hi).2 h1, by rw [fl_same]; simpa using h2⟩

/-- **The lemma on the lists (iii)**: every direction of a region has at least `L/100`
free edges inside it. -/
theorem list4_large {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {o : Option (Fin n)}
    (hc : InCase M o) (j : Bool) {i : Fin n} (hi : i ∈ hdirs o) :
    regSize o ≤ 100 * (list4 M o j i).card := by
  classical
  cases o with
  | none =>
    have h1 : (2 : ℝ) ^ n / 100 ≤ (freeDir M i : ℝ) := hc i
    have h2 : freeDir M i ≤ (list4 M none j i).card := by
      unfold freeDir Wcount
      refine card_le_card_of_surjOn (fun x => s(x, fl i x)) ?_
      intro e he
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at he
      obtain ⟨hf, v, rfl⟩ := he
      by_cases hv : v i = false
      · exact ⟨v, mem_coe.2 (mem_list4.2 ⟨by simp, hv, mem_freeE.2 hf⟩), rfl⟩
      · refine ⟨fl i v, mem_coe.2 (mem_list4.2 ⟨by simp, by rw [fl_same]; simpa using hv, ?_⟩), ?_⟩
        · rw [fl_fl, Sym2.eq_swap]; exact mem_freeE.2 hf
        · simp only [fl_fl]; exact Sym2.eq_swap
    have h3 : regSize (none : Option (Fin n)) = 2 ^ n := by simp [regSize, hdirs]
    rw [h3]
    have h4 : (2 : ℝ) ^ n ≤ 100 * (freeDir M i : ℝ) := by linarith
    have h5 : 2 ^ n ≤ 100 * freeDir M i := by exact_mod_cast h4
    omega
  | some s =>
    have his : i ≠ s := fun h => mem_hdirs.1 hi (by rw [h])
    have h1 : (freeDir M s : ℝ) < (2 : ℝ) ^ n / 100 := hc.2
    have h1' : 100 * freeDir M s < 2 ^ n := by
      have : 100 * (freeDir M s : ℝ) < (2 : ℝ) ^ n := by linarith
      exact_mod_cast this
    have hhalf := two_mul_card_half hi j
    set H := (region (some s) j).filter fun x : V n => x i = false with hH
    have h2 : (H.filter fun x => s(x, fl i x) ∈ M).card ≤ freeDir M s := by
      unfold freeDir Wcount
      refine card_le_card_of_injOn (fun x => s(x, fl s x)) (fun x hx => ?_) ?_
      · have hx' := (mem_filter.1 (mem_coe.1 hx)).2
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨⟨fl_mem_edge s x, fun h => his (matched_unique hM hx' h)⟩, x, rfl⟩
      · intro x hx y hy h
        have hxs : x s = j := mem_region_some.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 hx)).1).1
        have hys : y s = j := mem_region_some.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 hy)).1).1
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · rw [h1, fl_same, hys] at hxs
          cases j <;> simp at hxs
    have h3 : H.filter (fun x => ¬ s(x, fl i x) ∈ M) ⊆ list4 M (some s) j i := by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.1 hx
      obtain ⟨hx, hx''⟩ := mem_filter.1 hx
      exact mem_list4.2 ⟨hx, hx'', mem_freeE.2 ⟨fl_mem_edge i x, hx'⟩⟩
    have h4 := card_filter_add_card_filter_not (s := H) (fun x => s(x, fl i x) ∈ M)
    have h5 := card_le_card h3
    have h6 : 2 * regSize (some s) = 2 ^ n := by
      have hd : (hdirs (some s)).card = n - 1 := by
        have : hdirs (some s) = univ.erase s := by ext i; simp [hdirs, eq_comm]
        rw [this, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
      unfold regSize
      rw [hd, ← pow_succ']
      congr 1
      have := s.2
      omega
    omega

/-! ## Rows are disjoint as sets of positions -/

/-- Positions tested by row `j` of list 2 with index `{x, x^i}`. -/
def line2 (i : Fin n) (x : V n) (j : Fin n) : Finset (V n) := {fl j x, fl i (fl j x)}

/-- Positions tested by row `j` of list 3 with indices `x`, `x^i`, `x^{i'}`. -/
def line3 (i i' : Fin n) (x : V n) (j : Fin n) : Finset (V n) :=
  {fl j (fl i x), fl j x, fl j (fl i' x)}

/-- Positions tested by row `x` of list 4 in direction `i`. -/
def line4 (i : Fin n) (x : V n) : Finset (V n) := {x, fl i x}

lemma line2_coord {i j k : Fin n} {x z : V n} (hz : z ∈ line2 i x j) (hk : k ≠ i) :
    z k = if k = j then !x k else x k := by
  rcases mem_insert.1 hz with rfl | hz
  · rw [fl_apply]; split_ifs with h
    · rw [h]
    · rfl
  · rw [mem_singleton.1 hz, fl_other hk, fl_apply]; split_ifs with h
    · rw [h]
    · rfl

lemma line3_coord {i i' j k : Fin n} {x z : V n} (hz : z ∈ line3 i i' x j) (hk : k ≠ i)
    (hk' : k ≠ i') : z k = if k = j then !x k else x k := by
  simp only [line3, mem_insert, mem_singleton] at hz
  have key : ∀ a : Fin n, k ≠ a → fl j (fl a x) k = if k = j then !x k else x k := by
    intro a ha
    rw [fl_comm, fl_other ha, fl_apply]; split_ifs with h
    · rw [h]
    · rfl
  rcases hz with rfl | rfl | rfl
  · exact key i hk
  · rw [fl_apply]; split_ifs with h
    · rw [h]
    · rfl
  · exact key i' hk'

/-- **The lemma on the lists**: the rows of list 1 are distinct positions. -/
theorem line1_injective (x : V n) : Function.Injective fun i : Fin n => fl i x :=
  fun _ _ h => flip_inj_left h

/-- **The lemma on the lists**: distinct rows of list 2 are disjoint. -/
theorem line2_disjoint {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {i : Fin n} {x : V n}
    {j j' : Fin n} (hj : j ∈ list2 M o i x) (hne : j ≠ j') :
    Disjoint (line2 i x j) (line2 i x j') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h1 := line2_coord hz (mem_list2.1 hj).1
  have h2 := line2_coord hz' (mem_list2.1 hj).1
  rw [if_pos rfl] at h1
  rw [if_neg hne, h1] at h2
  simp at h2

/-- **The lemma on the lists**: distinct rows of list 3 are disjoint. -/
theorem line3_disjoint {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {i i' : Fin n} {x : V n}
    {j j' : Fin n} (hj : j ∈ list3 M o i i' x) (hne : j ≠ j') :
    Disjoint (line3 i i' x j) (line3 i i' x j') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h := mem_list3.1 hj
  have h1 := line3_coord hz h.2.1 h.2.2.1
  have h2 := line3_coord hz' h.2.1 h.2.2.1
  rw [if_pos rfl] at h1
  rw [if_neg hne, h1] at h2
  simp at h2

/-- **The lemma on the lists**: distinct rows of list 4 are disjoint. -/
theorem line4_disjoint {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {b : Bool} {i : Fin n}
    {x y : V n} (hx : x ∈ list4 M o b i) (hy : y ∈ list4 M o b i) (hne : x ≠ y) :
    Disjoint (line4 i x) (line4 i y) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have hxi := (mem_list4.1 hx).2.1
  have hyi := (mem_list4.1 hy).2.1
  simp only [line4, mem_insert, mem_singleton] at hz hz'
  rcases hz with rfl | rfl <;> rcases hz' with h | h
  · exact hne h
  · rw [h, fl_same, hyi] at hxi; simp at hxi
  · rw [← h, fl_same, hxi] at hyi; simp at hyi
  · exact hne (fl_injective i h)

end Combined.Proofs
