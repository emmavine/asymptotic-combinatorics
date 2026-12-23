module

public import RuskeySavage.Statements.ChoiceAndCuts
public import RuskeySavage.Basic.Asymptotics

@[expose] public section

/-!
# The lemma on the neighbors of dispersed centers, and the lemma on scattered vertices

`ToolStars` by degeneracy of the cube around dispersed centres; `ToolSparse` follows.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ}

/-- The neighbours of `w` in the cube. -/
lemma adj_iff_exists (w u : V n) : (Q n).Adj w u ↔ ∃ i, u = fl i w := adj_iff_flip

lemma fl_ne_of_ne {i j : Fin n} (w : V n) (h : fl i w = fl j w) : i = j := by
  by_contra hij
  have := congrFun h i
  simp only [fl, RuskeySavage.flip, Function.update_self, Function.update_of_ne hij] at this
  cases hw : w i <;> simp [hw] at this

/-- Flipping a coordinate where `w` agrees with `w0` increases the distance by one. -/
lemma dist_fl_up {w0 w : V n} {i : Fin n} (h : w i = w0 i) :
    hammingDist w0 (fl i w) = hammingDist w0 w + 1 := by
  unfold hammingDist
  have e : (univ.filter fun k => w0 k ≠ fl i w k) = insert i (univ.filter fun k => w0 k ≠ w k) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, fl, RuskeySavage.flip,
      Function.update_apply]
    by_cases hk : k = i
    · subst hk; simp [h]
    · simp [hk]
  rw [e, card_insert_of_notMem]
  simp [h]

lemma dist_fl_down {w0 w : V n} {i : Fin n} (h : w i ≠ w0 i) :
    hammingDist w0 (fl i w) + 1 = hammingDist w0 w := by
  have h' : (fl i w) i = w0 i := by
    simp only [fl, RuskeySavage.flip, Function.update_self]
    revert h; cases w i <;> cases w0 i <;> simp
  have := dist_fl_up h'
  rwa [show fl i (fl i w) = w from RuskeySavage.flip_flip i w, eq_comm] at this

/-- **One step of the degeneracy argument**: if every vertex of `T` has at least `t` neighbours in `T`,
the spheres of `T` around `w0` grow. -/
lemma sphere_growth (T : Finset (V n)) (w0 : V n) (t : ℝ)
    (hdeg : ∀ w ∈ T, t ≤ ((T.filter fun u => (Q n).Adj w u).card : ℝ)) (k : ℕ) :
    ((T.filter fun w => hammingDist w0 w = k).card : ℝ) * (t - k) ≤
      ((T.filter fun w => hammingDist w0 w = k + 1).card : ℝ) * (k + 1) := by
  classical
  set A := T.filter fun w => hammingDist w0 w = k with hA
  set B := T.filter fun w => hammingDist w0 w = k + 1 with hB
  have h1 : ∀ w ∈ A, t - k ≤ ((B.bipartiteAbove (fun w u => (Q n).Adj w u) w).card : ℝ) := by
    intro w hw
    obtain ⟨hwT, hwk⟩ := mem_filter.1 hw
    set N := T.filter fun u => (Q n).Adj w u with hN
    have hsub : N ⊆ B.bipartiteAbove (fun w u => (Q n).Adj w u) w ∪
        (univ.filter fun i => w i ≠ w0 i).image (fun i => fl i w) := by
      intro u hu
      obtain ⟨huT, hadj⟩ := mem_filter.1 hu
      obtain ⟨i, rfl⟩ := (adj_iff_exists _ _).1 hadj
      by_cases h : w i = w0 i
      · refine mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨huT, ?_⟩, hadj⟩)
        rw [dist_fl_up h, hwk]
      · exact mem_union_right _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    have hdown : (univ.filter fun i => w i ≠ w0 i).card = k := by
      rw [← hwk]; unfold hammingDist
      congr 1; ext i; simp [ne_comm]
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    have h3 : N.card ≤ (B.bipartiteAbove (fun w u => (Q n).Adj w u) w).card + k :=
      h2.trans (Nat.add_le_add_left (card_image_le.trans hdown.le) _)
    have h4 : (N.card : ℝ) ≤ ((B.bipartiteAbove (fun w u => (Q n).Adj w u) w).card : ℝ) + k := by
      exact_mod_cast h3
    have := hdeg w hwT
    rw [← hN] at this
    linarith
  have h5 : ∀ u ∈ B, ((A.bipartiteBelow (fun w u => (Q n).Adj w u) u).card : ℝ) ≤ k + 1 := by
    intro u hu
    obtain ⟨-, huk⟩ := mem_filter.1 hu
    have hsub : A.bipartiteBelow (fun w u => (Q n).Adj w u) u ⊆
        (univ.filter fun i => u i ≠ w0 i).image (fun i => fl i u) := by
      intro w hw
      obtain ⟨hwA, hadj⟩ := mem_filter.1 hw
      obtain ⟨i, rfl⟩ := (adj_iff_exists _ _).1 hadj.symm
      refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, fun h => ?_⟩, rfl⟩
      have h1 := dist_fl_up (w0 := w0) h
      have h2 := (mem_filter.1 hwA).2
      omega
    have hdown : (univ.filter fun i => u i ≠ w0 i).card = k + 1 := by
      rw [← huk]; unfold hammingDist
      congr 1; ext i; simp [ne_comm]
    exact_mod_cast (card_le_card hsub).trans (card_image_le.trans hdown.le)
  have h6 := card_nsmul_le_sum A (fun w => ((B.bipartiteAbove (fun w u => (Q n).Adj w u) w).card : ℝ))
    (t - k) h1
  have h7 := sum_le_card_nsmul B
    (fun u => ((A.bipartiteBelow (fun w u => (Q n).Adj w u) u).card : ℝ)) (k + 1) h5
  rw [nsmul_eq_mul] at h6 h7
  have h8 : ∑ w ∈ A, ((B.bipartiteAbove (fun w u => (Q n).Adj w u) w).card : ℝ) =
      ∑ u ∈ B, ((A.bipartiteBelow (fun w u => (Q n).Adj w u) u).card : ℝ) := by
    exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun w u => (Q n).Adj w u) (s := A) (t := B)
  linarith

/-- Iterated growth. -/
lemma sphere_large (T : Finset (V n)) (w0 : V n) (hw0 : w0 ∈ T) (t : ℝ)
    (hdeg : ∀ w ∈ T, t ≤ ((T.filter fun u => (Q n).Adj w u).card : ℝ)) (j : ℕ) (hj : (j : ℝ) ≤ t) :
    ∀ k ≤ j, (t - j) ^ k ≤
      ((T.filter fun w => hammingDist w0 w = k).card : ℝ) * k.factorial := by
  intro k
  induction k with
  | zero =>
    intro _
    have : w0 ∈ T.filter fun w => hammingDist w0 w = 0 :=
      mem_filter.2 ⟨hw0, hammingDist_self _⟩
    have h := card_pos.2 ⟨w0, this⟩
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact_mod_cast h
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := sphere_growth T w0 t hdeg k
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
    have h3 : (t - j) ^ (k + 1) ≤
        (((T.filter fun w => hammingDist w0 w = k).card : ℝ) * k.factorial) * (t - k) := by
      rw [pow_succ]
      exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) k.factorial)
    rw [Nat.factorial_succ]
    push_cast
    nlinarith

/-- Peeling: a degenerate family of vertices can attribute to each centre its earlier neighbours. -/
lemma peel (S : Finset (V n)) (Al : V n → Finset (V n)) (t : ℝ) (ht : 0 < t) (U : Finset (V n))
    (hAl : ∀ v ∈ S, ∀ u ∈ Al v, (Q n).Adj v u)
    (hdeg : ∀ T ⊆ U, T.Nonempty → ∃ w ∈ T, ((T.filter fun u => (Q n).Adj w u).card : ℝ) < t) :
    ∀ T ⊆ U, ∃ At : V n → Finset (V n),
      (∀ v, At v ⊆ T) ∧ (∀ v ∈ S, At v ⊆ Al v) ∧ (∀ v ∉ S ∩ T, At v = ∅) ∧
      (∀ v ∈ S ∩ T, (((Al v ∩ T) \ At v).card : ℝ) < t) ∧
      ∀ u, (((S ∩ T).filter fun v => u ∈ At v).card : ℝ) < t := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTU
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp, fun u => by simpa using ht⟩
    obtain ⟨w, hwT, hwd⟩ := hdeg T hTU hne
    obtain ⟨At, h1, h2, h3, h4, h5⟩ := ih (T.erase w) (erase_ssubset hwT)
      ((erase_subset _ _).trans hTU)
    set At' : V n → Finset (V n) := fun v =>
      if v ∈ S ∩ T.erase w ∧ w ∈ Al v then insert w (At v) else At v with hAt'
    have hsub' : ∀ v, At v ⊆ At' v := fun v => by
      simp only [hAt']; split_ifs
      exacts [subset_insert _ _, Subset.rfl]
    have hmem : ∀ v u, u ∈ At' v → u ∈ At v ∨ (u = w ∧ v ∈ S ∩ T.erase w ∧ w ∈ Al v) := by
      intro v u hu
      simp only [hAt'] at hu
      split_ifs at hu with h
      · rcases mem_insert.1 hu with rfl | hu
        exacts [Or.inr ⟨rfl, h⟩, Or.inl hu]
      · exact Or.inl hu
    refine ⟨At', fun v u hu => ?_, fun v hv u hu => ?_, fun v hv => ?_, fun v hv => ?_,
      fun u => ?_⟩
    · rcases hmem v u hu with h | ⟨rfl, -⟩
      exacts [mem_of_mem_erase (h1 v h), hwT]
    · rcases hmem v u hu with h | ⟨rfl, -, h⟩
      exacts [h2 v hv h, h]
    · have h6 : v ∉ S ∩ T.erase w := fun h =>
        hv (inter_subset_inter_left (erase_subset _ _) h)
      simp only [hAt', h6, false_and, if_false]
      exact h3 v h6
    · by_cases hvw : v = w
      · have h6 : (Al v ∩ T) \ At' v ⊆ T.filter fun u => (Q n).Adj w u := by
          intro u hu
          obtain ⟨hu1, -⟩ := mem_sdiff.1 hu
          obtain ⟨hu2, hu3⟩ := mem_inter.1 hu1
          exact mem_filter.2 ⟨hu3, hvw ▸ hAl v (mem_inter.1 hv).1 u hu2⟩
        have h7 : (((Al v ∩ T) \ At' v).card : ℝ) ≤ (T.filter fun u => (Q n).Adj w u).card := by
          exact_mod_cast card_le_card h6
        linarith
      have hv' : v ∈ S ∩ T.erase w :=
        mem_inter.2 ⟨(mem_inter.1 hv).1, mem_erase.2 ⟨hvw, (mem_inter.1 hv).2⟩⟩
      have h6 : (Al v ∩ T) \ At' v ⊆ (Al v ∩ T.erase w) \ At v := by
        intro u hu
        obtain ⟨hu1, hu4⟩ := mem_sdiff.1 hu
        obtain ⟨hu2, hu3⟩ := mem_inter.1 hu1
        refine mem_sdiff.2 ⟨mem_inter.2 ⟨hu2, mem_erase.2 ⟨fun h => hu4 ?_, hu3⟩⟩,
          fun h => hu4 (hsub' v h)⟩
        subst h
        simp only [hAt', hv', hu2, and_self, if_true]
        exact mem_insert_self _ _
      exact lt_of_le_of_lt (Nat.cast_le.2 (card_le_card h6)) (h4 v hv')
    · by_cases huw : u = w
      · have h6 : (S ∩ T).filter (fun v => u ∈ At' v) ⊆ T.filter fun x => (Q n).Adj w x := by
          intro v hv
          obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
          rcases hmem v u hv2 with h | ⟨-, h, hw⟩
          · exact absurd (huw ▸ h1 v h) (notMem_erase _ _)
          · exact mem_filter.2 ⟨mem_of_mem_erase (mem_inter.1 h).2,
              (hAl v (mem_inter.1 h).1 w hw).symm⟩
        have h7 : (((S ∩ T).filter fun v => u ∈ At' v).card : ℝ) ≤
            (T.filter fun x => (Q n).Adj w x).card := by exact_mod_cast card_le_card h6
        linarith
      have h6 : (S ∩ T).filter (fun v => u ∈ At' v) ⊆
          (S ∩ T.erase w).filter (fun v => u ∈ At v) := by
        intro v hv
        obtain ⟨-, hv2⟩ := mem_filter.1 hv
        rcases hmem v u hv2 with h | ⟨h, -⟩
        swap
        · exact absurd h huw
        refine mem_filter.2 ⟨?_, h⟩
        by_contra hc
        rw [h3 v hc] at h
        simp at h
      exact lt_of_le_of_lt (Nat.cast_le.2 (card_le_card h6)) (h5 u)

/-- **The lemma on the neighbors of dispersed centers.** -/
theorem toolStars : ToolStars := by
  classical
  intro c C hc hC
  set H : ℕ := ⌈8 * (C + 2)⌉₊ + 2 with hH
  set j : ℕ := ⌈8 * (C + 2)⌉₊ + 1 with hj
  have hjC : C + 2 ≤ (j : ℝ) / 8 := by
    have h1 := Nat.le_ceil (8 * (C + 2))
    have h2 : (⌈8 * (C + 2)⌉₊ : ℝ) ≤ j := by exact_mod_cast (show ⌈8 * (C + 2)⌉₊ ≤ j by omega)
    linarith
  set F : ℝ := 2 ^ j * j.factorial with hF
  have hF0 : 0 < F := by positivity
  have ev : ∀ᶠ n : ℕ in atTop, 2 * j + 1 ≤ (n : ℝ) ^ (1 / 8 : ℝ) ∧
      (n : ℝ) ^ (1 / 8 : ℝ) ≤ c / 4 * n ∧ 3 * F < n := by
    have t8 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [t8.eventually_ge_atTop (2 * j + 1),
      eventually_rpow_le (c := c / 4) (α := 1 / 8) (β := 1) (by positivity) (by norm_num),
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (3 * F)] with n h1 h2 h3
    rw [Real.rpow_one] at h2
    exact ⟨h1, h2, h3⟩
  obtain ⟨n₀, h₀⟩ := exists_forall_ge ev
  refine ⟨max n₀ 1, fun n hn S Al hAl hloc => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h₀ n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set t : ℝ := (n : ℝ) ^ (1 / 8 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hn0 _
  set U : Finset (V n) := S ∪ S.biUnion Al with hU
  have hadj : ∀ v ∈ S, ∀ u ∈ Al v, (Q n).Adj v u := fun v hv => (hAl v hv).1
  have hdeg : ∀ T ⊆ U, T.Nonempty →
      ∃ w ∈ T, ((T.filter fun u => (Q n).Adj w u).card : ℝ) < t := by
    intro T hTU ⟨w0, hw0⟩
    by_contra hcon
    push Not at hcon
    have hjt : (j : ℝ) ≤ t := by
      have : (0:ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have h1 := sphere_large T w0 hw0 t hcon j hjt j le_rfl
    set L := T.filter fun w => hammingDist w0 w = j with hL
    -- every vertex of the sphere is within distance one of a centre of the ball of radius `j + 1`
    set Sb := S ∩ ball w0 H with hSb
    have h2 : L ⊆ Sb.biUnion (fun v => insert v (univ.image fun i => fl i v)) := by
      intro w hw
      obtain ⟨hwT, hwd⟩ := mem_filter.1 hw
      have hball : ∀ v : V n, hammingDist w v ≤ 1 → v ∈ ball w0 H := fun v hv => by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have := hammingDist_triangle w0 w v
        omega
      refine mem_biUnion.2 ?_
      rcases mem_union.1 (hTU hwT) with h | h
      · exact ⟨w, mem_inter.2 ⟨h, hball w (by simp)⟩, mem_insert_self _ _⟩
      · obtain ⟨v, hv, hwv⟩ := mem_biUnion.1 h
        obtain ⟨i, hi⟩ := (adj_iff_exists _ _).1 (hadj v hv w hwv)
        have hvw : v = fl i w := by rw [hi]; exact (RuskeySavage.flip_flip i v).symm
        refine ⟨v, mem_inter.2 ⟨hv, hball v ?_⟩, mem_insert_of_mem (mem_image.2 ⟨i, mem_univ _, hi.symm⟩)⟩
        have h3 := dist_fl_up (w0 := w) (w := w) (i := i) rfl
        rw [← hvw, hammingDist_self] at h3
        omega
    have h3 : (L.card : ℝ) ≤ Sb.card * (n + 1) := by
      have h4 := (card_le_card h2).trans (card_biUnion_le_card_mul Sb _ (n + 1) fun v _ => by
        refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
        simp)
      exact_mod_cast h4
    have h5 : (L.card : ℝ) ≤ 3 * (n : ℝ) ^ (C + 1) := by
      have h6 : (Sb.card : ℝ) ≤ (n : ℝ) ^ C := hloc w0
      have h7 : (n : ℝ) + 1 ≤ 3 * n := by
        have : (1:ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have h8 := mul_le_mul h6 h7 (by positivity) (by positivity)
      rw [Real.rpow_add hn0, Real.rpow_one]
      linarith
    have h9 : (t / 2) ^ j ≤ (t - j) ^ j := by
      refine pow_le_pow_left₀ (by positivity) ?_ j
      linarith
    have h10 : (n : ℝ) ^ (C + 2) ≤ t ^ j := by
      rw [ht, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) j, ← Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    have h11 : t ^ j ≤ (L.card : ℝ) * F := by
      have h12 := h9.trans h1
      rw [div_pow, div_le_iff₀ (by positivity)] at h12
      rw [hF]; linarith
    have h13 := h10.trans (h11.trans (mul_le_mul_of_nonneg_right h5 hF0.le))
    have h14 : (n : ℝ) ^ (C + 2) = n * (n : ℝ) ^ (C + 1) := by
      rw [show C + 2 = 1 + (C + 1) by ring, Real.rpow_add hn0 1, Real.rpow_one]
    have h15 := mul_lt_mul_of_pos_right e3 (Real.rpow_pos_of_pos hn0 (C + 1))
    nlinarith
  obtain ⟨At, -, h2, -, h4, h5⟩ := peel S Al t ht0 U hadj hdeg U Subset.rfl
  refine ⟨At, fun v hv => ⟨h2 v hv, ?_⟩, fun u => ?_⟩
  · have hAlU : Al v ∩ U = Al v := by
      refine inter_eq_left.2 fun u hu => mem_union_right _ (mem_biUnion.2 ⟨v, hv, hu⟩)
    have h6 := h4 v (mem_inter.2 ⟨hv, mem_union_left _ hv⟩)
    rw [hAlU] at h6
    have h7 := card_sdiff_add_card_eq_card (h2 v hv)
    have h8 : (((Al v) \ At v).card : ℝ) + (At v).card = (Al v).card := by exact_mod_cast h7
    have := (hAl v hv).2
    linarith
  · have h6 : S ∩ U = S := inter_eq_left.2 subset_union_left
    have h7 := h5 u
    rw [h6] at h7
    exact h7

end Combined.Flow
