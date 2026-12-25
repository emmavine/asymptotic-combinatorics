module

public import BoundedDegree.Defs
public import OneFactorizations.Defs

@[expose] public section

-- Adapted from `DenseHost/Reference/Bregman.lean` (see NOTICE).

/-!
# Brégman's inequality and the bound of Kahn–Lovász

A `j`-regular graph on `2n` vertices has at most `(j!)^(n/j)` perfect matchings (used in Section 10, Lemma 10.1).
-/

namespace BoundedDegree.Local

open Finset Equiv OneFactorizations
open scoped Classical

noncomputable section

variable {N : ℕ}

/-! ## The sequential choice -/

/-- The number of values still available for the row `i`. -/
def avail (A : Fin N → Finset (Fin N)) (i : Fin N) (U : Finset (Fin N)) : ℕ := (A i \ U).card

/-- The probability that the sequential uniform choice along the list of rows produces `s`. -/
def wseq (A : Fin N → Finset (Fin N)) (s : Perm (Fin N)) : List (Fin N) → Finset (Fin N) → ℝ
  | [], _ => 1
  | i :: l, U => ((avail A i U : ℝ))⁻¹ * wseq A s l (insert (s i) U)

lemma wseq_nonneg (A : Fin N → Finset (Fin N)) (s : Perm (Fin N)) :
    ∀ l U, 0 ≤ wseq A s l U
  | [], _ => zero_le_one
  | _ :: l, _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (wseq_nonneg A s l _)

lemma sum_wseq_le (A : Fin N → Finset (Fin N)) : ∀ (l : List (Fin N)), l.Nodup → ∀ (U : Finset (Fin N))
    (S : Finset (Perm (Fin N))), (∀ s ∈ S, ∀ i ∈ l, s i ∈ A i \ U) → (∀ s ∈ S, ∀ t ∈ S, ∀ i, i ∉ l → s i = t i) →
      ∑ s ∈ S, wseq A s l U ≤ 1 := by
  intro l
  induction l with
  | nil =>
    intro _ U S _ h2
    simp only [wseq, sum_const, nsmul_eq_mul, mul_one]
    have : S.card ≤ 1 := card_le_one.2 fun s hs t ht => Equiv.ext fun i => h2 s hs t ht i (by simp)
    exact_mod_cast this
  | cons i l ih =>
    intro hnd U S h1 h2
    obtain ⟨hil, hl⟩ := List.nodup_cons.1 hnd
    have hmap : ∀ s ∈ S, s i ∈ A i \ U := fun s hs => h1 s hs i (List.mem_cons_self ..)
    have hfib : ∀ c ∈ A i \ U, ∑ s ∈ S.filter (fun s => s i = c), wseq A s (i :: l) U ≤ (avail A i U : ℝ)⁻¹ := by
      intro c _
      have e : ∑ s ∈ S.filter (fun s => s i = c), wseq A s (i :: l) U =
          (avail A i U : ℝ)⁻¹ * ∑ s ∈ S.filter (fun s => s i = c), wseq A s l (insert c U) := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs => ?_
        rw [wseq, (mem_filter.1 hs).2]
      rw [e]
      refine mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg _)) (ih hl _ _ ?_ ?_)
      · intro s hs k hk
        obtain ⟨hsS, hsc⟩ := mem_filter.1 hs
        obtain ⟨hA, hU⟩ := mem_sdiff.1 (h1 s hsS k (List.mem_cons_of_mem _ hk))
        refine mem_sdiff.2 ⟨hA, fun h => ?_⟩
        rcases mem_insert.1 h with h | h
        · rw [← hsc] at h
          exact hil (s.injective h ▸ hk)
        · exact hU h
      · intro s hs t ht k hk
        obtain ⟨hsS, hsc⟩ := mem_filter.1 hs
        obtain ⟨htS, htc⟩ := mem_filter.1 ht
        by_cases hki : k = i
        · rw [hki, hsc, htc]
        · exact h2 s hsS t htS k (by simp [hki, hk])
    rw [← sum_fiberwise_of_maps_to hmap]
    refine (sum_le_sum hfib).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_inv_le_one

/-! ## Orderings of the rows -/

/-- The list of rows in the order `τ`. -/
def rows (τ : Perm (Fin N)) : List (Fin N) := (List.finRange N).map τ.symm

/-- The rows of `C` which do not precede `i` in the order `τ`. -/
def later (τ : Perm (Fin N)) (C : Finset (Fin N)) (i : Fin N) : Finset (Fin N) := C.filter fun k => τ i ≤ τ k

lemma wseq_eq_prod (A : Fin N → Finset (Fin N)) (s : Perm (Fin N)) (R : Fin N → ℕ) :
    ∀ (l : List (Fin N)) (U : Finset (Fin N)),
      (∀ (l1 : List (Fin N)) i l2, l = l1 ++ i :: l2 → avail A i (U ∪ (l1.map s).toFinset) = R i) →
      wseq A s l U = (l.map fun i => (R i : ℝ)⁻¹).prod := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons i l ih =>
    intro U h
    have h0 := h [] i l rfl
    simp only [List.map_nil, List.toFinset_nil, union_empty] at h0
    rw [wseq, List.map_cons, List.prod_cons, h0, ih]
    intro l1 k l2 hl
    have := h (i :: l1) k l2 (by rw [hl]; rfl)
    rw [List.map_cons, List.toFinset_cons, union_insert] at this
    rwa [insert_union]

/-- The number of values available when the row `i` is reached. -/
def Rcount (A : Fin N → Finset (Fin N)) (s τ : Perm (Fin N)) (i : Fin N) : ℕ :=
  (later τ (univ.filter fun k => s k ∈ A i) i).card

lemma wseq_rows (A : Fin N → Finset (Fin N)) (s τ : Perm (Fin N)) :
    wseq A s (rows τ) ∅ = ∏ i, (Rcount A s τ i : ℝ)⁻¹ := by
  have hnd : (rows τ).Nodup := (List.nodup_finRange N).map τ.symm.injective
  have hsorted : (rows τ).Pairwise fun a b => τ a < τ b := by
    unfold rows
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange N).imp fun h => by simpa using h
  have hall : ∀ k, k ∈ rows τ := fun k =>
    List.mem_map.2 ⟨τ k, List.mem_finRange _, τ.symm_apply_apply k⟩
  rw [wseq_eq_prod A s (Rcount A s τ)]
  · rw [← List.prod_toFinset _ hnd]
    refine prod_congr ?_ fun _ _ => rfl
    exact eq_univ_of_forall fun k => List.mem_toFinset.2 (hall k)
  · intro l1 i l2 hl
    rw [empty_union]
    have hbefore : ∀ k, k ∈ l1 ↔ τ k < τ i := by
      intro k
      rw [hl, List.pairwise_append] at hsorted
      obtain ⟨-, h2, h3⟩ := hsorted
      refine ⟨fun hk => h3 k hk i (List.mem_cons_self ..), fun hk => ?_⟩
      have := hall k
      rw [hl] at this
      rcases List.mem_append.1 this with h | h
      · exact h
      rcases List.mem_cons.1 h with h | h
      · exact absurd hk (h ▸ lt_irrefl _)
      · exact absurd ((List.pairwise_cons.1 h2).1 k h) (not_lt.2 hk.le)
    unfold avail Rcount later
    refine (card_bij (fun k _ => s k) (fun k hk => ?_) (fun a _ b _ h => s.injective h) fun c hc => ?_).symm
    · obtain ⟨h1, h2⟩ := mem_filter.1 hk
      refine mem_sdiff.2 ⟨(mem_filter.1 h1).2, fun h => ?_⟩
      obtain ⟨k', hk', he⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact absurd ((hbefore k).1 (s.injective he ▸ hk')) (not_lt.2 h2)
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hc
      refine ⟨s.symm c, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by simpa using h1⟩, ?_⟩, s.apply_symm_apply c⟩
      refine not_lt.1 fun h => h2 (List.mem_toFinset.2 (List.mem_map.2 ⟨s.symm c, ?_, s.apply_symm_apply c⟩))
      exact (hbefore _).2 h

/-! ## The average over the orderings -/

/-- In a finite set of `r` distinct keys the numbers of keys above each are `1, ..., r`. -/
lemma sum_log_rank (τ : Perm (Fin N)) (C : Finset (Fin N)) :
    ∑ i ∈ C, Real.log (later τ C i).card = Real.log (C.card.factorial) := by
  induction h : C.card generalizing C with
  | zero =>
    rw [card_eq_zero.1 h]; simp
  | succ r ih =>
    have hne : C.Nonempty := card_pos.1 (by omega)
    obtain ⟨m, hm, hmin⟩ := exists_min_image C τ hne
    have hlm : later τ C m = C := filter_true_of_mem fun k hk => hmin k hk
    have hrest : ∀ i ∈ C.erase m, later τ C i = later τ (C.erase m) i := by
      intro i hi
      obtain ⟨hne', hiC⟩ := mem_erase.1 hi
      ext k
      simp only [later, mem_filter, mem_erase]
      refine ⟨fun ⟨hk, hle⟩ => ⟨⟨fun e => hne' ?_, hk⟩, hle⟩, fun ⟨⟨_, hk⟩, hle⟩ => ⟨hk, hle⟩⟩
      exact τ.injective (le_antisymm (e ▸ hle) (hmin i hiC))
    have hc : (C.erase m).card = r := by rw [card_erase_of_mem hm]; omega
    rw [← add_sum_erase C _ hm, hlm, h, sum_congr rfl fun i hi => by rw [hrest i hi], ih _ hc,
      Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma sum_orders (C : Finset (Fin N)) (i : Fin N) (hi : i ∈ C) :
    (C.card : ℝ) * ∑ τ : Perm (Fin N), Real.log (later τ C i).card =
      (Fintype.card (Perm (Fin N))) * Real.log (C.card.factorial) := by
  have hsym : ∀ k ∈ C, ∑ τ : Perm (Fin N), Real.log (later τ C k).card =
      ∑ τ : Perm (Fin N), Real.log (later τ C i).card := by
    intro k hk
    refine Fintype.sum_equiv (Equiv.mulRight (swap i k)) _ _ fun τ => ?_
    have hmem : ∀ x ∈ C, swap i k x ∈ C := by
      intro x hx
      rw [swap_apply_def]
      split_ifs <;> assumption
    have : (later τ C k).card = (later (τ * swap i k) C i).card := by
      refine card_bij (fun x _ => swap i k x) (fun x hx => ?_) (fun a _ b _ h => (swap i k).injective h)
        fun y hy => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hmem x h1, ?_⟩
        simpa [Perm.mul_apply] using h2
      · obtain ⟨h1, h2⟩ := mem_filter.1 hy
        refine ⟨swap i k y, mem_filter.2 ⟨hmem y h1, ?_⟩, swap_apply_self _ _ _⟩
        simpa [Perm.mul_apply] using h2
    simp only [coe_mulRight]
    rw [this]
  have h1 : ∑ k ∈ C, ∑ τ : Perm (Fin N), Real.log (later τ C k).card =
      (C.card : ℝ) * ∑ τ : Perm (Fin N), Real.log (later τ C i).card := by
    rw [sum_congr rfl hsym, sum_const, nsmul_eq_mul]
  rw [← h1, sum_comm, sum_congr rfl fun τ _ => sum_log_rank τ C, sum_const, card_univ, nsmul_eq_mul]

/-- **Brégman's inequality.** -/
theorem bregman (A : Fin N → Finset (Fin N)) (S : Finset (Perm (Fin N))) (hS : ∀ s ∈ S, ∀ i, s i ∈ A i)
    (hne : S.Nonempty) :
    Real.log S.card ≤ ∑ i, Real.log ((A i).card.factorial) / (A i).card := by
  have hScard : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 hne
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (Fintype.card (Perm (Fin N)) : ℝ) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; exact_mod_cast Fintype.card_pos
  have hR0 : ∀ s ∈ S, ∀ (τ : Perm (Fin N)) i, (0 : ℝ) < Rcount A s τ i := by
    intro s hs τ i
    have : 0 < Rcount A s τ i :=
      card_pos.2 ⟨i, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hS s hs i⟩, le_rfl⟩⟩
    exact_mod_cast this
  -- one ordering
  have one : ∀ τ : Perm (Fin N), (S.card : ℝ) * Real.log S.card ≤ ∑ s ∈ S, ∑ i, Real.log (Rcount A s τ i) := by
    intro τ
    have hsum : ∑ s ∈ S, ∏ i, (Rcount A s τ i : ℝ)⁻¹ ≤ 1 := by
      simp only [← wseq_rows]
      refine sum_wseq_le A (rows τ) ((List.nodup_finRange N).map τ.symm.injective) ∅ S (fun s hs i _ => ?_)
        fun s _ t _ i hi => absurd (List.mem_map.2 ⟨τ i, List.mem_finRange _, τ.symm_apply_apply i⟩) hi
      rw [sdiff_empty]; exact hS s hs i
    have hpos : ∀ s ∈ S, (0 : ℝ) < ∏ i, (Rcount A s τ i : ℝ)⁻¹ := fun s hs =>
      prod_pos fun i _ => inv_pos.2 (hR0 s hs τ i)
    have hlog : ∀ s ∈ S, Real.log (S.card * ∏ i, (Rcount A s τ i : ℝ)⁻¹) =
        Real.log S.card - ∑ i, Real.log (Rcount A s τ i) := by
      intro s hs
      rw [Real.log_mul hScard.ne' (hpos s hs).ne', Real.log_prod fun i _ => (inv_pos.2 (hR0 s hs τ i)).ne']
      simp only [Real.log_inv, sum_neg_distrib, ← sub_eq_add_neg]
    have h1 : ∑ s ∈ S, (Real.log S.card - ∑ i, Real.log (Rcount A s τ i)) ≤
        ∑ s ∈ S, (S.card * ∏ i, (Rcount A s τ i : ℝ)⁻¹ - 1) := by
      refine sum_le_sum fun s hs => ?_
      rw [← hlog s hs]
      exact Real.log_le_sub_one_of_pos (mul_pos hScard (hpos s hs))
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      ← mul_sum] at h1
    have h2 := mul_le_of_le_one_right hScard.le hsum
    linarith
  -- average
  have h2 : T * ((S.card : ℝ) * Real.log S.card) ≤
      ∑ s ∈ S, ∑ i, ∑ τ : Perm (Fin N), Real.log (Rcount A s τ i) := by
    have h := sum_le_sum (s := (univ : Finset (Perm (Fin N)))) fun τ _ => one τ
    rw [sum_const, card_univ, nsmul_eq_mul, ← hT, sum_comm] at h
    refine h.trans_eq (sum_congr rfl fun s _ => sum_comm)
  have h3 : ∀ s ∈ S, ∀ i, ∑ τ : Perm (Fin N), Real.log (Rcount A s τ i) =
      T * (Real.log ((A i).card.factorial) / (A i).card) := by
    intro s hs i
    set C := univ.filter fun k => s k ∈ A i with hC
    have hiC : i ∈ C := mem_filter.2 ⟨mem_univ _, hS s hs i⟩
    have hcard : C.card = (A i).card := by
      refine card_bij (fun k _ => s k) (fun k hk => (mem_filter.1 hk).2) (fun a _ b _ h => s.injective h)
        fun c hc => ⟨s.symm c, mem_filter.2 ⟨mem_univ _, by simpa using hc⟩, s.apply_symm_apply c⟩
    have h := sum_orders C i hiC
    rw [hcard, ← hT] at h
    have hr : (0 : ℝ) < (A i).card := by
      rw [← hcard]; exact_mod_cast card_pos.2 ⟨i, hiC⟩
    rw [← mul_div_assoc, eq_div_iff hr.ne', mul_comm]
    exact h
  have h4 : ∑ s ∈ S, ∑ i, ∑ τ : Perm (Fin N), Real.log (Rcount A s τ i) =
      T * ((S.card : ℝ) * ∑ i, Real.log ((A i).card.factorial) / (A i).card) := by
    rw [sum_congr rfl fun s hs => sum_congr rfl fun i _ => h3 s hs i, sum_const, nsmul_eq_mul, ← mul_sum]
    ring
  rw [h4] at h2
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h2 hT0) hScard

/-! ## Two matchings make a permutation -/

section Pairs

variable (a b : Perm (Fin N))

/-- The orbit of `v` under the group generated by two involutions. -/
def orb (v : Fin N) : Finset (Fin N) := univ.filter fun w => (b * a).SameCycle v w ∨ (b * a).SameCycle (a v) w

lemma self_mem_orb (v : Fin N) : v ∈ orb a b v := mem_filter.2 ⟨mem_univ _, Or.inl (Perm.SameCycle.refl _ _)⟩

/-- The least vertex of the orbit. -/
def rt (v : Fin N) : Fin N := (orb a b v).min' ⟨v, self_mem_orb a b v⟩

/-- `a` on the even positions of the orbit, `b` on the others. -/
def alt (v : Fin N) : Fin N := if (b * a).SameCycle (rt a b v) v then a v else b v

variable {a b}

lemma conj_zpow (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (k : ℤ) (x : Fin N) :
    a (((b * a) ^ k) x) = ((b * a) ^ (-k)) (a x) := by
  have h : a * (b * a) * a⁻¹ = (b * a)⁻¹ := by
    have ha1 : a⁻¹ = a := inv_eq_of_mul_eq_one_left (Equiv.ext ha)
    have hb1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left (Equiv.ext hb)
    rw [mul_inv_rev, ha1, hb1, ← mul_assoc, mul_assoc (a * b), show a * a = 1 from Equiv.ext ha, mul_one]
  have h2 := _root_.conj_zpow (i := k) (a := a) (b := b * a)
  rw [h, inv_zpow'] at h2
  have h3 := congrFun (congrArg DFunLike.coe h2) (a x)
  rw [h3, Perm.mul_apply, Perm.mul_apply, show a⁻¹ (a x) = x from a.symm_apply_apply x]

/-- The two halves of an orbit are disjoint. -/
lemma not_same (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (haf : ∀ x, a x ≠ x) (hbf : ∀ x, b x ≠ x)
    (x : Fin N) : ¬(b * a).SameCycle x (a x) := by
  rintro ⟨k, hk⟩
  obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' k
  · apply haf (((b * a) ^ l) x)
    rw [conj_zpow ha hb, ← hk, ← Perm.mul_apply, ← zpow_add]
    congr 2
    ring_nf
  · set y := ((b * a) ^ l) x with hy
    apply hbf (a y)
    have h1 : ((b * a) ^ (l + 1)) x = a y := by
      rw [hy, conj_zpow ha hb, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2
      ring_nf
    change (b * a) y = a y
    rw [← h1, hy, add_comm, zpow_one_add]
    rfl

lemma orb_a (ha : ∀ x, a (a x) = x) (v : Fin N) : orb a b (a v) = orb a b v := by
  unfold orb
  refine filter_congr fun w _ => ?_
  rw [ha, or_comm]

lemma sameCycle_b (ha : ∀ x, a (a x) = x) (v : Fin N) : (b * a).SameCycle (a v) (b v) := by
  have : (b * a) (a v) = b v := by rw [Perm.mul_apply, ha]
  rw [← this]
  exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)

lemma sameCycle_a (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) {v u : Fin N} (h : (b * a).SameCycle v u) :
    (b * a).SameCycle (a v) (a u) := by
  obtain ⟨k, rfl⟩ := h
  rw [conj_zpow ha hb]
  exact Perm.sameCycle_zpow_right.2 (Perm.SameCycle.refl _ _)

lemma orb_cycle (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) {v u : Fin N} (h : (b * a).SameCycle v u) :
    orb a b u = orb a b v := by
  have h2 := sameCycle_a ha hb h
  unfold orb
  refine filter_congr fun w _ => or_congr ?_ ?_
  · exact ⟨fun k => h.trans k, fun k => h.symm.trans k⟩
  · exact ⟨fun k => h2.trans k, fun k => h2.symm.trans k⟩

lemma orb_b (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (v : Fin N) : orb a b (b v) = orb a b v := by
  rw [orb_cycle ha hb (sameCycle_b ha v), orb_a ha]

lemma orb_alt (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (v : Fin N) : orb a b (alt a b v) = orb a b v := by
  unfold alt
  split_ifs
  · exact orb_a ha v
  · exact orb_b ha hb v

lemma rt_alt (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (v : Fin N) : rt a b (alt a b v) = rt a b v := by
  unfold rt
  simp only [orb_alt ha hb]

lemma rt_side (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (v : Fin N)
    (h : ¬(b * a).SameCycle (rt a b v) v) : (b * a).SameCycle (a (rt a b v)) v := by
  have hm : rt a b v ∈ orb a b v := min'_mem _ _
  rcases (mem_filter.1 hm).2 with h1 | h1
  · exact absurd h1.symm h
  · have h2 := sameCycle_a ha hb h1
    rw [ha] at h2
    exact h2.symm

/-- On the side of the root `alt` is `a` and leaves this side; on the other it is `b` and comes back. -/
lemma alt_side (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (haf : ∀ x, a x ≠ x) (hbf : ∀ x, b x ≠ x)
    (v : Fin N) : (b * a).SameCycle (rt a b v) (alt a b v) ↔ ¬(b * a).SameCycle (rt a b v) v := by
  unfold alt
  by_cases h : (b * a).SameCycle (rt a b v) v
  · rw [if_pos h]
    refine iff_of_false (fun h' => ?_) (not_not_intro h)
    exact not_same ha hb haf hbf v (h.symm.trans h')
  · rw [if_neg h]
    have h1 := sameCycle_a ha hb (rt_side ha hb v h)
    rw [ha] at h1
    exact iff_of_true (h1.trans (sameCycle_b ha v)) h

lemma alt_injective (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (haf : ∀ x, a x ≠ x) (hbf : ∀ x, b x ≠ x) :
    Function.Injective (alt a b) := by
  intro v w h
  have hr : rt a b v = rt a b w := by rw [← rt_alt ha hb v, h, rt_alt ha hb w]
  have hiff : (b * a).SameCycle (rt a b v) v ↔ (b * a).SameCycle (rt a b w) w := by
    rw [← not_iff_not, ← alt_side ha hb haf hbf v, ← alt_side ha hb haf hbf w, hr, h]
  unfold alt at h
  by_cases hv : (b * a).SameCycle (rt a b v) v
  · rw [if_pos hv, if_pos (hiff.1 hv)] at h
    exact a.injective h
  · rw [if_neg hv, if_neg (mt hiff.2 hv)] at h
    exact b.injective h

variable (a b) in
/-- The permutation which follows `a` and `b` alternately along each cycle of their union. -/
def altPerm (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (haf : ∀ x, a x ≠ x) (hbf : ∀ x, b x ≠ x) :
    Perm (Fin N) :=
  Equiv.ofBijective (alt a b) (Finite.injective_iff_bijective.1 (alt_injective ha hb haf hbf))

/-- The pair is recovered from the permutation. -/
lemma alt_determines {c d : Perm (Fin N)} (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) (haf : ∀ x, a x ≠ x)
    (hbf : ∀ x, b x ≠ x) (hc : ∀ x, c (c x) = x) (hd : ∀ x, d (d x) = x) (hcf : ∀ x, c x ≠ x)
    (hdf : ∀ x, d x ≠ x) (h : alt a b = alt c d) : a = c ∧ b = d := by
  have horb : ∀ (a b : Perm (Fin N)), (∀ x, a (a x) = x) → (∀ x, b (b x) = x) → (∀ x, a x ≠ x) → (∀ x, b x ≠ x) →
      ∀ m : Fin N, rt a b m = m → ∀ k : ℕ, ((b * a) ^ k) m = (alt a b)^[2 * k] m ∧
        a (((b * a) ^ k) m) = (alt a b)^[2 * k + 1] m := by
    intro a b ha hb haf hbf m hm
    have hrt : ∀ k, rt a b ((alt a b)^[k] m) = m := by
      intro k
      induction k with
      | zero => exact hm
      | succ k ih => rw [Function.iterate_succ_apply', rt_alt ha hb, ih]
    have h1 : ∀ k : ℕ, alt a b (((b * a) ^ k) m) = a (((b * a) ^ k) m) := by
      intro k
      have hs : (b * a).SameCycle m (((b * a) ^ k) m) := Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
      have hr : rt a b (((b * a) ^ k) m) = m := by
        unfold rt at hm ⊢
        simp only [orb_cycle ha hb hs]
        exact hm
      unfold alt
      rw [hr, if_pos hs]
    have h2 : ∀ k : ℕ, alt a b (a (((b * a) ^ k) m)) = ((b * a) ^ (k + 1)) m := by
      intro k
      have hs : (b * a).SameCycle m (((b * a) ^ k) m) := Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
      have hr : rt a b (a (((b * a) ^ k) m)) = m := by
        unfold rt at hm ⊢
        simp only [orb_a ha, orb_cycle ha hb hs]
        exact hm
      unfold alt
      rw [hr, if_neg fun h => not_same ha hb haf hbf _ (hs.symm.trans h), pow_succ', Perm.mul_apply,
        Perm.mul_apply]
    intro k
    have even : ∀ k : ℕ, ((b * a) ^ k) m = (alt a b)^[2 * k] m := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← ih, h1, h2]
    exact ⟨even k, by rw [Function.iterate_succ_apply', ← even, h1]⟩
  -- the roots agree
  have hfwd : ∀ (a b : Perm (Fin N)), (∀ x, a (a x) = x) → (∀ x, b (b x) = x) → (∀ x, a x ≠ x) → (∀ x, b x ≠ x) →
      ∀ v w : Fin N, w ∈ orb a b v ↔ ∃ k : ℕ, (alt a b)^[k] v = w := by
    intro a b ha hb haf hbf v w
    have hinj := alt_injective ha hb haf hbf
    have hsame : ∀ x y : Fin N, (∃ k : ℕ, (alt a b)^[k] x = y) ↔ (altPerm a b ha hb haf hbf).SameCycle x y := by
      intro x y
      have hco : ∀ k : ℕ, ((altPerm a b ha hb haf hbf) ^ k) x = (alt a b)^[k] x := fun k => by
        rw [Perm.coe_pow]; rfl
      constructor
      · rintro ⟨k, rfl⟩
        rw [← hco]
        exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
      · intro hxy
        obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
        exact ⟨k, by rw [← hco]; exact hk⟩
    have horbit : ∀ k : ℕ, orb a b ((alt a b)^[k] v) = orb a b v := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', orb_alt ha hb, ih]
    constructor
    · intro hw
      -- both `v` and `w` are reached from the root
      have key : ∀ u ∈ orb a b v, (altPerm a b ha hb haf hbf).SameCycle (rt a b v) u := by
        intro u hu
        have hm : rt a b v ∈ orb a b v := min'_mem _ _
        have horbm : orb a b (rt a b v) = orb a b v := by
          rcases (mem_filter.1 hm).2 with h | h
          · exact orb_cycle ha hb h
          · rw [orb_cycle ha hb h, orb_a ha]
        have hrm : rt a b (rt a b v) = rt a b v := by
          unfold rt
          simp only [show orb a b ((orb a b v).min' ⟨v, self_mem_orb a b v⟩) = orb a b v from horbm]
        rw [← hsame]
        rw [← horbm] at hu
        rcases (mem_filter.1 hu).2 with h | h
        · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
          exact ⟨2 * k, by rw [← (horb a b ha hb haf hbf _ hrm k).1, hk]⟩
        · have h4 := sameCycle_a ha hb h
          rw [ha] at h4
          obtain ⟨l, hl⟩ := h4.exists_nat_pow_eq
          exact ⟨2 * l + 1, by rw [← (horb a b ha hb haf hbf _ hrm l).2, hl, ha]⟩
      exact (hsame v w).2 ((key v (self_mem_orb a b v)).symm.trans (key w hw))
    · rintro ⟨k, rfl⟩
      rw [← horbit k]
      exact self_mem_orb a b _
  have horbeq : ∀ v, orb a b v = orb c d v := by
    intro v
    ext w
    rw [hfwd a b ha hb haf hbf, hfwd c d hc hd hcf hdf, h]
  have hrt : ∀ v, rt a b v = rt c d v := fun v => by
    unfold rt; simp only [horbeq]
  have hroot : ∀ v : Fin N, rt a b (rt a b v) = rt a b v := by
    intro v
    have hm : rt a b v ∈ orb a b v := min'_mem _ _
    have horbm : orb a b (rt a b v) = orb a b v := by
      rcases (mem_filter.1 hm).2 with h | h
      · exact orb_cycle ha hb h
      · rw [orb_cycle ha hb h, orb_a ha]
    unfold rt
    simp only [show orb a b ((orb a b v).min' ⟨v, self_mem_orb a b v⟩) = orb a b v from horbm]
  have hside : ∀ v, (b * a).SameCycle (rt a b v) v ↔ (d * c).SameCycle (rt a b v) v := by
    intro v
    obtain ⟨m, hm⟩ : ∃ m, m = rt a b v := ⟨_, rfl⟩
    have hm1 : rt a b m = m := by rw [hm, hroot]
    have hm2 : rt c d m = m := by rw [← hrt, hm1]
    rw [← hm]
    constructor <;> intro hv <;> obtain ⟨k, hk⟩ := hv.exists_nat_pow_eq
    · have h1 := (horb a b ha hb haf hbf m hm1 k).1
      rw [hk, h, ← (horb c d hc hd hcf hdf m hm2 k).1] at h1
      rw [h1]; exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
    · have h1 := (horb c d hc hd hcf hdf m hm2 k).1
      rw [hk, ← h, ← (horb a b ha hb haf hbf m hm1 k).1] at h1
      rw [h1]; exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  have hside' : ∀ v, (b * a).SameCycle (rt a b v) v → a v = c v := by
    intro v hv
    have h1 := congrFun h v
    unfold alt at h1
    rwa [if_pos hv, ← hrt, if_pos ((hside v).1 hv)] at h1
  have hside'' : ∀ v, ¬(b * a).SameCycle (rt a b v) v → b v = d v := by
    intro v hv
    have h1 := congrFun h v
    unfold alt at h1
    rwa [if_neg hv, ← hrt, if_neg (mt (hside v).2 hv)] at h1
  have hrta : ∀ v, rt a b (a v) = rt a b v := fun v => by unfold rt; simp only [orb_a ha]
  have hrtb : ∀ v, rt a b (b v) = rt a b v := fun v => by unfold rt; simp only [orb_b ha hb]
  constructor
  · refine Equiv.ext fun v => ?_
    by_cases hv : (b * a).SameCycle (rt a b v) v
    · exact hside' v hv
    · -- `u = a v` is on the side of the root
      have hu : (b * a).SameCycle (rt a b (a v)) (a v) := by
        rw [hrta]
        have h1 := sameCycle_a ha hb (rt_side ha hb v hv)
        rwa [ha] at h1
      have h1 := hside' (a v) hu
      rw [ha] at h1
      have h2 := congrArg c h1
      rw [hc] at h2
      exact h2.symm
  · refine Equiv.ext fun v => ?_
    by_cases hv : (b * a).SameCycle (rt a b v) v
    · have hu : ¬(b * a).SameCycle (rt a b (b v)) (b v) := by
        rw [hrtb]
        intro h1
        exact not_same ha hb haf hbf v (hv.symm.trans (h1.trans (sameCycle_b ha v).symm))
      have h1 := hside'' (b v) hu
      rw [hb] at h1
      have h2 := congrArg d h1
      rw [hd] at h2
      exact h2.symm
    · exact hside'' v hv

end Pairs

/-- **Kahn–Lovász.** A `j`-regular graph on `2n` vertices has at most `(j!)^(n/j)` perfect matchings. -/
theorem log_Z_le {n j : ℕ} (H : SimpleGraph (Fin (2 * n))) (hH : ∀ v, (univ.filter (H.Adj v)).card = j)
    (hZ : 0 < Z H) : Real.log (Z H) ≤ (n : ℝ) / j * Real.log (j.factorial) := by
  set P := (matchings (2 * n)).filter fun σ => ∀ v, H.Adj v (σ v) with hP
  have hZP : Z H = P.card := rfl
  have hinv : ∀ σ ∈ P, (∀ x, σ (σ x) = x) ∧ ∀ x, σ x ≠ x := by
    intro σ hσ
    have h := (mem_filter.1 hσ).1
    simp only [matchings, mem_filter, mem_univ, true_and, IsMatching] at h
    exact ⟨h.2, h.1⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Perm (Fin (2 * n))), S = univ.filter fun s => ∀ v, H.Adj v (s v) := ⟨_, rfl⟩
  have hcard : P.card ^ 2 ≤ S.card := by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun p => if h : (∀ x, p.1 (p.1 x) = x) ∧ (∀ x, p.2 (p.2 x) = x) ∧
        (∀ x, p.1 x ≠ x) ∧ ∀ x, p.2 x ≠ x then altPerm p.1 p.2 h.1 h.2.1 h.2.2.1 h.2.2.2 else 1)
      (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
      have h : (∀ x, p.1 (p.1 x) = x) ∧ (∀ x, p.2 (p.2 x) = x) ∧ (∀ x, p.1 x ≠ x) ∧ ∀ x, p.2 x ≠ x :=
        ⟨(hinv _ h1).1, (hinv _ h2).1, (hinv _ h1).2, (hinv _ h2).2⟩
      simp only [dif_pos h, mem_coe, hSdef, mem_filter, mem_univ, true_and]
      intro v
      change H.Adj v (alt p.1 p.2 v)
      unfold alt
      split_ifs
      · exact (mem_filter.1 h1).2 v
      · exact (mem_filter.1 h2).2 v
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
      obtain ⟨h3, h4⟩ := mem_product.1 (mem_coe.1 hq)
      have hp' : (∀ x, p.1 (p.1 x) = x) ∧ (∀ x, p.2 (p.2 x) = x) ∧ (∀ x, p.1 x ≠ x) ∧ ∀ x, p.2 x ≠ x :=
        ⟨(hinv _ h1).1, (hinv _ h2).1, (hinv _ h1).2, (hinv _ h2).2⟩
      have hq' : (∀ x, q.1 (q.1 x) = x) ∧ (∀ x, q.2 (q.2 x) = x) ∧ (∀ x, q.1 x ≠ x) ∧ ∀ x, q.2 x ≠ x :=
        ⟨(hinv _ h3).1, (hinv _ h4).1, (hinv _ h3).2, (hinv _ h4).2⟩
      simp only [dif_pos hp', dif_pos hq'] at h
      have h5 : alt p.1 p.2 = alt q.1 q.2 := congrArg DFunLike.coe h
      obtain ⟨e1, e2⟩ := alt_determines hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2 hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2 h5
      exact Prod.ext e1 e2
  have hP0 : 0 < P.card := hZP ▸ hZ
  have hSne : S.Nonempty := card_pos.1 (lt_of_lt_of_le (pow_pos hP0 2) hcard)
  have hb := bregman (fun v => univ.filter (H.Adj v)) S (fun s hs v => by
    rw [hSdef] at hs
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2 v⟩) hSne
  simp only [hH] at hb
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have h1 : Real.log ((P.card : ℝ) ^ 2) ≤ Real.log S.card :=
    Real.log_le_log (pow_pos (by exact_mod_cast hP0) 2) (by exact_mod_cast hcard)
  rw [Real.log_pow] at h1
  rw [hZP]
  have e : ((2 * n : ℕ) : ℝ) * (Real.log (j.factorial) / j) = 2 * ((n : ℝ) / j * Real.log (j.factorial)) := by
    push_cast; ring
  rw [e] at hb
  push_cast at h1
  linarith

end

end BoundedDegree.Local
