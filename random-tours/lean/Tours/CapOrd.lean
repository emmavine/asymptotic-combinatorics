module

public import Tours.Basic

/-! # The `r`-th smallest value of a finite family, cut off at `L` -/

@[expose] public section

open Finset

namespace Tours

variable {ι : Type*} [DecidableEq ι]

/-- The `r`-th smallest of the values `f i`, `i ∈ S`, or `L` if that is smaller or if there are
fewer than `r` values. -/
noncomputable def capOrd (L : ℝ) (r : ℕ) (S : Finset ι) (f : ι → ℝ) : ℝ :=
  sSup {x | x ≤ L ∧ #{i ∈ S | f i < x} < r}

variable {L : ℝ} {r : ℕ} {S T : Finset ι} {f g : ι → ℝ}

lemma le_capOrd (hr : 1 ≤ r) {x : ℝ} : x ≤ capOrd L r S f ↔ x ≤ L ∧ #{i ∈ S | f i < x} < r := by
  set A := {x | x ≤ L ∧ #{i ∈ S | f i < x} < r} with hA
  have hdown : ∀ x y, x ≤ y → y ∈ A → x ∈ A := fun x y hxy hy =>
    ⟨hxy.trans hy.1, lt_of_le_of_lt (card_le_card fun i hi => by
      rw [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans_le hxy⟩) hy.2⟩
  have hbd : BddAbove A := ⟨L, fun x hx => hx.1⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ S, m ≤ f i := by
    obtain ⟨m, hm⟩ := (S.image f).bddBelow
    exact ⟨m, fun i hi => hm (mem_coe.2 (mem_image_of_mem f hi))⟩
  have hne : A.Nonempty := by
    refine ⟨min m L, min_le_right _ _, ?_⟩
    rw [filter_eq_empty_iff.2 fun i hi => not_lt.2 ((min_le_left _ _).trans (hm i hi))]
    simp only [card_empty]; omega
  have hmem : sSup A ∈ A := by
    refine ⟨csSup_le hne fun x hx => hx.1, ?_⟩
    -- choose `x ∈ A` above all the values below the supremum
    have : ∃ x ∈ A, ∀ i ∈ S, f i < sSup A → f i < x := by
      by_cases hB : ({i ∈ S | f i < sSup A}).Nonempty
      · obtain ⟨j, hj, hmax⟩ := exists_max_image _ f hB
        obtain ⟨x, hx, hjx⟩ := exists_lt_of_lt_csSup hne (mem_filter.1 hj).2
        exact ⟨x, hx, fun i hi h => (hmax i (mem_filter.2 ⟨hi, h⟩)).trans_lt hjx⟩
      · obtain ⟨x, hx⟩ := hne
        rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hB
        exact ⟨x, hx, fun i hi h => absurd h (hB hi)⟩
    obtain ⟨x, hx, h⟩ := this
    refine lt_of_le_of_lt (card_le_card fun i hi => ?_) hx.2
    rw [mem_filter] at hi ⊢; exact ⟨hi.1, h i hi.1 hi.2⟩
  exact ⟨fun h => hdown x _ h hmem, fun h => le_csSup hbd h⟩

lemma capOrd_le (hr : 1 ≤ r) : capOrd L r S f ≤ L := ((le_capOrd hr).1 le_rfl).1

lemma capOrd_mono (hr : 1 ≤ r) (h : ∀ i ∈ S, f i ≤ g i) : capOrd L r S f ≤ capOrd L r S g := by
  obtain ⟨h1, h2⟩ := (le_capOrd hr).1 (le_refl (capOrd L r S f))
  refine (le_capOrd hr).2 ⟨h1, lt_of_le_of_lt (card_le_card fun i hi => ?_) h2⟩
  rw [mem_filter] at hi ⊢; exact ⟨hi.1, (h i hi.1).trans_lt hi.2⟩

lemma neg_le_capOrd (hr : 1 ≤ r) (hL : 0 ≤ L) (h : ∀ i ∈ S, -L ≤ f i) : -L ≤ capOrd L r S f := by
  refine (le_capOrd hr).2 ⟨by linarith, ?_⟩
  rw [filter_eq_empty_iff.2 fun i hi => not_lt.2 (h i hi)]; simp only [card_empty]; omega

/-- Two families which agree below `L` have the same value. -/
lemma capOrd_congr (hr : 1 ≤ r) (h : ∀ x ≤ L, #{i ∈ S | f i < x} = #{i ∈ S | g i < x}) :
    capOrd L r S f = capOrd L r S g :=
  eq_of_forall_le_iff fun x => by
    rw [le_capOrd hr, le_capOrd hr]
    exact and_congr_right fun hx => by rw [h x hx]

variable {u : ι}

lemma card_filter_erase (hu : u ∈ S) (p : ι → Prop) [DecidablePred p] :
    #{i ∈ S | p i} = #{i ∈ S.erase u | p i} + if p u then 1 else 0 := by
  rw [filter_erase]
  split_ifs with h
  · exact (card_erase_add_one (mem_filter.2 ⟨hu, h⟩)).symm
  · rw [erase_eq_of_notMem (by simp [h])]; rfl

/-- Adding an element lowers the value. -/
lemma capOrd_le_erase (hr : 1 ≤ r) (hu : u ∈ S) : capOrd L r S f ≤ capOrd L r (S.erase u) f := by
  obtain ⟨h1, h2⟩ := (le_capOrd hr).1 (le_refl (capOrd L r S f))
  refine (le_capOrd hr).2 ⟨h1, ?_⟩
  rw [card_filter_erase hu] at h2; omega

lemma capOrd_succ_ge (hr : 1 ≤ r) : capOrd L r S f ≤ capOrd L (r + 1) S f := by
  obtain ⟨h1, h2⟩ := (le_capOrd hr).1 (le_refl (capOrd L r S f))
  exact (le_capOrd (by omega)).2 ⟨h1, by omega⟩

lemma erase_le_capOrd_succ (hr : 1 ≤ r) (hu : u ∈ S) :
    capOrd L r (S.erase u) f ≤ capOrd L (r + 1) S f := by
  obtain ⟨h1, h2⟩ := (le_capOrd hr).1 (le_refl (capOrd L r (S.erase u) f))
  refine (le_capOrd (by omega)).2 ⟨h1, ?_⟩
  rw [card_filter_erase hu]; split_ifs <;> omega

lemma capOrd_succ_le_max (hr : 1 ≤ r) (hu : u ∈ S) :
    capOrd L (r + 1) S f ≤ max (capOrd L r (S.erase u) f) (f u) := by
  set x := capOrd L (r + 1) S f with hx
  obtain ⟨h1, h2⟩ := (le_capOrd (r := r + 1) (by omega)).1 hx.le
  by_cases h : f u < x
  · refine (le_max_left _ _).trans' ((le_capOrd hr).2 ⟨h1, ?_⟩)
    rw [card_filter_erase hu, if_pos h] at h2; omega
  · exact (not_lt.1 h).trans (le_max_right _ _)

/-- An element below the `r`-th value of the others is at most the `r`-th value. -/
lemma le_capOrd_of_le_erase (hr : 1 ≤ r) (hu : u ∈ S) (h : f u ≤ capOrd L r (S.erase u) f) :
    f u ≤ capOrd L r S f := by
  obtain ⟨h1, h2⟩ := (le_capOrd hr).1 h
  refine (le_capOrd hr).2 ⟨h1, ?_⟩
  rw [card_filter_erase hu, if_neg (lt_irrefl _)]; omega

end Tours
