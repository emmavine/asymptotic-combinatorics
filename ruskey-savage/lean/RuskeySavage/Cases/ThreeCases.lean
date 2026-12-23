module

public import RuskeySavage.Tools.RegionPoincare

@[expose] public section

/-!
# The three cases

The threshold between the cases (b) and (c) is `2^{freeExp · n}`, with `freeExp = 1/1000`. This file proves that a maximal
matching has at least `N/4` edges, that at most one direction has few free edges, and that exactly one of the three cases
occurs. It is used through `FewHoles.asymptoticRS_of_cases`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Case (c) of the three-case proposition, for the direction `s`. -/
def CaseC (M : Finset (Sym2 (V n))) (s : Fin n) : Prop :=
  (freeDir M s : ℝ) < min ((2 : ℝ) ^ (freeExp * n)) ((2 : ℝ) ^ n / 100)

/-- `N ≤ #{x : x x^i ∈ M} + 2 freeDir i`. -/
lemma card_matched_dir (M : Finset (Sym2 (V n))) (i : Fin n) :
    2 ^ n ≤ (univ.filter fun x : V n => s(x, fl i x) ∈ M).card + 2 * freeDir M i := by
  classical
  have h1 : (univ.filter fun x : V n => s(x, fl i x) ∉ M).card ≤ 2 * freeDir M i := by
    unfold freeDir Wcount
    refine card_le_mul_card_image_of_maps_to (f := fun x : V n => s(x, fl i x)) (fun x hx => ?_) 2
      fun e _ => ?_
    · exact mem_filter.2 ⟨mem_univ _, ⟨fl_mem_edge i x, (mem_filter.1 hx).2⟩, x, rfl⟩
    · induction e using Sym2.ind with
      | h a b =>
        refine (card_le_card (t := {a, b}) fun x hx => ?_).trans card_le_two
        have := (mem_filter.1 hx).2
        rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (V n)))
    (fun x => s(x, fl i x) ∈ M)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  omega

/-- **The three-case proposition**: at most one direction has fewer than `N/100` free edges. -/
theorem poor_direction_unique {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) {s s' : Fin n}
    (h : (freeDir M s : ℝ) < (2 : ℝ) ^ n / 100) (h' : (freeDir M s' : ℝ) < (2 : ℝ) ^ n / 100) :
    s = s' := by
  classical
  by_contra hne
  have h1 := card_matched_dir M s
  have h2 := card_matched_dir M s'
  have hd : Disjoint (univ.filter fun x : V n => s(x, fl s x) ∈ M)
      (univ.filter fun x : V n => s(x, fl s' x) ∈ M) := by
    rw [Finset.disjoint_left]
    exact fun x hx hx' => hne (matched_unique hM (mem_filter.1 hx).2 (mem_filter.1 hx').2)
  have h3 := card_le_univ ((univ.filter fun x : V n => s(x, fl s x) ∈ M) ∪
    (univ.filter fun x : V n => s(x, fl s' x) ∈ M))
  rw [card_union_of_disjoint hd, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h3
  have h4 : 2 ^ n ≤ 2 * freeDir M s + 2 * freeDir M s' := by omega
  have h5 : (2 : ℝ) ^ n ≤ 2 * freeDir M s + 2 * freeDir M s' := by exact_mod_cast h4
  have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  linarith

/-- **The three-case proposition**: a maximal matching has at least `N/4` edges. -/
theorem card_matching_ge (hn : 1 ≤ n) {M : Finset (Sym2 (V n))} (hM : IsMaximalMatchingOf (Q n) M) :
    2 ^ n ≤ 4 * M.card := by
  classical
  let i : Fin n := ⟨0, hn⟩
  have hloop : IsLoopless M := fun e he hd => by
    have := hM.1.1 e he
    induction e using Sym2.ind with
    | h a b => exact ((Q n).mem_edgeSet.1 this).ne (Sym2.mk_isDiag_iff.1 hd)
  have h1 : ∑ v, deg M v = 2 * M.card := ForestPieces.sum_deg_eq hloop
  have h2 : ∑ v, deg M v + (holes M).card = 2 ^ n := by
    have h3 : ∀ v : V n, deg M v + (if deg M v = 0 then 1 else 0) = 1 := fun v => by
      have := hM.1.2 v
      split_ifs <;> omega
    have h4 : (holes M).card = ∑ v, (if deg M v = 0 then 1 else 0) := by
      rw [← card_filter]; rfl
    rw [h4, ← sum_add_distrib, sum_congr rfl fun v _ => h3 v, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, mul_one]
  have h5 : 2 * (holes M).card ≤ 2 ^ n := by
    have hd : Disjoint (holes M) ((holes M).image (fl i)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      exact not_adj_of_uncovered hM hy hx (RuskeySavage.adj_flip i y)
    have := card_le_univ ((holes M) ∪ (holes M).image (fl i))
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fl_injective i), Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at this
    omega
  omega

/-- **The three-case proposition** (three cases), for a maximal matching `M`: two uncovered vertices are not
adjacent, `|M| ≥ N/4`, one of the cases (a), (b), (c) occurs and two of them never occur together, the
direction of cases (b) and (c) is unique, and in case (c) there are fewer than `2^{freeExp · n}` uncovered
vertices. -/
theorem three_cases (hn : 3 ≤ n) {M : Finset (Sym2 (V n))} (hM : IsMaximalMatchingOf (Q n) M) :
    (∀ v ∈ holes M, ∀ w ∈ holes M, ¬ (Q n).Adj v w) ∧ 2 ^ n ≤ 4 * M.card ∧
    (InCase M none ∨ (∃ s, InCase M (some s)) ∨ ∃ s, CaseC M s) ∧
    (InCase M none → (∀ s, ¬ InCase M (some s)) ∧ ∀ s, ¬ CaseC M s) ∧
    (∀ s s', InCase M (some s) → ¬ CaseC M s') ∧
    (∀ s s', (InCase M (some s) ∨ CaseC M s) → (InCase M (some s') ∨ CaseC M s') → s = s') ∧
    ∀ s, CaseC M s → ((holes M).card : ℝ) < (2 : ℝ) ^ (freeExp * n) := by
  have hpoor : ∀ s, (InCase M (some s) ∨ CaseC M s) → (freeDir M s : ℝ) < (2 : ℝ) ^ n / 100 :=
    fun s h => h.elim (fun h => h.2) fun h => h.trans_le (min_le_right _ _)
  refine ⟨fun v hv w hw => not_adj_of_uncovered hM hv hw, card_matching_ge (by omega) hM, ?_, ?_, ?_,
    fun s s' h h' => poor_direction_unique hM.1.2 (hpoor s h) (hpoor s' h'), fun s h => ?_⟩
  · by_cases ha : InCase M none
    · exact Or.inl ha
    · right
      obtain ⟨s, hs⟩ : ∃ s, ¬ (2 : ℝ) ^ n / 100 ≤ freeDir M s := not_forall.1 ha
      by_cases hb : (2 : ℝ) ^ (freeExp * n) ≤ freeDir M s
      · exact Or.inl ⟨s, hb, not_le.1 hs⟩
      · exact Or.inr ⟨s, lt_min (not_le.1 hb) (not_le.1 hs)⟩
  · exact fun ha => ⟨fun s h => absurd (ha s) (not_le.2 (hpoor s (Or.inl h))),
      fun s h => absurd (ha s) (not_le.2 (hpoor s (Or.inr h)))⟩
  · intro s s' h h'
    obtain rfl := poor_direction_unique hM.1.2 (hpoor s (Or.inl h)) (hpoor s' (Or.inr h'))
    exact absurd h.1 (not_le.2 (h'.trans_le (min_le_left _ _)))
  · refine lt_of_le_of_lt ?_ (h.trans_le (min_le_left _ _))
    exact_mod_cast card_uncovered_le_Wcount hM s

end Combined.Proofs
