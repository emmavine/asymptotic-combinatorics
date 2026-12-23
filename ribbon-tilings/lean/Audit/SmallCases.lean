module

public import Audit.Equivalence

/-!
# Small cases, as tests of the definitions

The number of tilings of a few rectangles, for the definitions of `Audit/Statement.lean`. The same values were obtained
by an independent count in Python. To compute them, a recursion is proved correct: the cells are taken by increasing
level `x + y`, and each uncovered cell is the first cell of the ribbon which covers it.
-/

@[expose] public section

open Finset

namespace RibbonStatement
namespace SmallCases

open RibbonTilings (walk walkSet walk_zero walk_succ isRibbon_iff_walk mem_tilings tilings)

/-- The `(m+1)`-ribbons contained in `R` whose first cell is `c`. -/
def startingAt (m : ℕ) (c : Cell) (R : Finset Cell) : Finset (Finset Cell) :=
  ((univ : Finset (Fin m → Bool)).image fun w => walkSet m c w).filter (· ⊆ R)

/-- Number of tilings of `R` by `(m+1)`-ribbons, the cells of `R` being listed by increasing level. -/
def count (m : ℕ) : List Cell → Finset Cell → ℕ
  | [], R => if R = ∅ then 1 else 0
  | c :: l, R => if c ∈ R then ∑ s ∈ startingAt m c R, count m l (R \ s) else count m l R

def level (c : Cell) : ℤ := c.1 + c.2

lemma level_walk (c : Cell) {m : ℕ} (w : Fin m → Bool) (i : ℕ) (hi : i ≤ m) :
    level (walk c w i) = level c + i := by
  induction i with
  | zero => simp [walk_zero]
  | succ i ih =>
    have h := ih (by omega)
    rw [walk_succ _ _ _ (by omega : i < m)]
    unfold level at h ⊢
    split_ifs <;> push_cast <;> omega

lemma mem_walkSet_self (m : ℕ) (c : Cell) (w : Fin m → Bool) : c ∈ walkSet m c w :=
  mem_image.2 ⟨0, mem_univ _, walk_zero c w⟩

lemma of_mem_startingAt {m : ℕ} {c : Cell} {R s : Finset Cell} (h : s ∈ startingAt m c R) :
    RibbonTilings.IsRibbon (m + 1) s ∧ c ∈ s ∧ s ⊆ R := by
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  obtain ⟨w, -, rfl⟩ := mem_image.1 h1
  exact ⟨(isRibbon_iff_walk m _).2 ⟨c, mem_walkSet_self m c w, w, rfl⟩, mem_walkSet_self m c w, h2⟩

/-- A ribbon of `R` through a cell of minimal level starts there. -/
lemma mem_startingAt {m : ℕ} {c : Cell} {R t : Finset Cell} (ht : RibbonTilings.IsRibbon (m + 1) t)
    (hc : c ∈ t) (hR : t ⊆ R) (hmin : ∀ d ∈ R, d ≠ c → level c ≤ level d) :
    t ∈ startingAt m c R := by
  obtain ⟨d, hd, w, rfl⟩ := (isRibbon_iff_walk m t).1 ht
  have hdc : d = c := by
    by_contra hne
    have h1 := hmin d (hR hd) hne
    obtain ⟨i, -, hi⟩ := mem_image.1 hc
    have h2 := level_walk d w i.val (by omega)
    rw [hi] at h2
    have h3 : i.val = 0 := by omega
    rw [h3, walk_zero] at hi
    exact hne hi
  subst hdc
  exact mem_filter.2 ⟨mem_image.2 ⟨w, mem_univ _, rfl⟩, hR⟩

lemma card_tilings_empty (m : ℕ) : (tilings (m + 1) (∅ : Finset Cell)).card = 1 := by
  have h : tilings (m + 1) (∅ : Finset Cell) = {∅} := by
    ext T
    rw [mem_tilings, mem_singleton]
    constructor
    · rintro ⟨h1, -, h3⟩
      refine eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨d, hd, w, e⟩ := (isRibbon_iff_walk m s).1 (h1 s hs)
      have : d ∈ T.biUnion id := mem_biUnion.2 ⟨s, hs, hd⟩
      rw [h3] at this
      exact notMem_empty _ this
    · rintro rfl
      exact ⟨by simp, by simp, by simp⟩
  rw [h, card_singleton]

/-- Removing the ribbon which covers the cell `c`. -/
lemma card_tilings_split (m : ℕ) (c : Cell) (R : Finset Cell) (hcR : c ∈ R)
    (hmin : ∀ d ∈ R, d ≠ c → level c ≤ level d) :
    (tilings (m + 1) R).card = ∑ s ∈ startingAt m c R, (tilings (m + 1) (R \ s)).card := by
  classical
  -- in a tiling of `R \ s`, no ribbon meets `s`
  have sub : ∀ (s : Finset Cell) (T), T ∈ tilings (m + 1) (R \ s) → ∀ t ∈ T, Disjoint s t := by
    intro s T hT t ht
    have h := (mem_tilings.1 hT).2.2
    have : t ⊆ R \ s := h ▸ subset_biUnion_of_mem id ht
    exact (disjoint_of_subset_left this sdiff_disjoint).symm
  have notin : ∀ s ∈ startingAt m c R, ∀ T ∈ tilings (m + 1) (R \ s), s ∉ T := by
    intro s hs T hT hsT
    have h := disjoint_self_iff_empty s |>.1 (sub s T hT s hsT)
    have := (of_mem_startingAt hs).2.1
    rw [h] at this
    exact notMem_empty _ this
  have e : tilings (m + 1) R
      = (startingAt m c R).biUnion fun s => (tilings (m + 1) (R \ s)).image (insert s) := by
    ext T
    rw [mem_biUnion]
    constructor
    · intro hT
      obtain ⟨h1, h2, h3⟩ := mem_tilings.1 hT
      have hcT : c ∈ T.biUnion id := h3.symm ▸ hcR
      obtain ⟨s, hsT, hcs⟩ := mem_biUnion.1 hcT
      have hsR : s ⊆ R := h3 ▸ subset_biUnion_of_mem id hsT
      refine ⟨s, mem_startingAt (h1 s hsT) hcs hsR hmin,
        mem_image.2 ⟨T.erase s, ?_, insert_erase hsT⟩⟩
      refine mem_tilings.2 ⟨fun t ht => h1 t (mem_of_mem_erase ht),
        h2.subset (by rw [coe_erase]; exact Set.sdiff_subset), ?_⟩
      ext d
      rw [mem_biUnion, mem_sdiff]
      constructor
      · rintro ⟨t, ht, hdt⟩
        obtain ⟨hne, htT⟩ := mem_erase.1 ht
        refine ⟨h3 ▸ mem_biUnion.2 ⟨t, htT, hdt⟩, fun hds => ?_⟩
        exact disjoint_left.1 (h2 htT hsT hne) hdt hds
      · rintro ⟨hdR, hds⟩
        rw [← h3] at hdR
        obtain ⟨t, htT, hdt⟩ := mem_biUnion.1 hdR
        refine ⟨t, mem_erase.2 ⟨fun h => hds (h ▸ hdt), htT⟩, hdt⟩
    · rintro ⟨s, hs, hT⟩
      obtain ⟨T', hT', rfl⟩ := mem_image.1 hT
      obtain ⟨h1, h2, h3⟩ := mem_tilings.1 hT'
      obtain ⟨hr, -, hsR⟩ := of_mem_startingAt hs
      refine mem_tilings.2 ⟨fun t ht => ?_, ?_, ?_⟩
      · rcases mem_insert.1 ht with rfl | ht
        · exact hr
        · exact h1 t ht
      · rw [coe_insert]
        exact h2.insert fun t ht _ => sub s T' hT' t ht
      · rw [biUnion_insert, h3, id_eq, union_sdiff_of_subset hsR]
  rw [e, card_biUnion]
  · refine sum_congr rfl fun s hs => card_image_of_injOn fun T hT T' hT' h => ?_
    have h' := congrArg (fun X => X.erase s) h
    simpa only [erase_insert (notin s hs T hT), erase_insert (notin s hs T' hT')] using h'
  · intro s hs s' hs' hne
    rw [Function.onFun, disjoint_left]
    intro T hT hT'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
    obtain ⟨B, hB, eB⟩ := mem_image.1 hT'
    have : s' ∈ insert s A := eB ▸ mem_insert_self _ _
    rcases mem_insert.1 this with h | h
    · exact hne h.symm
    · have hd := sub s A hA s' h
      exact disjoint_left.1 hd (of_mem_startingAt hs).2.1 (of_mem_startingAt hs').2.1

theorem tilingCount_eq_count (m : ℕ) (l : List Cell) (hl : l.Pairwise fun a b => level a ≤ level b)
    (R : Finset Cell) (hR : R ⊆ l.toFinset) : tilingCount (m + 1) R = count m l R := by
  rw [RibbonStatement.tilingCount_eq]
  unfold RibbonTilings.tilingCount
  induction l generalizing R with
  | nil =>
    have : R = ∅ := subset_empty.1 hR
    subst this
    rw [card_tilings_empty]
    rfl
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rw [List.toFinset_cons] at hR
    simp only [count]
    split_ifs with hc
    · have hmin : ∀ d ∈ R, d ≠ c → level c ≤ level d := by
        intro d hd hne
        rcases mem_insert.1 (hR hd) with h | h
        · exact absurd h hne
        · exact h1 d (List.mem_toFinset.1 h)
      rw [card_tilings_split m c R hc hmin]
      refine sum_congr rfl fun s hs => ih h2 _ fun d hd => ?_
      obtain ⟨hdR, hds⟩ := mem_sdiff.1 hd
      rcases mem_insert.1 (hR hdR) with h | h
      · exact absurd (h ▸ (of_mem_startingAt hs).2.1) hds
      · exact h
    · refine ih h2 R fun d hd => ?_
      rcases mem_insert.1 (hR hd) with h | h
      · exact absurd (h ▸ hd) hc
      · exact h

/-- The cells of the rectangle, by increasing level. -/
def cells (a b : ℕ) : List Cell :=
  (List.range (a + b)).flatMap fun k =>
    (List.range a).filterMap fun x =>
      if x ≤ k ∧ k - x < b then some ((x : ℤ), ((k - x : ℕ) : ℤ)) else none

end SmallCases

open SmallCases

theorem domino_2x2 : tilingCount 2 (rect 2 2) = 2 := by
  rw [tilingCount_eq_count 1 (cells 2 2) (by unfold level; decide) _ (by decide)]; decide +kernel

theorem domino_2x3 : tilingCount 2 (rect 2 3) = 3 := by
  rw [tilingCount_eq_count 1 (cells 2 3) (by unfold level; decide) _ (by decide)]; decide +kernel

theorem domino_3x4 : tilingCount 2 (rect 3 4) = 11 := by
  rw [tilingCount_eq_count 1 (cells 3 4) (by unfold level; decide) _ (by decide)]; decide +kernel

theorem domino_4x4 : tilingCount 2 (rect 4 4) = 36 := by
  rw [tilingCount_eq_count 1 (cells 4 4) (by unfold level; decide) _ (by decide)]; decide +kernel

theorem tromino_2x2 : tilingCount 3 (rect 2 2) = 0 := by
  rw [tilingCount_eq_count 2 (cells 2 2) (by unfold level; decide) _ (by decide)]; decide +kernel

theorem tromino_3x3 : tilingCount 3 (rect 3 3) = 6 := by
  rw [tilingCount_eq_count 2 (cells 3 3) (by unfold level; decide) _ (by decide)]; decide +kernel

/-- The number quoted in the article for the `6 × 4` rectangle. -/
theorem tromino_6x4 : tilingCount 3 (rect 6 4) = 235 := by
  rw [tilingCount_eq_count 2 (cells 6 4) (by unfold level; decide) _ (by decide)]; decide +kernel

end RibbonStatement
