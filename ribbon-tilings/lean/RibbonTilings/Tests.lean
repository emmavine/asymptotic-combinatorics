module

public import RibbonTilings.Defs

/-!
# Tests of the definitions on small regions

`tilingCount` is compared with a computable enumeration, then evaluated by `decide`.
-/

@[expose] public section

open Finset

namespace RibbonTilings

/-- The walk starting at `c` whose `i`-th step goes right if `w i` is true and up otherwise. -/
def walk (c : Cell) {m : ℕ} (w : Fin m → Bool) (i : ℕ) : Cell :=
  (c.1 + (univ.filter fun j : Fin m => j.val < i ∧ w j = true).card,
   c.2 + (univ.filter fun j : Fin m => j.val < i ∧ w j = false).card)

def walkSet (m : ℕ) (c : Cell) (w : Fin m → Bool) : Finset Cell :=
  univ.image fun i : Fin (m + 1) => walk c w i.val

lemma walk_zero (c : Cell) {m : ℕ} (w : Fin m → Bool) : walk c w 0 = c := by
  simp [walk]

lemma walk_succ (c : Cell) {m : ℕ} (w : Fin m → Bool) (i : ℕ) (hi : i < m) :
    walk c w (i + 1) =
      if w ⟨i, hi⟩ = true then ((walk c w i).1 + 1, (walk c w i).2)
      else ((walk c w i).1, (walk c w i).2 + 1) := by
  have key : ∀ b : Bool, (univ.filter fun j : Fin m => j.val < i + 1 ∧ w j = b) =
      if w ⟨i, hi⟩ = b then
        insert ⟨i, hi⟩ (univ.filter fun j : Fin m => j.val < i ∧ w j = b)
      else univ.filter fun j : Fin m => j.val < i ∧ w j = b := by
    intro b
    split_ifs with h
    · ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
        · exact Or.inr ⟨h3, h2⟩
        · exact Or.inl (Fin.ext h3)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
        · exact ⟨h3, h2⟩
        · have hj : j = ⟨i, hi⟩ := Fin.ext h3
          exact absurd (hj ▸ h2) h
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
  have hnm : ∀ b : Bool, (⟨i, hi⟩ : Fin m) ∉ univ.filter fun j : Fin m => j.val < i ∧ w j = b := by
    simp
  unfold walk
  rw [key true, key false]
  cases h : w ⟨i, hi⟩ <;>
    simp [card_insert_of_notMem (hnm _), add_assoc]

lemma isRibbon_iff_walk (m : ℕ) (s : Finset Cell) :
    IsRibbon (m + 1) s ↔ ∃ c ∈ s, ∃ w : Fin m → Bool, s = walkSet m c w := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0, mem_image_of_mem _ (mem_univ _), ?_⟩
    classical
    let w : Fin m → Bool := fun j =>
      decide ((f j.succ).1 = (f j.castSucc).1 + 1)
    refine ⟨w, ?_⟩
    have hw : ∀ i (hi : i < m + 1), walk (f 0) w i = f ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; rw [walk_zero]; rfl
      | succ i ih =>
        intro hi
        have him : i < m := by omega
        rw [walk_succ _ _ _ him, ih (by omega)]
        have hs := hf ⟨i, by omega⟩ hi
        have e1 : (⟨i, him⟩ : Fin m).succ = ⟨i + 1, hi⟩ := rfl
        have e2 : (⟨i, him⟩ : Fin m).castSucc = ⟨i, by omega⟩ := rfl
        simp only [w, e1, e2, decide_eq_true_eq]
        rcases hs with h | h
        · rw [if_pos (by rw [h]), h]
        · rw [if_neg (by rw [h]; simp), h]
    unfold walkSet
    apply image_congr
    intro i _
    exact (hw i.val i.isLt).symm
  · rintro ⟨c, -, w, rfl⟩
    refine ⟨fun i => walk c w i.val, fun i h => ?_, rfl⟩
    have him : i.val < m := by omega
    show Step (walk c w i.val) (walk c w (i.val + 1))
    rw [walk_succ _ _ _ him]
    unfold Step
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- All ribbons with `m + 1` cells contained in `R`. -/
def ribbonsIn (m : ℕ) (R : Finset Cell) : Finset (Finset Cell) :=
  ((R ×ˢ (univ : Finset (Fin m → Bool))).image fun p => walkSet m p.1 p.2).filter (· ⊆ R)

def tilingsC (m : ℕ) (R : Finset Cell) : Finset (Finset (Finset Cell)) :=
  (ribbonsIn m R).powerset.filter fun T =>
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t) ∧ T.biUnion id = R

theorem tilingCount_eq_card_tilingsC (m : ℕ) (R : Finset Cell) :
    tilingCount (m + 1) R = (tilingsC m R).card := by
  unfold tilingCount
  congr 1
  ext T
  rw [mem_tilings]
  unfold tilingsC IsTiling
  rw [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s hs => ?_, fun s hs t ht hst => h2 hs ht hst, h3⟩
    have hsR : s ⊆ R := h3 ▸ subset_biUnion_of_mem id hs
    obtain ⟨c, hc, w, hw⟩ := (isRibbon_iff_walk m s).1 (h1 s hs)
    unfold ribbonsIn
    rw [mem_filter, mem_image]
    exact ⟨⟨(c, w), mem_product.2 ⟨hsR hc, mem_univ _⟩, hw.symm⟩, hsR⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s hs => ?_, fun s hs t ht hst => h2 s hs t ht hst, h3⟩
    have := h1 hs
    unfold ribbonsIn at this
    rw [mem_filter, mem_image] at this
    obtain ⟨⟨⟨c, w⟩, -, rfl⟩, -⟩ := this
    rw [isRibbon_iff_walk]
    refine ⟨c, ?_, w, rfl⟩
    unfold walkSet
    rw [mem_image]
    exact ⟨0, mem_univ _, walk_zero c w⟩

/-! The same values were obtained by an independent count in Python. -/

set_option maxRecDepth 20000

theorem domino_2x2 : tilingCount 2 (rect 2 2) = 2 := by
  rw [tilingCount_eq_card_tilingsC 1]; decide +kernel

theorem domino_2x3 : tilingCount 2 (rect 2 3) = 3 := by
  rw [tilingCount_eq_card_tilingsC 1]; decide +kernel

theorem domino_3x2 : tilingCount 2 (rect 3 2) = 3 := by
  rw [tilingCount_eq_card_tilingsC 1]; decide +kernel

theorem tromino_3x2 : tilingCount 3 (rect 3 2) = 2 := by
  rw [tilingCount_eq_card_tilingsC 2]; decide +kernel

theorem tromino_3x3 : tilingCount 3 (rect 3 3) = 6 := by
  rw [tilingCount_eq_card_tilingsC 2]; decide +kernel

end RibbonTilings
