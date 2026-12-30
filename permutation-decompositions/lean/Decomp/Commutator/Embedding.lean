module

public import Mathlib
public import Decomp.Commutator.Assembly
public import Decomp.Commutator.LocalPath

@[expose] public section

/-!
# The commutator inside the middle levels `H(1701, 850)` (Lemma 3.1 of the article, part (i))

The `1701` points are: a kernel of `847` points (`780` private guards, one per path, two pads and `65` other points), five
working positions, `27` markers, `780` private symbols and `42` unused points. The copy `i` uses the kernel, the
marker `i`, and a pair or a triple of the working positions. A path removes its guard, adds its symbol, makes the seven
central steps of `localWord`, puts the guard back and removes the symbol.
-/

namespace Decomp.Commutator

open Finset

/-- The `780` paths: copy, colour, wire. -/
abbrev PathIndex : Type := Fin 26 × Fin 3 × Fin 10

/-- The pads, the markers and the working positions. -/
abbrev Middle : Type := Fin 2 ⊕ (Fin 27 ⊕ Fin 5)

/-- The `1701` points: guards, other points of the kernel, middle part, symbols, unused points. -/
abbrev Ground : Type := PathIndex ⊕ (Fin 65 ⊕ (Middle ⊕ (PathIndex ⊕ Fin 42)))

theorem card_ground : Fintype.card Ground = 1701 := by simp [Ground, Middle, PathIndex]

/-- The set with the guard of `g` removed, the symbol of `z` added, and the middle part `y`. -/
def glob (g z : Option PathIndex) (y : Finset Middle) : Finset Ground :=
  (univ \ g.toFinset).disjSum ((univ : Finset (Fin 65)).disjSum (y.disjSum (z.toFinset.disjSum ∅)))

lemma mem_glob_guard {g z : Option PathIndex} {y : Finset Middle} (j : PathIndex) :
    (Sum.inl j : Ground) ∈ glob g z y ↔ g ≠ some j := by
  simp [glob, eq_comm]

lemma mem_glob_middle {g z : Option PathIndex} {y : Finset Middle} (m : Middle) :
    (Sum.inr (Sum.inr (Sum.inl m)) : Ground) ∈ glob g z y ↔ m ∈ y := by
  simp [glob]

lemma mem_glob_symbol {g z : Option PathIndex} {y : Finset Middle} (j : PathIndex) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) : Ground) ∈ glob g z y ↔ z = some j := by
  simp [glob, eq_comm]

lemma glob_inj {g g' z z' : Option PathIndex} {y y' : Finset Middle} (h : glob g z y = glob g' z' y') :
    g = g' ∧ z = z' ∧ y = y' := by
  refine ⟨?_, ?_, ?_⟩
  · refine Option.ext fun j => ?_
    have h1 := mem_glob_guard (g := g) (z := z) (y := y) j
    rw [h, mem_glob_guard] at h1
    exact (not_iff_not.1 h1).symm
  · refine Option.ext fun j => ?_
    have h1 := mem_glob_symbol (g := g) (z := z) (y := y) j
    rw [h, mem_glob_symbol] at h1
    exact h1.symm
  · ext m
    have h1 := mem_glob_middle (g := g) (z := z) (y := y) m
    rw [h, mem_glob_middle] at h1
    exact h1.symm

lemma glob_mono {g g' z z' : Option PathIndex} {y y' : Finset Middle} (hg : g' = none ∨ g = g')
    (hz : z = none ∨ z = z') (hy : y ⊆ y') : glob g z y ⊆ glob g' z' y' := by
  refine disjSum_mono ?_ (disjSum_mono_right _ (disjSum_mono hy (disjSum_mono_left _ ?_)))
  · rcases hg with rfl | rfl
    · simp
    · exact Subset.rfl
  · rcases hz with rfl | rfl
    · simp
    · exact Subset.rfl

lemma card_glob (g z : Option PathIndex) (y : Finset Middle) :
    (glob g z y).card + g.toFinset.card = 845 + y.card + z.toFinset.card := by
  have h : (univ \ g.toFinset).card + g.toFinset.card = 780 := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
    simp [PathIndex]
  rw [glob, card_disjSum, card_disjSum, card_disjSum, card_disjSum, card_univ, Fintype.card_fin, card_empty]
  omega

/-- The middle part of a vertex of the copy `i`: both pads, the marker `i`, the working set `q`. -/
def base (i : Fin 27) (q : Finset (Fin 5)) : Finset Middle := univ.disjSum (({i} : Finset (Fin 27)).disjSum q)

lemma card_base (i : Fin 27) (q : Finset (Fin 5)) : (base i q).card = 3 + q.card := by
  rw [base, card_disjSum, card_disjSum, card_univ, Fintype.card_fin, card_singleton]
  omega

lemma base_inj {i i' : Fin 27} {q q' : Finset (Fin 5)} (h : base i q = base i' q') : i = i' ∧ q = q' := by
  constructor
  · have : (Sum.inr (Sum.inl i) : Middle) ∈ base i' q' := h ▸ by simp [base]
    simpa [base] using this
  · ext p
    have h1 : (Sum.inr (Sum.inr p) : Middle) ∈ base i q ↔ p ∈ q := by simp [base]
    have h2 : (Sum.inr (Sum.inr p) : Middle) ∈ base i' q' ↔ p ∈ q' := by simp [base]
    rw [← h1, ← h2, h]

/-- The local positions of the path after the copy `i`. -/
def pos (i : Fin 26) : Fin 9 → Middle :=
  ![.inl 0, .inl 1, .inr (.inl i.castSucc), .inr (.inl i.succ), .inr (.inr 0), .inr (.inr 1), .inr (.inr 2),
    .inr (.inr 3), .inr (.inr 4)]

lemma pos_injective : ∀ i, Function.Injective (pos i) := by
  unfold Function.Injective
  decide +kernel

lemma image_start : ∀ i b, (startWord b).image (pos i) = base i.castSucc (pair b)ᶜ := by decide +kernel

lemma image_end : ∀ i a, (endWord a).image (pos i) = base i.succ (pair a) := by decide +kernel

/-- The ends of a path, as numbers: the right vertex of the copy `i`, the left vertex of the copy `i+1`. -/
def exitNum (j : PathIndex) : Fin 10 := F j.2.1 (num j.2.1 j.1.castSucc j.2.2)

def entryNum (j : PathIndex) : Fin 10 := num j.2.1 j.1.succ j.2.2

/-- The middle part after `n` central steps of the path `j`. -/
def mid (j : PathIndex) (n : ℕ) : Finset Middle := (localWord (entryNum j) (exitNum j) n).image (pos j.1)

lemma mid_zero (j : PathIndex) : mid j 0 = base j.1.castSucc (pair (exitNum j))ᶜ := image_start _ _

lemma mid_last (j : PathIndex) : mid j 7 = base j.1.succ (pair (entryNum j)) := by
  rw [mid, localWord_last, image_end]

lemma card_mid (j : PathIndex) (n : Fin 8) : (mid j n).card = if (n : ℕ) % 2 = 0 then 6 else 5 := by
  rw [mid, card_image_of_injective _ (pos_injective _), localWord_card]

lemma mid_injective (j : PathIndex) {n n' : Fin 8} (h : mid j n = mid j n') : n = n' :=
  localWord_injective _ _ _ _ (image_injective (pos_injective _) h)

lemma mid_step (j : PathIndex) (n : Fin 7) : mid j n ⊆ mid j (n + 1) ∨ mid j (n + 1) ⊆ mid j n :=
  (localWord_step _ _ n).imp (image_subset_image ·) (image_subset_image ·)

/-- The number of central steps made at the rank `r` of a path. -/
def steps (r : Fin 10) : Fin 8 := ⟨min (r - 1) 7, by omega⟩

/-- The set of a vertex. -/
def setOf : Vertex → Finset Ground
  | .inl (i, false, a) => glob none none (base i (pair a))
  | .inl (i, true, b) => glob none none (base i (pair b)ᶜ)
  | .inr (i, c, w, r) => glob (if r = 9 then none else some (i, c, w)) (if r = 0 then none else some (i, c, w))
      (mid (i, c, w) (steps r))

lemma setOf_injective : Function.Injective setOf := by
  rintro (⟨i, _ | _, a⟩ | ⟨i, c, w, r⟩) (⟨i', _ | _, a'⟩ | ⟨i', c', w', r'⟩) h <;> obtain ⟨h1, h2, h3⟩ := glob_inj h
  · obtain ⟨rfl, hq⟩ := base_inj h3
    rw [pair_injective _ _ hq]
  · exact absurd (base_inj h3).2 (pair_ne_compl _ _)
  · split_ifs at h1 h2 with h4 h5
    exact absurd (h4.symm.trans h5) (by decide)
  · exact absurd (base_inj h3).2.symm (pair_ne_compl _ _)
  · obtain ⟨rfl, hq⟩ := base_inj h3
    rw [pair_injective _ _ (compl_injective hq)]
  · split_ifs at h1 h2 with h4 h5
    exact absurd (h4.symm.trans h5) (by decide)
  · split_ifs at h1 h2 with h4 h5
    exact absurd (h4.symm.trans h5) (by decide)
  · split_ifs at h1 h2 with h4 h5
    exact absurd (h4.symm.trans h5) (by decide)
  · have hj : (i, c, w) = (i', c', w') ∧ (r = 9 ↔ r' = 9) ∧ (r = 0 ↔ r' = 0) := by
      split_ifs at h1 h2 <;> simp_all
    obtain ⟨hj, h9, h0⟩ := hj
    obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ c = c' ∧ w = w' := by simpa using hj
    have hs := congrArg Fin.val (mid_injective _ h3)
    simp only [steps] at hs
    have : r = r' := by
      rw [Fin.ext_iff, Fin.ext_iff] at h9 h0
      ext
      simp only [Fin.val_zero] at h9 h0
      have e9 : ((9 : Fin 10) : ℕ) = 9 := rfl
      rw [e9] at h9
      omega
    rw [this]

lemma card_setOf (x : Vertex) : (setOf x).card = if stageOf x % 2 = 0 then 850 else 851 := by
  rcases x with ⟨i, _ | _, a⟩ | ⟨i, c, w, r⟩
  · have := card_glob none none (base i (pair a))
    rw [card_base, pair_card] at this
    have h0 : stageOf (.inl (i, false, a)) % 2 = 0 := by simp only [stageOf]; omega
    rw [if_pos h0, setOf]
    simpa using this
  · have := card_glob none none (base i (pair a)ᶜ)
    rw [card_base, card_compl, pair_card, Fintype.card_fin] at this
    have h0 : ¬ stageOf (.inl (i, true, a)) % 2 = 0 := by simp only [stageOf]; omega
    rw [if_neg h0, setOf]
    simpa using this
  · have := card_glob (if r = 9 then none else some (i, c, w)) (if r = 0 then none else some (i, c, w))
      (mid (i, c, w) (steps r))
    rw [card_mid] at this
    have hp : stageOf (.inr (i, c, w, r)) % 2 = (r : ℕ) % 2 := by simp only [stageOf]; omega
    simp only [hp, setOf]
    have h : ∀ r : Fin 10, (if r = 9 then (none : Option PathIndex) else some (i, c, w)).toFinset.card =
        if r = 9 then 0 else 1 := by intro r; split_ifs <;> simp
    have h' : ∀ r : Fin 10, (if r = 0 then (none : Option PathIndex) else some (i, c, w)).toFinset.card =
        if r = 0 then 0 else 1 := by intro r; split_ifs <;> simp
    rw [h, h'] at this
    revert this
    generalize (glob _ _ _).card = N
    fin_cases r <;> simp [steps]

lemma setOf_arc {x y : Vertex} (h : commutator.Arc x y) : setOf x ⊆ setOf y ∨ setOf y ⊆ setOf x := by
  obtain ⟨t, ht, c, w, h1, h2⟩ := h
  change placeOf c t w = x at h1
  change placeOf c (t + 1) w = y at h2
  subst h1 h2
  rcases stage_cases ht.le with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, r, rfl⟩
  · rw [placeOf_left, placeOf_right]
    left
    refine glob_mono (.inl rfl) (.inl rfl) ?_
    refine disjSum_mono_right _ (disjSum_mono_right _ ?_)
    exact le_compl_iff_disjoint_right.2 ((factorization_F _ _).2 ⟨c, rfl⟩)
  · obtain ⟨i, rfl⟩ : ∃ i' : Fin 26, i = i'.castSucc := ⟨⟨i, by omega⟩, rfl⟩
    have e : placeOf c (12 * (i.castSucc : ℕ) + 1 + 1) w = .inr (i, c, w, 0) := placeOf_path c i 0 w
    rw [placeOf_right, e]
    right
    refine glob_mono (.inl rfl) (.inl rfl) ?_
    exact (mid_zero (i, c, w)).le
  · rw [placeOf_path]
    by_cases hr : r = 9
    · subst hr
      have e : placeOf c (12 * (i : ℕ) + 2 + ((9 : Fin 10) : ℕ) + 1) w = .inl (i.succ, false, num c i.succ w) := by
        rw [← placeOf_left]
        congr 1
      rw [e]
      right
      refine glob_mono (.inl rfl) (.inl rfl) ?_
      exact (mid_last (i, c, w)).ge
    · have hr' : (r : ℕ) < 9 := by
        have : (r : ℕ) ≠ 9 := fun h => hr (Fin.ext h)
        omega
      obtain ⟨r', h'⟩ : ∃ r' : Fin 10, (r' : ℕ) = r + 1 := ⟨⟨r + 1, by omega⟩, rfl⟩
      have e : placeOf c (12 * (i : ℕ) + 2 + (r : ℕ) + 1) w = .inr (i, c, w, r') := by
        rw [← placeOf_path, h', add_assoc _ (r : ℕ) 1]
      rw [e]
      simp only [setOf]
      have h0 : r' ≠ 0 := by
        rintro rfl
        simp at h'
      by_cases hrz : r = 0
      · subst hrz
        have : r' = 1 := Fin.ext h'
        subst this
        left
        exact glob_mono (.inr rfl) (.inl rfl) Subset.rfl
      by_cases hr9 : r' = 9
      · subst hr9
        have : r = 8 := Fin.ext (by have : ((9 : Fin 10) : ℕ) = 9 := rfl; have : ((8 : Fin 10) : ℕ) = 8 := rfl; omega)
        subst this
        left
        exact glob_mono (.inl rfl) (.inr rfl) Subset.rfl
      · have hz : 1 ≤ (r : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hrz (Fin.ext h)
        have h9 : (r' : ℕ) ≠ 9 := fun h => hr9 (Fin.ext h)
        have hs : (steps r' : ℕ) = steps r + 1 := by simp only [steps]; omega
        have hs7 : (steps r : ℕ) < 7 := by simp only [steps]; omega
        rw [if_neg hr, if_neg hrz, if_neg hr9, if_neg h0, hs]
        exact (mid_step (i, c, w) ⟨steps r, hs7⟩).imp (glob_mono (.inr rfl) (.inr rfl))
          (glob_mono (.inr rfl) (.inr rfl))

/-- The points of `H(1701, 850)`. -/
noncomputable def groundEquiv : Ground ≃ Fin (2 * 850 + 1) := Fintype.equivFinOfCardEq card_ground

/-- **The commutator embeds in the middle levels `H(1701, 850)`.** -/
noncomputable def commutatorEmbedding : LevelEmbedding commutator 850 where
  toSet x := (setOf x).map groundEquiv.toEmbedding
  injective x y h := setOf_injective (map_injective _ h)
  card_even x h := by
    have h1 : stageOf x % 2 = 0 := Nat.even_iff.1 h
    rw [card_map, card_setOf, if_pos h1]
  card_odd x h := by
    have h1 : stageOf x % 2 = 1 := Nat.odd_iff.1 h
    rw [card_map, card_setOf, if_neg (by omega)]
  arc x y h := (setOf_arc h).imp (map_subset_map.2 ·) (map_subset_map.2 ·)

end Decomp.Commutator
