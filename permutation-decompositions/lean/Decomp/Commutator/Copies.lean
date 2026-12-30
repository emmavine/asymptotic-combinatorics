module

public import Mathlib
public import Decomp.Statement
public import Decomp.Commutator.Embedding

@[expose] public section

/-!
# Copies of the commutator in the middle levels and in the odd graphs, for all large `k`

The embedding in `H(1701, 850)` extends to `H(2k+1, k)` for `k ≥ 850`, by adding `k - 850` points to all the sets and
`k - 850` points to none. For `k > 850`, complementing the upper level gives an embedding in the odd graph.
-/

namespace Decomp.Commutator

open Finset

/-- Add `m` points to all the sets, and `m` unused points. -/
theorem LevelEmbedding.exists_extend {B : Type} {n m : ℕ} {g : Gadget B n m} {k : ℕ} (e : LevelEmbedding g k) (r : ℕ) :
    ∃ e' : LevelEmbedding g (k + r), ∃ S : Finset (Fin (2 * (k + r) + 1)), S.card = r ∧ ∀ b, S ⊆ e'.toSet b := by
  have hcard : Fintype.card (Fin (2 * k + 1) ⊕ (Fin r ⊕ Fin r)) = 2 * (k + r) + 1 := by simp; ring
  let φ := (Fintype.equivFinOfCardEq hcard).toEmbedding
  let f : B → Finset (Fin (2 * k + 1) ⊕ (Fin r ⊕ Fin r)) := fun b => (e.toSet b).disjSum ((univ : Finset (Fin r)).disjSum ∅)
  have hf : ∀ b, (f b).card = (e.toSet b).card + r := by
    intro b
    simp [f, card_disjSum]
  refine ⟨⟨fun b => (f b).map φ, fun b b' h => e.injective ?_, fun b hb => ?_, fun b hb => ?_, fun x y h => ?_⟩,
    (((∅ : Finset (Fin (2 * k + 1))).disjSum ((univ : Finset (Fin r)).disjSum (∅ : Finset (Fin r))))).map φ, ?_, fun b => ?_⟩
  · have h1 : f b = f b' := map_injective _ h
    ext p
    have h2 : (Sum.inl p : Fin (2 * k + 1) ⊕ (Fin r ⊕ Fin r)) ∈ f b ↔ Sum.inl p ∈ f b' := by rw [h1]
    simpa [f] using h2
  · rw [card_map, hf, e.card_even b hb]
  · rw [card_map, hf, e.card_odd b hb]
    ring
  · exact (e.arc x y h).imp (fun h => map_subset_map.2 (disjSum_mono_left _ h)) fun h =>
      map_subset_map.2 (disjSum_mono_left _ h)
  · simp [card_disjSum]
  · exact map_subset_map.2 (disjSum_mono_left _ (empty_subset _))

section Hosts

variable {B : Type} {n m : ℕ} {g : Gadget B n m} {k : ℕ}

lemma LevelEmbedding.card (e : LevelEmbedding g k) (b : B) :
    (e.toSet b).card = if g.stage b % 2 = 0 then k else k + 1 := by
  split_ifs with h
  · exact e.card_even b (Nat.even_iff.2 h)
  · exact e.card_odd b (Nat.odd_iff.2 (by omega))

/-- The gadget in the middle levels: an injective map, sending arcs to edges, the even stages to the level `k`. -/
theorem LevelEmbedding.exists_middleLevels (e : LevelEmbedding g k) :
    ∃ f : B → {A : Finset (Fin (2 * k + 1)) // A.card = k ∨ A.card = k + 1}, Function.Injective f ∧
      (∀ b, (f b).1.card = if g.stage b % 2 = 0 then k else k + 1) ∧
      ∀ x y, g.Arc x y → (middleLevels k).Adj (f x) (f y) := by
  refine ⟨fun b => ⟨e.toSet b, by rw [e.card]; split_ifs <;> simp⟩, fun x y h => e.injective (congrArg Subtype.val h),
    e.card, fun x y h => ?_⟩
  have hs := h.stage_succ
  have hx := e.card x
  have hy := e.card y
  have hne : e.toSet x ≠ e.toSet y := by
    intro h'
    rw [h', hy, hs] at hx
    split_ifs at hx <;> omega
  exact (e.arc x y h).imp (fun h => h.ssubset_of_ne hne) fun h => h.ssubset_of_ne hne.symm

/-- The gadget in the odd graph: complement the sets of the odd stages. A point common to all the sets separates the images
of the two parities. -/
theorem LevelEmbedding.exists_oddGraph (e : LevelEmbedding g k) {p : Fin (2 * k + 1)} (hp : ∀ b, p ∈ e.toSet b) :
    ∃ f : B → Subsets (2 * k + 1) k, Function.Injective f ∧ ∀ x y, g.Arc x y → (oddGraph k).Adj (f x) (f y) := by
  let s : B → Finset (Fin (2 * k + 1)) := fun b => if g.stage b % 2 = 0 then e.toSet b else (e.toSet b)ᶜ
  have hs : ∀ b, (s b).card = k := by
    intro b
    have := e.card b
    simp only [s]
    split_ifs with h
    · rwa [if_pos h] at this
    · rw [if_neg h] at this
      rw [card_compl, Fintype.card_fin, this]
      omega
  have hinj : Function.Injective s := by
    intro x y h
    simp only [s] at h
    split_ifs at h
    · exact e.injective h
    · exact absurd (h ▸ hp x) (by simpa using hp y)
    · exact absurd (h ▸ hp y) (by simpa using hp x)
    · exact e.injective (compl_injective h)
  refine ⟨fun b => ⟨s b, hs b⟩, fun x y h => hinj (congrArg Subtype.val h), fun x y h => ⟨fun h' => ?_, ?_⟩⟩
  · have h1 := hinj (congrArg Subtype.val h')
    have := h.stage_succ
    rw [h1] at this
    omega
  · have hst := h.stage_succ
    have hx := e.card x
    have hy := e.card y
    change Disjoint (s x) (s y)
    simp only [s]
    by_cases h0 : g.stage x % 2 = 0
    · rw [if_pos h0, if_neg (by omega)]
      rw [if_pos h0] at hx
      rw [if_neg (by omega)] at hy
      refine le_compl_iff_disjoint_right.1 ?_
      rw [compl_compl]
      refine (e.arc x y h).resolve_right fun h' => ?_
      have := card_le_card h'
      omega
    · rw [if_neg h0, if_pos (by omega)]
      rw [if_neg h0] at hx
      rw [if_pos (by omega)] at hy
      refine (le_compl_iff_disjoint_right.1 ?_).symm
      rw [compl_compl]
      refine (e.arc x y h).resolve_left fun h' => ?_
      have := card_le_card h'
      omega

end Hosts

/-- **Copies of the commutator in the middle levels**, `k ≥ 850`. -/
theorem commutator_middleLevels {k : ℕ} (hk : 850 ≤ k) :
    ∃ f : Vertex → {A : Finset (Fin (2 * k + 1)) // A.card = k ∨ A.card = k + 1}, Function.Injective f ∧
      (∀ b, (f b).1.card = if commutator.stage b % 2 = 0 then k else k + 1) ∧
      ∀ x y, commutator.Arc x y → (middleLevels k).Adj (f x) (f y) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨e, -⟩ := commutatorEmbedding.exists_extend r
  exact e.exists_middleLevels

/-- **Copies of the commutator in the odd graphs**, `k > 850`. -/
theorem commutator_oddGraph {k : ℕ} (hk : 850 < k) :
    ∃ f : Vertex → Subsets (2 * k + 1) k, Function.Injective f ∧
      ∀ x y, commutator.Arc x y → (oddGraph k).Adj (f x) (f y) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk.le
  obtain ⟨e, S, hS, hSe⟩ := commutatorEmbedding.exists_extend r
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < S.card by omega)
  exact e.exists_oddGraph fun b => hSe b hp

end Decomp.Commutator
