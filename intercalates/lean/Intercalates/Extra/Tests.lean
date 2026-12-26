module

public import Intercalates.Statement2

@[expose] public section

/-!
# Exact tests of the definitions of `Statement2.lean` on small orders

`TheoremSubsquares` is about orders
`4 ≤ m < n`, so it says nothing for `n ≤ 4`: the tests are on `HasSubsquare` itself.
-/

namespace Intercalates

open Finset Equiv

/-- `m` rows and `m` columns whose cells contain at most `m` symbols: the computable form of `HasSubsquare`. -/
theorem hasSubsquare_iff {n m : ℕ} (hm : m ≤ n) (F : Fin n → Perm (Fin n)) : HasSubsquare F m ↔
    ∃ R ∈ (univ : Finset (Fin n)).powersetCard m, ∃ C ∈ (univ : Finset (Fin n)).powersetCard m,
      ((R ×ˢ C).image fun p => F p.1 p.2).card ≤ m := by
  constructor
  · rintro ⟨R, C, S, hR, hC, hS, h⟩
    refine ⟨R, mem_powersetCard.2 ⟨subset_univ _, hR⟩, C, mem_powersetCard.2 ⟨subset_univ _, hC⟩,
      hS ▸ card_le_card fun s hs => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
    exact h _ (mem_product.1 hp).1 _ (mem_product.1 hp).2
  · rintro ⟨R, hR, C, hC, h⟩
    obtain ⟨S, s1, -, s2⟩ := exists_subsuperset_card_eq (subset_univ ((R ×ˢ C).image fun p => F p.1 p.2)) h
      (by simpa using hm)
    exact ⟨R, C, S, (mem_powersetCard.1 hR).2, (mem_powersetCard.1 hC).2, s2, fun i hi c hc =>
      s1 (mem_image.2 ⟨(i, c), mem_product.2 ⟨hi, hc⟩, rfl⟩)⟩

/-- The cyclic square of order 4 has a subsquare of order 2, none of order 3, and itself. -/
example : let F : Fin 4 → Perm (Fin 4) := fun i => Equiv.addLeft i
    HasSubsquare F 2 ∧ ¬HasSubsquare F 3 ∧ HasSubsquare F 4 ∧ HasSubsquare F 1 := by
  intro F
  rw [hasSubsquare_iff (by norm_num), hasSubsquare_iff (by norm_num), hasSubsquare_iff (by norm_num),
    hasSubsquare_iff (by norm_num)]
  decide +kernel

/-- The cyclic square of order 3 has no subsquare of order 2. -/
example : ¬HasSubsquare (fun i : Fin 3 => Equiv.addLeft i) 2 := by
  rw [hasSubsquare_iff (by norm_num)]
  decide +kernel

/-- There are `12` Latin rectangles of size `2 × 3`, and `216` of size `2 × 4`. -/
theorem numRectangles_2_3 : numRectangles 3 2 = 12 := by
  classical
  unfold numRectangles LatinSeq.IsRectangle
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

theorem numRectangles_2_4 : numRectangles 4 2 = 216 := by
  classical
  unfold numRectangles LatinSeq.IsRectangle
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

end Intercalates
