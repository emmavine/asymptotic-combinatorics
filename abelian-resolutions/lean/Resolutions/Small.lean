module

public import Resolutions.Basic

/-!
# A small zero-sum system without family
-/

@[expose] public section

namespace Resolutions

open Finset

/-! ## A small order for which the conditions are not sufficient -/

/-- Three parallel lines, and two empty sets. -/
def badU : Fin 5 → Finset (Fin 2 → ZMod 3) :=
  ![univ.filter fun x => x 0 = 0, univ.filter fun x => x 0 = 1, univ.filter fun x => x 0 = 2, ∅, ∅]

/-- A line through `(2, 2)` which does not meet one of the first two lines is the third one. -/
theorem third_line {t : Finset (Fin 2 → ZMod 3)} (ht : t ∈ agLines 2) (h2 : (fun _ => 2) ∈ t) {c : ZMod 3} (hc : ∀ v ∈ t, v 0 ≠ c) :
    t = badU 2 := by
  have h3 : t.card = 3 := (mem_powersetCard.1 (mem_filter.1 ht).1).2
  obtain ⟨x, u, -, rfl⟩ := mem_agLines.1 ht
  have key : ∀ a b c : ZMod 3, a ≠ c → a + b ≠ c → a + b + b ≠ c → b = 0 := by decide
  have u0 : u 0 = 0 := key (x 0) (u 0) c (hc x (by simp)) (hc (x + u) (by simp)) (hc (x + u + u) (by simp))
  have same : ∀ v ∈ ({x, x + u, x + u + u} : Finset (Fin 2 → ZMod 3)), v 0 = x 0 := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [u0]
  have x2 : x 0 = 2 := (same _ h2).symm
  refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · exact mem_filter.2 ⟨mem_univ _, (same v hv).trans x2⟩
  · rw [h3]; decide

/-- The lines of `AG(2, 3)`, five classes, `K = 3`: all the hypotheses of Theorem B hold except for the size of `W`, and there is no
family. So "for large `n`" is necessary. -/
theorem small_order : ZeroSumSystem 3 univ (agLines 2) ∧ Gaps 3 univ (agLines 2) badU ∧ (∀ i, Balanced (univ \ badU i)) ∧
    numFamilies (agLines 2) (fun i => univ \ badU i) = 0 := by
  refine ⟨⟨?_, ?_, ?_, Or.inl ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact ⟨subset_univ _, (mem_powersetCard.1 h1).2, h2⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun i => subset_univ _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Balanced; decide +kernel
  · unfold numFamilies
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨f, hf⟩ => ?_⟩
    -- the third line belongs to the class `0` and to the class `1`
    have cov : ∀ i : Fin 5, i = 0 ∨ i = 1 → (fun _ => 2 : Fin 2 → ZMod 3) ∈ univ \ badU i := by decide +kernel
    have get : ∀ i : Fin 5, i = 0 ∨ i = 1 → ∃ t : agLines 2, f t = i ∧ t.1 = badU 2 := by
      intro i hi
      obtain ⟨t, ⟨h1, h2⟩, -⟩ := (hf i _).1 (cov i hi)
      have out : ∀ v ∈ badU i, v ∉ t.1 := fun v hv => (hf i v).2 (fun q => (mem_sdiff.1 q).2 hv) t h1
      refine ⟨t, h1, ?_⟩
      rcases hi with rfl | rfl
      · exact third_line t.2 h2 (c := 0) fun v hv q => out v (mem_filter.2 ⟨mem_univ _, q⟩) hv
      · exact third_line t.2 h2 (c := 1) fun v hv q => out v (mem_filter.2 ⟨mem_univ _, q⟩) hv
    obtain ⟨t, h1, h2⟩ := get 0 (Or.inl rfl)
    obtain ⟨t', h1', h2'⟩ := get 1 (Or.inr rfl)
    have : t = t' := Subtype.ext (h2.trans h2'.symm)
    rw [this, h1'] at h1
    exact absurd h1 (by decide)

end Resolutions
