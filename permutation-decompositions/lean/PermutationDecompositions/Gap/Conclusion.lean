module

public import PermutationDecompositions.Gap.Blocks
public import PermutationDecompositions.Skeleton

@[expose] public section

/-! Regularity, balanced sides, and the normalized block inequality. -/

namespace PermutationDecompositions.Gap

open Finset Decomp Realization
open scoped Classical

variable {V A ι : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable [Fintype A] [Nonempty A] {G : SimpleGraph V} {I J : Finset V}

theorem regular (M : Moves G A ι) : Decomp.IsRegular G (Fintype.card A) := by
  intro x
  have he : G.neighborSet x = Set.range (fun t => M.step t x) := by
    ext y
    constructor
    · exact fun h => M.all x y h
    · rintro ⟨t, rfl⟩
      exact M.adjacent t x
  rw [he, Set.ncard_range_of_injective (M.distinct x), Nat.card_eq_fintype_card]

private theorem balanced (M : Moves G A ι)
    (hi : ∀ x y, G.Adj x y → (x ∈ I ↔ y ∉ I)) : Sides G I Iᶜ := by
  obtain ⟨t⟩ := ‹Nonempty A›
  have iff_step (x : V) : x ∈ I ↔ M.step t x ∈ Iᶜ :=
    (hi _ _ (M.adjacent t x)).trans mem_compl.symm
  have he : I.card = Iᶜ.card := by
    refine card_bij (fun x _ => M.step t x) (fun x hx => (iff_step x).mp hx)
      (fun _ _ _ _ h => (M.step t).injective h) ?_
    intro y hy
    obtain ⟨x, rfl⟩ := (M.step t).surjective y
    exact ⟨x, (iff_step x).mpr hy, rfl⟩
  refine ⟨.inr ⟨rfl, fun x y ha => (hi x y ha).trans mem_compl.symm⟩, ?_, he⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  by_cases hx : x ∈ I
  · exact ⟨x, hx⟩
  · exact ⟨M.step t x, (hi _ _ (M.adjacent t x).symm).mpr hx⟩

private theorem normalize {d : ℕ} (hd : 0 < (d : ℝ)) {c L : ℝ} (hc : 0 ≤ c)
    (hsmall : 2 * d * L * c ≤ 1) (h : ∀ f g : V → ℝ, ∃ m,
      (∑ x ∈ I, (f x - m)^2) + (∑ y ∈ J, (g y - m)^2) ≤ 2 * L * block G I J f g) :
    HasBlockGap (walkMatrix G d) I J c := by
  intro f g
  obtain ⟨m, hm⟩ := h f g
  refine ⟨m, ?_⟩
  have hw : (∑ x ∈ I, ∑ y ∈ J, walkMatrix G d x y * (f x - g y)^2) =
      (d : ℝ)⁻¹ * block G I J f g := by
    simp only [walkMatrix, block, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> simp
  rw [hw, le_inv_mul_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hc) hd.le).trans ?_
  calc
    _ = (2 * d * L * c) * block G I J f g := by ring
    _ ≤ 1 * block G I J f g := mul_le_mul_of_nonneg_right hsmall (block_nonneg _ _ _ _ _)
    _ = _ := one_mul _

theorem gap : GapInput := by
  intro V A ι _ _ _ _ _ _ _ _ G M L c h hc hsmall
  have hd : 0 < (Fintype.card A : ℝ) := by positivity
  refine ⟨regular M, ?_⟩
  by_cases hb : TwoSides G
  · obtain ⟨I, hi⟩ := hb
    exact ⟨I, Iᶜ, balanced M hi, normalize hd hc hsmall (bipartite h hi)⟩
  · exact ⟨univ, univ, ⟨.inl ⟨rfl, rfl⟩, univ_nonempty, rfl⟩,
      normalize hd hc hsmall (full h hb)⟩

end PermutationDecompositions.Gap
