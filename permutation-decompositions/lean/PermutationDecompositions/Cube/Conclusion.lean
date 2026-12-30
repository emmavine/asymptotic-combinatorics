module

public import PermutationDecompositions.Cube.Law
public import PermutationDecompositions.Skeleton

@[expose] public section

/-! The cube law for all the coordinate hosts. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Realization Decomp Decomp.Graphs Decomp.Commutator

namespace Cube

/-- The uniform draw, pushed to embeddings of the commutator. -/
theorem law : CubeInput := by
  intro V A ι _ _ _ _ _ _ _ G M hr I J h a R w hR hw
  have hn := pool_nonempty M hr
  have hi := card_pos.mpr h.inhabited
  let : Nonempty (Tuple M 1701) := hn.to_subtype
  let : Nonempty ↥I := h.inhabited.to_subtype
  have hinj : Function.Injective subset := commutatorEmbedding.injective
  refine ⟨push (draw M I subset), push_nonneg _, sum_push _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨z,rfl⟩ := exists_of_push hφ
    exact (injective z.1 z.2.1).comp hinj
  · intro φ hφ p q hpq
    obtain ⟨z,rfl⟩ := exists_of_push hφ
    exact adjacent z.1 z.2.1 hpq
  · intro φ hφ p hp
    obtain ⟨z,rfl⟩ := exists_of_push hφ
    have hh := (color h z.1 (subset p) z.2.1).mpr z.2.2
    rw [lower I J hp] at hh
    exact hh
  · intro φ hφ p hp
    obtain ⟨z,rfl⟩ := exists_of_push hφ
    have hh := (color h z.1 (subset p) z.2.1).mpr z.2.2
    rw [upper I J hp] at hh
    exact hh
  · intro p q hpq x y
    have hne : p ≠ q := by
      have hh := hpq.stage_succ
      rintro rfl
      omega
    exact (two_prob h hr subset (hinj.ne hne) x y).trans
      (div_le_div_of_nonneg_right hR (by positivity))
  · intro p q hpq x y
    exact partner h hr subset (hinj.ne hpq) x y hw
  · intro p hp
    refine transportRows_of_uniform (by positivity) (walkNN G _) ?_
    intro x hx
    rw [one_prob h hr subset p (by rwa [lower I J hp])]
    field_simp
    ring
  · intro p hp
    refine transportRows_of_uniform (by positivity) (fun x y => walkNN G _ y x) ?_
    intro x hx
    rw [one_prob h hr subset p (by rwa [upper I J hp]), ← h.equal]
    field_simp
    ring

end Cube

end

end PermutationDecompositions
