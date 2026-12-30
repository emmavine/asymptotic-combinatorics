module

public import PermutationDecompositions.Data

@[expose] public section

/-! Right translations and the coordinates changed by a step. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equiv

namespace Permutations

variable {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (h : Sparse s ι T)

include h in
theorem not_identity (t : ↥T) : t.val ≠ 1 :=
  fun e => h.one (e ▸ t.property)

include h in
theorem step_commute (t u : ↥T) (hd : Disjoint (ι t.val).support (ι u.val).support) :
    Commute (Equiv.mulRight t.val) (Equiv.mulRight u.val) := by
  have he : t.val * u.val = u.val * t.val := by
    apply h.faithful
    rw [map_mul,map_mul]
    exact (Perm.disjoint_iff_disjoint_support.mpr hd).commute.eq
  apply Perm.ext
  intro x
  change x * u.val * t.val = x * t.val * u.val
  rw [mul_assoc,mul_assoc,he]

/-- Right translations indexed by the symmetric generating set. -/
def scheme (h : Sparse s ι T) : Moves (cayley T) (↥T) (Fin n) where
  step t := Equiv.mulRight t.val
  coord x i := (ι x i).val
  supp t := (ι t.val).support
  separate := by
    intro x y he
    exact h.faithful (Perm.ext fun i => Fin.ext (congrFun he i))
  changes := by
    intro t x i
    change (ι (x * t.val) i).val ≠ (ι x i).val ↔ i ∈ (ι t.val).support
    rw [map_mul,Perm.mul_apply,Perm.mem_support]
    exact not_congr ⟨fun e => (ι x).injective (Fin.ext e), fun e => by rw [e]⟩
  moves := by
    intro t
    rw [nonempty_iff_ne_empty,Ne,Perm.support_eq_empty_iff]
    exact fun e => not_identity h t (h.faithful (e.trans (map_one ι).symm))
  commute := step_commute h
  adjacent := by
    intro t x
    change (cayley T).Adj x (x * t.val)
    refine ⟨fun e => not_identity h t (mul_left_cancel (e.symm.trans (mul_one x).symm)),Or.inl ?_⟩
    rw [inv_mul_cancel_left]
    exact t.property
  all := by
    intro x y hxy
    have hm : x⁻¹ * y ∈ T := by
      rcases hxy.2 with hm|hm
      · exact hm
      simpa using h.inverse _ hm
    exact ⟨⟨_,hm⟩,mul_inv_cancel_left x y⟩
  distinct := by
    intro x t u e
    exact Subtype.ext (mul_left_cancel (show x * t.val = x * u.val from e))

end Permutations

end

end PermutationDecompositions
