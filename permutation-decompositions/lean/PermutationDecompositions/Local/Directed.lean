module

public import PermutationDecompositions.Local.Orient

@[expose] public section

/-! A rectangular Cauchy–Schwarz estimate over oriented edges. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Local

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {H K : ℝ}

variable {U S T : Finset V} {R : V → V → Prop}

def pairs (S T : Finset V) (R : V → V → Prop) : Finset (V × V) :=
  (S ×ˢ T).filter fun z => R z.1 z.2

def form (S T : Finset V) (R : V → V → Prop) (f g : V → ℝ) : ℝ :=
  ∑ z ∈ pairs S T R, |f z.1| * |g z.2|

theorem form_eq (S T : Finset V) (R : V → V → Prop) (f g : V → ℝ) :
    form S T R f g = ∑ x ∈ S, ∑ y ∈ T, if R x y then |f x| * |g y| else 0 := by
  rw [form,pairs,sum_filter,sum_product]

theorem row (h : Orientation G U K R) (S T : Finset V) (f : V → ℝ) :
    ∑ z ∈ pairs S T R, |f z.1|^2 ≤ K * ∑ x ∈ S, f x ^ 2 := by
  rw [pairs,sum_filter,sum_product,mul_sum]
  apply sum_le_sum
  intro x _
  dsimp only
  rw [← sum_filter,sum_const,nsmul_eq_mul,sq_abs]
  exact mul_le_mul_of_nonneg_right
    (((Nat.cast_le (α := ℝ)).mpr (card_le_card (filter_subset_filter _ (subset_univ T)))).trans
      (h.out x)) (sq_nonneg _)

include M in
theorem column (h : Orientation G U K R) (S T : Finset V) (g : V → ℝ) :
    ∑ z ∈ pairs S T R, |g z.2|^2 ≤ (Fintype.card A : ℝ) * ∑ y ∈ T, g y ^ 2 := by
  rw [pairs,sum_filter,sum_product,sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  dsimp only
  rw [← sum_filter,sum_const,nsmul_eq_mul,sq_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he : S.filter (fun x => R x y) ⊆ univ.image (fun a => M.step a y) := by
    intro x hx
    obtain ⟨t,ht⟩ := M.all y x (h.valid x y (mem_filter.mp hx).2).2.2.symm
    exact mem_image.mpr ⟨t,mem_univ _,ht⟩
  exact_mod_cast (card_le_card he).trans (card_image_le.trans (card_univ.le))

include M in
theorem directed (h : Orientation G U K R) (S T : Finset V) (f g : V → ℝ) :
    (form S T R f g)^2 ≤ K * (Fintype.card A : ℝ) *
      (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (pairs S T R)
    (fun z => |f z.1|) (fun z => |g z.2|)
  have hp := row h S T f
  have hn : 0 ≤ ∑ z ∈ pairs S T R, |f z.1|^2 := by positivity
  refine hc.trans ((mul_le_mul hp (column M h S T g) (by positivity) (hn.trans hp)).trans ?_)
  exact le_of_eq (by ring)

end Local

end

end PermutationDecompositions
