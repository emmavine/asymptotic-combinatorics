module

public import BlockLaws.Boxes.Arithmetic

@[expose] public section

namespace BlockLaws.Boxes
open Finset

noncomputable section

variable {i j k : ℕ} {ℓ : Period i j k} {a x : Target i j k}
    {S : Finset (Target i j k)}

def corners (ℓ : Period i j k) (a : Target i j k) (S : Finset (Target i j k)) :=
  S.image (start ℓ a)

def boxes (ℓ : Period i j k) (a : Target i j k) (S : Finset (Target i j k)) :=
  (corners ℓ a S ×ˢ (univ : Finset (Tile ℓ))).image (fun p => p.1 + offset p.2)

theorem corner_matches (hx : x ∈ corners ℓ a S) : Matches ℓ a x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact start_matches _ _ _

theorem mem_corner (hx : x ∈ S) : x ∈ corners ℓ a S ↔ Matches ℓ a x :=
  ⟨corner_matches,fun h => mem_image.mpr ⟨x,hx,h.start_eq⟩⟩

theorem covered (h : GoodPeriod ℓ) (a : Target i j k) (S : Finset (Target i j k)) :
    S ⊆ boxes ℓ a S := by
  intro y hy
  obtain ⟨t,ht⟩ := decompose h a y
  exact mem_image.mpr ⟨(start ℓ a y,t),mem_product.mpr ⟨mem_image_of_mem _ hy,mem_univ _⟩,ht⟩

theorem disjoint_boxes (ℓ : Period i j k) (a : Target i j k) (S : Finset (Target i j k)) :
    Set.InjOn (fun p : Target i j k × Tile ℓ => p.1 + offset p.2)
      (↑(corners ℓ a S ×ˢ (univ : Finset (Tile ℓ))) : Set (Target i j k × Tile ℓ)) := by
  rintro ⟨x,t⟩ hx ⟨y,u⟩ hy he
  change x + offset t = y + offset u at he
  have hx' := (corner_matches (x := x) (mem_product.mp hx).1).start_add t
  have hy' := (corner_matches (x := y) (mem_product.mp hy).1).start_add u
  rw [he,hy'] at hx'
  subst y
  apply congrArg (Prod.mk x)
  funext b
  apply Fin.ext
  exact_mod_cast (show ((t b).val:ℤ) = (u b).val from congrFun (add_left_cancel he) b)

/-- Summing a function of the corner counts each corner exactly once
    for each admissible offset. -/
theorem sum_corners (ℓ : Period i j k) (a : Target i j k) (S : Finset (Target i j k))
    (p : Target i j k → ℝ) :
    ∑ y ∈ boxes ℓ a S, p (start ℓ a y) = (volume ℓ:ℝ) * ∑ x ∈ corners ℓ a S, p x := by
  rw [boxes,sum_image (disjoint_boxes ℓ a S),sum_product,mul_sum]
  apply sum_congr rfl
  intro x hx
  simp only [(corner_matches hx).start_add,sum_const,card_univ,card_tile,nsmul_eq_mul]

end
end BlockLaws.Boxes
