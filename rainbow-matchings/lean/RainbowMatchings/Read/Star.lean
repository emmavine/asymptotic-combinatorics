module

public import RainbowMatchings.Read.Basic

@[expose] public section

/-! Only one copy of the omitted symbol can occur in a surviving term. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model NearTransversals.Moments

namespace Reading

variable {n j m : ℕ} {s : Fin n}

def addStar (s : Fin n) (f : Fin j → Fin n) (k : ℕ) : Fin j ⊕ Fin k → Fin n :=
  Sum.elim f (fun _ => s)

theorem one_star {f : Fin j → Fin n} (hs : ∀ i, f i ≠ s) :
    Function.Injective (addStar s f 1) ↔ Function.Injective f := by
  constructor
  · intro h a b he
    exact Sum.inl.inj (h (show addStar s f 1 (.inl a) = addStar s f 1 (.inl b) from he))
  · rintro h (a | a) (b | b) he
    · exact congrArg Sum.inl (h he)
    · exact False.elim (hs a he)
    · exact False.elim (hs b he.symm)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

theorem star_index {f : Fin j → Fin n} {k : ℕ} (hs : ∀ i, f i ≠ s)
    (hi : Function.Injective (addStar s f k))
    (hm : s ∈ univ.image (addStar s f k)) : k = 1 := by
  obtain ⟨i,_,he⟩ := mem_image.mp hm
  rcases i with i|i
  · exact False.elim (hs i he)
  · have hl := i.isLt
    by_contra hk
    have H := hi (show addStar s f k (.inr ⟨0,by omega⟩) =
      addStar s f k (.inr ⟨1,by omega⟩) from rfl)
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (Sum.inr.inj H))

def marked (s : Fin n) (f : Fin j → Fin n) (k : ℕ) (w : Plane n) : ℂ :=
  (∏ i, letter w (f i)) * letter w s^k * alt s w^(n-(j+k))

theorem marked_poly (s : Fin n) (f : Fin j → Fin n) (k : ℕ) :
    Contour.Poly (marked s f k) := by
  have hp : Contour.Poly (alt s) := by
    rw [show alt s = axial (axis s) from (funext (axis_eq s)).symm]
    exact axial_poly _
  unfold marked letter
  refine ((Contour.Poly.mul ?_ (((Contour.Poly.const _).mul
    (Contour.Poly.coord _)).pow k))).mul (hp.pow _)
  exact Contour.Poly.prod _ (f:=fun i w => (Real.sqrt n : ℂ)*w (f i))
    (fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _))

theorem marked_read (s : Fin n) (f : Fin j → Fin n) {k : ℕ} (hj : j+k ≤ n) :
    reading (marked s f k) = if Function.Injective (addStar s f k) then
      weight n (j+k) * ∏ x ∈ univ \ univ.image (addStar s f k), conj (axis s x) else 0 := by
  have H := read_retained (axis s) univ (addStar s f k) (by simpa using hj)
  have he (w : Plane n) : (∏ i, letter w (addStar s f k i)) =
      (∏ i, letter w (f i)) * letter w s ^ k := by
    simp [Fintype.prod_sum_type,addStar]
  unfold marked
  simp only [he,axis_eq,card_univ,Fintype.card_sum,Fintype.card_fin,coe_univ,Set.injOn_univ,
    marked] at H
  exact H

theorem marked_zero {f : Fin j → Fin n} {k : ℕ} (hj : j+k ≤ n)
    (hs : ∀ i, f i ≠ s) (hk : k ≠ 1) : reading (marked s f k) = 0 := by
  rw [marked_read s f hj]
  split
  · rename_i hi
    have hm : s ∉ univ.image (addStar s f k) := fun h => hk (star_index hs hi h)
    rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ s, hm⟩) (by simp [axis]),mul_zero]
  · rfl

theorem marked_one {f : Fin j → Fin n} (hj : j+1 ≤ n) (hs : ∀ i, f i ≠ s) :
    reading (marked s f 1) = if Function.Injective f then
      weight n (j+1) * p n^(n-(j+1)) else 0 := by
  simp only [marked_read s f hj,one_star hs]
  split
  · rename_i hi
    have hm : s ∈ univ.image (addStar s f 1) :=
      mem_image.mpr ⟨Sum.inr 0,mem_univ _,rfl⟩
    have he : (univ \ univ.image (addStar s f 1)).card = n-(j+1) := by
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ ((one_star hs).mpr hi)]
      simp
    rw [← he,← prod_const]
    apply congrArg (weight n (j+1) * ·)
    refine prod_congr rfl fun i h => ?_
    have hne : i ≠ s := fun h₁ => (mem_sdiff.mp h).2 (h₁.symm ▸ hm)
    rw [axis,if_neg hne,conj_p]
  · rfl

end Reading

end

end RainbowMatchings
