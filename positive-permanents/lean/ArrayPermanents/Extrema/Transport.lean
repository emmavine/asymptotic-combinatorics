module

public import ArrayPermanents.Extrema.Fibres
public import ArrayPermanents.Extrema.Visits

@[expose] public section

/-! Translations and uniform single-cell incidences on a simple model. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Groups (translation translation_label translation_to)

variable {G : Type} [AddCommGroup G] {a : Labels d n G} {S : Finset (Cell d n)}

theorem move_diagonal (p : Fin d → Equiv.Perm (Fin n)) (e : Equiv.Perm (Cell d n))
    (he : ∀ x i, e x i = p i (x i)) (hs : S ∈ diagonals d n n) :
    S.image e ∈ diagonals d n n := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
  · rw [card_image_of_injective _ e.injective,diag_card hs]
  · intro i
    have hh : (S.image e).image (fun x => x i) = (S.image (fun x => x i)).image (p i) := by
      rw [image_image,image_image]
      exact image_congr (fun x _ => he x i)
    rw [hh,card_image_of_injective _ (p i).injective,card_image_of_injective _ e.injective]
    exact (mem_filter.mp hs).2 i

theorem through_le (ha : Regular a 1) {u v : Cell d n} (hu : defect a u = 0)
    (hv : defect a v = 0) : throughOne (model a 1) u ≤ throughOne (model a 1) v := by
  let b := fun i => Equiv.ofBijective (a i) (ha.bijective i)
  let s := fun i => a i (v i) - a i (u i)
  let p := fun i => translation (b i) (s i)
  let e : Equiv.Perm (Cell d n) := Equiv.piCongrRight p
  have he (x : Cell d n) (i : Fin d) : e x i = p i (x i) := rfl
  have he' : e u = v := funext fun i => translation_to (b i) _ _
  have hx (x : Cell d n) : model a 1 (e x) = model a 1 x := by
    have ht (i : Fin d) : a i (e x i) = a i (x i) + s i :=
      translation_label (b i) _ _
    have hs : ∑ i, s i = 0 := by
      unfold defect at hu hv
      simp only [s,sum_sub_distrib,hu,hv,sub_zero]
    have heq : defect a (e x) = defect a x := by
      simp only [defect,ht,sum_add_distrib,hs,add_zero]
    rw [model,model,heq]
  let T (x : Cell d n) := (diagonals d n n).filter (fun S => x ∈ S)
  have hsub : (T u).image (Finset.image e) ⊆ T v := by
    intro W hW
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hW
    obtain ⟨hs,hu⟩ := mem_filter.mp hR
    exact mem_filter.mpr ⟨move_diagonal p e he hs,mem_image.mpr ⟨u,hu,he'⟩⟩
  calc
    _ = ∑ W ∈ (T u).image (Finset.image e), productOn (model a 1) W := by
      rw [sum_image (image_injective e.injective).injOn]
      exact sum_congr rfl fun R _ => by
        rw [productOn,productOn,prod_image e.injective.injOn]
        exact prod_congr rfl fun x _ => (hx x).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun S _ _ => signs (model_valid ha one_pos) S)

theorem through_model (hd : 2 ≤ d) (hn : 0 < n) (ha : Regular a 1) (u : Cell d n) :
    throughOne (model a 1) u =
      model a 1 u * (permanent (model a 1) n / (n:ℝ)^(d-2)) := by
  have hz (x : Cell d n) (hx : defect a x ≠ 0) : throughOne (model a 1) x = 0 := by
    exact sum_eq_zero fun S hS =>
      prod_eq_zero (mem_filter.mp hS).2 (by simp [model,hx])
  by_cases hu : defect a u = 0
  · have hh (x : Cell d n) : throughOne (model a 1) x =
        model a 1 x * throughOne (model a 1) u := by
      by_cases hx : defect a x = 0
      · have ht := le_antisymm (through_le ha hx hu) (through_le ha hu hx)
        simpa [model,hx] using ht
      simp [hz x hx,model,hx]
    have ht := through_total (model a 1)
    rw [sum_congr rfl (fun x _ => hh x),← sum_mul,
      (model_valid ha one_pos).mass (by omega) hn] at ht
    have he : (n:ℝ)^(d-1) = n * (n:ℝ)^(d-2) := by
      rw [← pow_succ',show d - 2 + 1 = d - 1 by omega]
    rw [he,mul_assoc] at ht
    have hp : (n:ℝ) ≠ 0 := by positivity
    rw [show model a 1 u = 1 by simp [model,hu],one_mul,eq_div_iff (by positivity),mul_comm]
    exact mul_left_cancel₀ hp ht
  simp [hz u hu,model,hu]

end

end ArrayPermanents.Extrema
