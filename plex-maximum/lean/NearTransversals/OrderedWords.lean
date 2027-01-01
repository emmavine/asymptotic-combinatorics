module

public import NearTransversals.Orderings
public import NearTransversals.ProjectedRead
public import NearTransversals.MarkExtraction

@[expose] public section

/-! Ordered words of triples, tested against the square-free polynomial. -/

namespace NearTransversals

open Finset Prox Moments
open scoped Classical

noncomputable section

variable {n k : ℕ}

def side (v : Fin k → Entry n) (i : Fin 3) (t : Fin k) := putEquiv n 0 (v t) i

theorem side_zero (v : Fin k → Entry n) : side v 0 = Prod.fst ∘ v := rfl
theorem side_one (v : Fin k → Entry n) : side v 1 = (fun t => t.2.1) ∘ v := rfl
theorem side_two (v : Fin k → Entry n) : side v 2 = (fun t => t.2.2) ∘ v := rfl

theorem diag_iff (v : Fin k → Entry n) :
    unordered v ∈ diagonals n k ↔ ∀ i, Function.Injective (side v i) := by
  have he : Diagonal (unordered v) ∧ (unordered v).card = k ↔
      (unordered (side v 0)).card = k ∧ (unordered (side v 1)).card = k ∧
        (unordered (side v 2)).card = k := by
    rw [side_zero,side_one,side_two]
    unfold Diagonal unordered
    simp only [image_image]
    constructor
    · rintro ⟨⟨h0,h1,h2⟩,h⟩
      exact ⟨h0.trans h,h1.trans h,h2.trans h⟩
    · rintro ⟨h0,h1,h2⟩
      have hv : (univ.image v).card = k := by
        have hi : Function.Injective (Prod.fst ∘ v) := (unordered_card _).mp h0
        exact (unordered_card _).mpr hi.of_comp
      exact ⟨⟨h0.trans hv.symm,h1.trans hv.symm,h2.trans hv.symm⟩,hv⟩
  simp only [diagonals,mem_filter,mem_powersetCard,subset_univ,true_and]
  rw [and_comm,he,unordered_card,unordered_card,unordered_card]
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2,
    fun h => ⟨h 0,h 1,h 2⟩⟩

def orderedBlock (v : Fin k → Entry n) (i : Fin 3) (z : Plane n) :=
  (∏ t, letter z (side v i t)) * axial (fun _ => 1) z^(n-k)

def orderedForm (v : Fin k → Entry n) (z : Point n) := ∏ i, orderedBlock v i (block z i)

theorem ordered_read (hk : k ≤ n) (v : Fin k → Entry n) (i : Fin 3) :
    reading (orderedBlock v i) = if Function.Injective (side v i) then weight n k else 0 := by
  have he := read_retained (fun _ => (1:ℂ)) univ (side v i) (by simpa using hk)
  unfold orderedBlock
  simpa only [card_univ,Fintype.card_fin,coe_univ,Set.injOn_univ,map_one,prod_const_one,mul_one]
    using he

theorem ordered_pairing (hk : k ≤ n) (v : Fin k → Entry n) :
    pairing (orderedForm v) test =
      if unordered v ∈ diagonals n k then weight n k ^ 3 else 0 := by
  unfold orderedForm
  rw [pairing_blocks]
  simp only [diag_iff,ordered_read hk]
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem ordered_eq (hn : 0 < n) (v : Fin k → Entry n) (z : Point n) :
    orderedForm v z =
      (∏ t, boxProd (scaled z) (putEquiv n 0 (v t))) * freeForm z^(n-k) := by
  have he (i : Fin 3) : axial (fun _ => 1) (block z i) = overlap (center n) z i := by
    have ht := axial_scaled hn (center n) z i
    rw [scaled_center hn] at ht
    exact ht
  simp only [orderedForm,orderedBlock,he,prod_mul_distrib,prod_pow,freeForm]
  rw [prod_comm]
  rfl

theorem ordered_poly (hn : 0 < n) (v : Fin k → Entry n) : Contour.Poly (orderedForm v) := by
  rw [funext (ordered_eq hn v)]
  apply Contour.Poly.mul _ (freeForm_poly.pow _)
  apply Contour.Poly.prod
  intro t _
  unfold boxProd
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

end

end NearTransversals
