module

public import RainbowMatchings.Packing.Orders

@[expose] public section

/-! Weighted sums over all orderings, including diagonal terms. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model Reading Function

namespace Packing

variable {n j m : ℕ} {s : Fin n} {v : Fin j → Tile n}

def Supported (s : Fin n) (U : Tile n → ℂ) : Prop :=
  ∀ e, U e ≠ 0 → e.1 ≠ e.2.1 → Valid s e

theorem weighted (hm : n = 2*m) (hj : j ≤ m) {U : Tile n → ℂ} (hb : Supported s U)
    (v : Fin j → Tile n) :
    (∏ i, U (v i)) * ArrayPermanents.Multi.pair (word s v m) ArrayPermanents.Multi.test =
      if unordered v ∈ packings s j then (∏ i, U (v i)) * readFactor n m j else 0 := by
  by_cases h0 : (∏ i, U (v i)) = 0
  · simp [h0]
  by_cases hx : Injective (vertices v)
  · have ha : ∀ i, Valid s (v i) := by
      intro i
      refine hb _ (fun h => h0 (prod_eq_zero (mem_univ i) h)) ?_
      intro he
      have ht := hx (show vertices v (i,0) = vertices v (i,1) from he)
      exact (by decide : (0:Fin 2) ≠ 1) (congrArg Prod.snd ht)
    rw [word_eq hm hj s v (fun i => (ha i).2)]
    by_cases hc : Injective (labels v)
    · rw [if_pos ⟨hx,hc⟩,if_pos (reverse ha hx hc)]
    · rw [if_neg (fun h => hc h.2),if_neg (fun h => hc (forward h).2.2),mul_zero]
  · rw [word_read hm hj,vertex_read (Fin.pos s) (by omega),if_neg hx,
      zero_mul,mul_zero,if_neg (fun h => hx (forward h).2.1)]

def ordered (s : Fin n) (U : Tile n → ℂ) (m j : ℕ) (u : PairVec n) :=
  ∑ v : Fin j → Tile n, (∏ i, U (v i)) * word s v m u

theorem word_poly (s : Fin n) (v : Fin j → Tile n) (m : ℕ) :
    Contour.Poly (word s v m) := by
  apply Contour.Poly.mul
  · apply block_poly
    refine Contour.Poly.mul ?_ (Laws.linear_poly.pow _)
    unfold letter
    apply Contour.Poly.prod
    exact fun _ _ => ((Contour.Poly.const _).mul (Contour.Poly.coord _)).mul
      ((Contour.Poly.const _).mul (Contour.Poly.coord _))
  · apply block_poly
    refine Contour.Poly.mul ?_ (Laws.linear_poly.pow _)
    refine Contour.Poly.mul ?_ ((show Contour.Poly (alt s) by
      rw [show alt s = axial (Reading.axis s) from (funext (axis_eq s)).symm]
      exact axial_poly _).pow _)
    unfold letter
    apply Contour.Poly.prod
    exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

theorem ordered_read (hm : n = 2*m) (hj : j ≤ m) {U : Tile n → ℂ} (hb : Supported s U) :
    ArrayPermanents.Multi.pair (ordered s U m j) ArrayPermanents.Multi.test =
      (j.factorial:ℂ) * (∑ F ∈ packings s j, ∏ e ∈ F, U e) * readFactor n m j := by
  have hc : ∀ F ∈ packings s j, F.card = j := fun _ h => (mem.mp h).1
  unfold ordered
  rw [ArrayPermanents.Multi.pair_sum _ (fun v => word s v m)
    (fun v => ∏ i, U (v i)) (fun v _ => word_poly _ _ _) ArrayPermanents.Multi.test_poly,
    ← ordering_sum U _ hc,sum_mul,sum_filter]
  exact sum_congr rfl fun v _ => weighted hm hj hb v

end Packing

end

end RainbowMatchings
