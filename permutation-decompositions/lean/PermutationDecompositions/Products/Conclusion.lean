module

public import PermutationDecompositions.Products.Threshold
public import PermutationDecompositions.ProductMoves.Conclusion
public import PermutationDecompositions.ProductEnergy.Conclusion

@[expose] public section

/-! Many regular factors of polynomial order. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Products

theorem many (reduce : Reduction) : ManyFactors := by
  intro C η hC hη hη' ε hε
  let p := ⌈C⌉₊ + 1
  have hp : C ≤ (p:ℝ) := (Nat.le_ceil C).trans
    (by exact_mod_cast (show ⌈C⌉₊ ≤ p by unfold p; omega))
  obtain ⟨k,hk⟩ := Scale.apply_reduction reduce (by unfold p; omega : 2 ≤ p+1)
    hη hη'.le hε
  refine ⟨max k 3,?_⟩
  intro r hr X _ _ G d hc hd hg hm hi
  have hr3 : 3 ≤ r := by omega
  have h1 := factor_size hr3 hp hm
  have h2 (i : Fin r) : (Fintype.card (X i) : ℝ) ≤ (r:ℝ)^(p+1) := by
    exact_mod_cast (h1 i).trans (Nat.pow_le_pow_right (by omega : 0 < r)
      (Nat.le_succ p))
  have hs : ∀ i, Nonempty (X i) := fun i => (hc i).nonempty
  have hV : Nonempty (∀ i, X i) := ⟨fun i => Classical.choice (hs i)⟩
  have hD : 0 < ∑ i, d i := (by omega : 0 < r).trans_le (product_degree hc hd hg h1).1
  obtain ⟨A,instF,instD,M,he,ht,hb⟩ := ProductMoves.exists_moves hg
  have : Nonempty A := Fintype.card_pos_iff.mp (by rw [he]; exact hD)
  have hec := ProductEnergy.bound (by omega : 1 ≤ r) hc h2
  have hred := hk r (by omega) M (L := (r:ℝ)^2 * (r:ℝ)^(p+1) * (2*(r:ℝ)^(p+1)+1)^2)
  rw [he] at hred
  exact hred (growth hr3 hc hd hg h1) (fun he' => hb (room_threshold hD hi he'))
    (ht _ (incidence_threshold hi)) hec

end Products

end

end PermutationDecompositions
