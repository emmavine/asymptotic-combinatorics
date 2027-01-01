module

public import LatinPlexes.Lifts.Inverse

@[expose] public section

/-! Summing the deficit factorials over all simple lifts. -/

namespace LatinPlexes.Lifts

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Entry Diagonal)
open LatinPlexes.Fibres LatinPlexes.Tensor

variable {n r k : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

theorem fiber_sum (hs : S ∈ plexes L r k) :
    (∑ _D ∈ (simple L r k).filter (fun D => D.image cell = S), cost L r S) =
      r.factorial^(3*n) := by
  obtain ⟨hc,hb⟩ := Upper.mem.mp hs
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,fiber_card hc,weighted_card hb]

theorem exact_lifts : ExactLifts := by
  intro n r k L
  have hp : ∀ D ∈ simple L r k, D.image cell ∈ plexes L r k :=
    fun _ hd => projection_mem hd
  refine ⟨hp,?_⟩
  have he := sum_fiberwise_of_maps_to' (g := fun D : Finset (Entry (r*n)) => D.image cell)
    hp (cost L r)
  rw [← he]
  calc
    _ = ∑ _S ∈ plexes L r k, r.factorial^(3*n) :=
      sum_congr rfl fun _ hs => fiber_sum hs
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,count]

end

end LatinPlexes.Lifts
