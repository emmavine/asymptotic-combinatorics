module

public import ArrayPermanents.Profiles.Expansion
public import SteinerMatchings.Reading.Conclusion

@[expose] public section

/-! The axial contribution at full size, also for zero coordinates. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged
open NearTransversals (herm)
open NearTransversals.Reveal (width)

namespace Profiles

variable {d n k j p l : ℕ} {w : Weights d n} {u : Bundle d n}

def pure (u : Bundle d n) (i : Fin d) :=
  Sectors.word n (u i) (∅ : Finset (Fin n)) id

theorem pure_eq (u : Bundle d n) (i : Fin d) :
    pure u i = fun z => herm (u i) z ^ n := by
  funext z
  simp [pure,Sectors.word]

theorem pure_read (hn : 0 < n) (u : Bundle d n) (i : Fin d) :
    NearTransversals.reading (pure u i) = ∏ t, conj (lift u (i,t)) := by
  rw [← laws_read,pure_eq]
  simpa only [card_empty,Nat.sub_zero,compl_empty,Directions.scaled,lift] using
    Reading.axis_value n hn ∅ (u i)

theorem weight_eq (h : Data w u) (l : ℕ) :
    orderTerm w u n l 0 = ArrayPermanents.weight w (lift u) := by
  have he : profile w u n 0 = fun z => ∏ i, pure u i (blocks z i) := by
    funext z
    rw [profile_eval h (Nat.zero_le _) le_rfl]
    simp [pure_eq,parallel,prod_pow]
  have hc := pair_cut (pure u) u l (fun _ => 0) h.peak.on
    (fun _ => Rows.word_poly _ _ _ _)
    (fun i => Rows.word_degree _ (h.peak.on i) (∅ : Finset (Fin n)) id)
  rw [orderTerm,prefactor,he,hc,ArrayPermanents.weight]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,Nat.zero_le,if_true,
    pure_read h.frame.size,Coord,Fintype.prod_prod_type]

end Profiles

end

end ArrayPermanents
