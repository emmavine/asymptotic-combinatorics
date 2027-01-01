module

public import ArrayPermanents.Layers.Raw

@[expose] public section

/-! Only the axial term and masks of size at least two remain. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi
open NearTransversals (herm)

namespace Layers

variable {d n : ℕ} {w : Weights d n} {u : Bundle d n} {s : Finset (Fin d)}

abbrev Mask (d : ℕ) := {s : Finset (Fin d) // 2 ≤ s.card}

def part (w : Weights d n) (u : Bundle d n) (z : Point d n) (s : Mask d) :=
  term s.val (coeff w u s.val) u z * axis u z s.val

theorem mask_sum (f : Finset (Fin d) → ℂ) :
    ∑ s : Mask d, f s.val = ∑ s : Finset (Fin d), if 2 ≤ s.card then f s else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (fun s => by simp) f).symm

theorem Data.expansion (h : Data w u) (z : Point d n) :
    main w z = (level w (lift u):ℂ) * (∏ i, parallel u z i) + ∑ s, part w u z s := by
  have he (s : Finset (Fin d)) :
      raw w u z s * axis u z s =
      (if s = ∅ then (level w (lift u):ℂ) * (∏ i, parallel u z i) else 0) +
      (if 2 ≤ s.card then term s (coeff w u s) u z * axis u z s else 0) := by
    by_cases h0 : s = ∅
    · simp [h0,h.empty,axis]
    rw [if_neg h0,zero_add]
    have hn := nonempty_iff_ne_empty.mpr h0
    by_cases hs : 2 ≤ s.card
    · rw [if_pos hs,h.reduced z hn]
    rw [if_neg hs]
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by have := card_pos.mpr hn; omega)
    rw [h.singleton,zero_mul]
  rw [h.layers]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [← mask_sum (fun s => term s (coeff w u s) u z * axis u z s)]
  rfl

end Layers

end

end ArrayPermanents
