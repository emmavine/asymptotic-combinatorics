module

public import PlexMaximum.Rare.Lift.Scores

@[expose] public section

/-! The two weighted estimates account for every simple lift of every duplex. -/

namespace PlexMaximum.Rare

open LatinPlexes Lift
open scoped Classical

noncomputable section

theorem lift_bound : LiftBound := by
  intro hb hp q hq a
  obtain ⟨hl,hd⟩ := hp a
  have hm : 0 < 2*(3*q) := by have := NeZero.pos q; omega
  have hL : IsLatin (twist a) := hl
  rw [← choices_card]
  refine two_weights hb hm (regular hL (high_law a)) (regular hL (low_law a)) ?_
  intro p h
  rw [placed_product _ h,placed_product _ h]
  have ht := projected_mem h
  have hc := (Upper.mem.mp ht).1
  rcases hd _ ht with hz | hu
  · exact Or.inr (low_product _ hc hz)
  · exact Or.inl (high_product _ hc hu)

end

end PlexMaximum.Rare

