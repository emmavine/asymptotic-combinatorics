module

public import BlockLaws.High.Greedy
public import BlockLaws.High.Tails

@[expose] public section

/-!
# Large block frequencies under independent colours

The same constants work for all finite arrays subject to the given
weight bound and short generating combinations.
-/

namespace BlockLaws.High

open Finset Exposure Real

theorem squaredBound : SquaredBound := by
  intro L δ hL hδ n D i j A p q h u l T b hA hG hp hq hp' hq' hh hu hπ hT hm hl hn
  have hn' := size_pos hl hn
  obtain ⟨a,c,v,hv,hf,hsep⟩ := separated_mark hL hu hπ hG hm
  obtain ⟨S,hs,hi⟩ := select_rows hδ hA hv hf hn
  refine (couple A T S hp hq b hh).trans ?_
  refine row_exposure hL hδ hh hl hn' hp hp' hA hv a hs hi _ (by positivity) ?_ ?_
  · intro R
    exact avg_le (iid_law (Fin n) hq) (fun Y => exp_loss_le_one A T S R Y h)
  · intro R hr
    exact column_exposure hL hδ hh hl hu hn' hq hq' hA hT hv hsep hs hr

/-- Uniform large-frequency estimate before imposing either margin. -/
theorem highFrequency : HighFrequency := of_squaredBound squaredBound

end BlockLaws.High
