module

public import BlockLaws.Comparison.Lattice.Mass

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset

noncomputable section

variable {n D i j k : ℕ} {A B : Array3 n D} {l : Mark D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k}

theorem overlap_comm (A B : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    overlap A B s t u = overlap B A s t u := by
  unfold overlap
  rw [union_comm]
  exact sum_congr rfl fun _ _ => min_comm _ _

theorem overlap_deficit (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (A B : Array3 n D) : 1 - overlap A B s t u =
    ∑ x ∈ pool A B i j k, (point A s t u x - min (point A s t u x) (point B s t u x)) := by
  rw [sum_sub_distrib,← weight_total hn hs ht hu
    (show support A i j k ⊆ pool A B i j k from subset_union_left)]
  rfl

theorem directed_variation (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (ha : Lines A l) (hb : Lines B l) (E : (Full D i j k → ℤ) → Prop) :
    law A s t u E - law B s t u E ≤ 1 - overlap A B s t u := by
  classical
  have ha' : support A i j k ⊆ pool A B i j k := subset_union_left
  have hb' : support B i j k ⊆ pool A B i j k := subset_union_right
  rw [← weight_event ha' ha s t u E,← weight_event hb' hb s t u E,
    overlap_deficit hn hs ht hu,weight,weight,← sum_sub_distrib,sum_filter]
  apply sum_le_sum
  intro x _
  split
  · exact sub_le_sub_left (min_le_right _ _) _
  · exact sub_nonneg.mpr (min_le_left _ _)

/-- The overlap determines total variation on arbitrary events of the full
    table, including an event attaining the bound. -/
theorem overlap_tv (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (ha : Lines A l) (hb : Lines B l) :
    SameLawBound A B s t u (1-overlap A B s t u) ∧
    ∃ E, law A s t u E - law B s t u E = 1-overlap A B s t u := by
  classical
  constructor
  · intro E
    apply abs_le.mpr
    refine ⟨?_,directed_variation hn hs ht hu ha hb E⟩
    rw [neg_le,neg_sub,overlap_comm]
    exact directed_variation hn hs ht hu hb ha E
  let E := fun T : Full D i j k → ℤ =>
    point B s t u (fun b => T (inject b)) ≤ point A s t u (fun b => T (inject b))
  have ha' : support A i j k ⊆ pool A B i j k := subset_union_left
  have hb' : support B i j k ⊆ pool A B i j k := subset_union_right
  refine ⟨E,?_⟩
  rw [← weight_event ha' ha s t u E,← weight_event hb' hb s t u E,
    overlap_deficit hn hs ht hu,weight,weight,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro x _
  split
  · next hx =>
    change point B s t u x ≤ point A s t u x at hx
    rw [min_eq_right hx]
  · next hx =>
    change ¬ point B s t u x ≤ point A s t u x at hx
    rw [min_eq_left (le_of_not_ge hx),sub_self]

end
end BlockLaws.Comparison.Lattice
