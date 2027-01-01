module

public import BlockLaws.Comparison.Lattice.Tiles
public import BlockLaws.Comparison.Lattice.Variation

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset

noncomputable section

variable {n D i j k M : ℕ} {A B : Array3 n D} {l : Mark D} {U W : Frame D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {r b e τ : ℝ} {S : Finset (Output D i j k)}

theorem IsCore.lower (h : IsCore A l U W s t u S)
    (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (da : Data A l U M s t u r e τ) (db : Data B l W M s t u b e τ)
    (hg : gram A = gram B) (he : 0 ≤ e) (heu : e ≤ 1/32) (hr : b ≤ r) :
    (1-4*e)*weight A s t u S ≤ overlap A B s t u := by
  have ha := da.pos
  have hb := db.pos
  have hS : S ⊆ pool A B i j k := (h.subset da).trans subset_union_left
  rw [weight,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hS
    (f := fun x => min (point A s t u x) (point B s t u x))
    (fun x _ _ => le_min (point_nonneg hn hs ht hu A x) (point_nonneg hn hs ht hu B x)))
  apply sum_le_sum
  intro x hx
  have hh := (h x).mp hx
  have ha' := (da.central x hh.1 (h.local hx)).2
  have hb' := (db.central x hh.2.1 ((h.swap hg).local hx)).2
  rw [← radius_eq hg] at hb'
  exact min_point he (by linarith) (by positivity)
    (div_le_div_of_nonneg_left (Real.exp_pos _).le hb hr) ha' hb'

theorem IsCore.upper (h : IsCore A l U W s t u S)
    (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (da : Data A l U M s t u r e τ) (db : Data B l W M s t u b e τ) :
    overlap A B s t u ≤ weight A s t u S + τ := by
  classical
  let R := (1/3*scale n^7)^2
  have hS : S ⊆ pool A B i j k := (h.subset da).trans subset_union_left
  have hF : (pool A B i j k).filter (fun x => x ∈ S) = S := by
    ext x
    rw [mem_filter]
    exact ⟨And.right,fun hx => ⟨hS hx,hx⟩⟩
  have hT := weight_tail hn hs ht hu da.tail
    (S := (pool A B i j k).filter fun x => R < radiusSq A l s t u x)
    (fun _ hx => (mem_filter.mp hx).2)
  apply le_trans _ (add_le_add le_rfl hT)
  rw [← hF,weight,weight,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hx := point_nonneg hn hs ht hu A x
  by_cases hs' : x ∈ S
  · rw [if_pos hs']
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by split <;> first | exact hx | exact le_rfl))
  rw [if_neg hs',zero_add]
  split
  · exact min_le_left _ _
  next hr =>
    by_cases ha : x ∈ support A i j k
    · by_cases hb : x ∈ support B i j k
      · have hb' : radiusSq A l s t u x ≤ (scale n^7)^2/4 := by
          unfold R at hr
          nlinarith [sq_nonneg (scale n^7)]
        exact False.elim (hs' ((h x).mpr ⟨da.grid x ha,db.grid x hb,hb'⟩))
      · exact (min_le_right _ _).trans_eq (point_off hb)
    · exact (min_le_left _ _).trans_eq (point_off ha)

end
end BlockLaws.Comparison.Lattice
