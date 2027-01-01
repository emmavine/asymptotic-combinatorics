module

public import PlexMaximum.Edits.Incidences

@[expose] public section

/-! The untouched plexes coincide, so first incidences control the change of the count. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes
open PerfectCovers (editSet editDistance mem_editSet)
open scoped Classical

noncomputable section

variable {n r : ℕ}

theorem untouched (L : Square n) (r : ℕ) (D : Finset (Cell n)) :
    (full L r:ℝ) - hits L r D =
      ((plexes L r (r*n)).filter fun T => (D ∩ T).card = 0).card := by
  calc
    _ = ∑ T ∈ plexes L r (r*n),
        (1 - (if (D ∩ T).card = 0 then (0:ℝ) else 1)) := by
      rw [sum_sub_distrib]
      simp [full,count,hits]
    _ = ∑ T ∈ plexes L r (r*n), if (D ∩ T).card = 0 then (1:ℝ) else 0 := by
      exact sum_congr rfl fun T _ => by split <;> norm_num
    _ = _ := by rw [← sum_filter]; simp

theorem same_untouched (L M : Square n) (r : ℕ) :
    ((plexes L r (r*n)).filter fun T => (editSet L M ∩ T).card = 0) =
      ((plexes M r (r*n)).filter fun T => (editSet L M ∩ T).card = 0) := by
  ext T
  rw [mem_filter,mem_filter]
  by_cases h : (editSet L M ∩ T).card = 0
  · have he (p : Cell n) (hp : p ∈ T) : L p.1 p.2 = M p.1 p.2 := by
      by_contra hne
      have hh := mem_inter.mpr ⟨mem_editSet.mpr hne,hp⟩
      rw [card_eq_zero.mp h] at hh
      exact notMem_empty _ hh
    have hd (i : Fin 3) (x : Fin n) : degree L T i x = degree M T i x := by
      unfold degree
      refine congrArg Finset.card (filter_congr ?_)
      exact fun p hp => by simp only [label,he p hp]
    simp only [Upper.tight,hd]
  · simp [h]

theorem change_eq (L M : Square n) (r : ℕ) :
    (full L r:ℝ) - (full M r:ℝ) = hits L r (editSet L M) - hits M r (editSet L M) := by
  have h := untouched L r (editSet L M)
  rw [same_untouched] at h
  linarith only [h,untouched M r (editSet L M)]

theorem edit_bound_of_pair (hr : 1 ≤ r) (hp : PairBound r) : EditBound r := by
  obtain ⟨K,hK,N,hN,h⟩ := hp
  refine ⟨2*K,by positivity,N,by omega,?_⟩
  intro n hn L M hL hM
  let D := editSet L M
  have hl := (hits_le L r D).trans
    (visits_bound D (one_of_two hr (hN.trans hn) hK (h n hn L hL)))
  have hm := (hits_le M r D).trans
    (visits_bound D (one_of_two hr (hN.trans hn) hK (h n hn M hM)))
  rw [change_eq,editDistance]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hits_nonneg M r D)).trans hl,
    (sub_le_self _ (hits_nonneg L r D)).trans hm⟩

end

end PlexMaximum.Edits

