module

public import PlexMaximum.Rigidity.Correction
public import PerfectCovers.Rigidity.Histograms

@[expose] public section

/-! The incidence counts only require the local profile.
Adapted from PerfectCovers.Rigidity.Intersection, Multiple and Histograms. -/

namespace PlexMaximum.Rigidity

open Finset
open NearTransversals (Cell Coord Square IsLatin)
open PerfectCovers.Rigidity
open scoped Classical ComplexConjugate

noncomputable section

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

variable {m : Fin 3 → G} {i : Fin 3} {p : Cell n} {v : Coord n}

theorem overlaps_bound (d : Bounds L a E C δ) : (overlaps L E).card ≤ C^2 := by
  refine le_trans (card_biUnion_le_card_mul E (conflicts L E) E.card
    (fun v _ => conflicts_card d.latin v)) ?_
  rw [sq]
  exact Nat.mul_le_mul d.bound d.bound

theorem counts_retained (d : Bounds L a E C δ) (r : Regular L b) (m : Fin 3 → G)
    (i : Fin 3) : 99*n ≤ 100*(retained L b m E i).card ∧ (retained L b m E i).card ≤ n := by
  refine ⟨?_,(card_le_card sdiff_subset).trans (marks_upper d.latin r m i)⟩
  have h := marks_lower d.latin r d.order m i
  have h1 := (card_union_le (overlaps L E) (overmarks L b m E)).trans
    (Nat.add_le_add (overlaps_bound d) ((overmarks_card d.latin r m E).trans
      (Nat.mul_le_mul_right _ d.bound)))
  have h2 : (marks L b m i).card ≤
      (retained L b m E i).card + (overlaps L E ∪ overmarks L b m E).card :=
    card_le_card_sdiff_add_card
  have h3 := d.sparse
  omega

theorem retained_difference (u : Profile L a E δ μ)
    (hp : p ∈ retained L (a-μ) m E i) (hv : v ∈ E) (hpv : p ∈ cells L v) :
    defect L (a-μ) p = defect L a p - μ v := by
  apply single_after u hpv
  intro hc
  exact (mem_sdiff.mp hp).2 (mem_union_left _ (mem_biUnion.mpr ⟨v,hv,hc⟩))

theorem ordinary_mark_limit (d : Bounds L a E C δ) (u : Profile L a E δ μ)
    (r : Regular L (a-μ)) (hm : Missing (a-μ) m) (h : G) (i : Fin 3) :
    (((ordMarks L (a-μ) m E i).filter fun p => defect L (a-μ) p = h).card:ℝ) ≤
      (1/100)*n := by
  let S := (ordMarks L (a-μ) m E i).filter fun p => defect L (a-μ) p = h
  rcases eq_empty_or_nonempty S with hs | ⟨q,hq⟩
  · change (S.card:ℝ) ≤ _
    rw [hs,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hq',hdq⟩ := mem_filter.mp hq
  obtain ⟨hq'',hqO⟩ := mem_ordMarks.mp hq'
  have he : S ⊆ badStar L a (vertex L q i) := by
    intro p hp
    obtain ⟨hp',hdp⟩ := mem_filter.mp hp
    obtain ⟨hp'',hpO⟩ := mem_ordMarks.mp hp'
    refine mem_filter.mpr ⟨same_vertex r hp'' hq'' (hdp.trans hdq.symm),?_⟩
    rw [← ordinary_after u hpO]
    exact mark_nonzero hm (retained_mark hp'')
  exact (Nat.cast_le.mpr (card_le_card he)).trans (d.localRate _ (mem_ordinary.mp hqO i))

theorem retained_total (d : Bounds L a E C δ) (r : Regular L b) (m : Fin 3 → G) :
    297/100 ≤ ∑ h, frequency L b (retained L b m E) h ∧
      ∑ h, frequency L b (retained L b m E) h ≤ 3 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := d.large; omega)
  rw [frequency_total,le_div_iff₀ hn,div_le_iff₀ hn,Fin.sum_univ_three]
  have hl (i) : (99:ℝ)*n ≤ 100*(retained L b m E i).card := by
    exact_mod_cast (counts_retained d r m i).1
  have hu (i) : ((retained L b m E i).card:ℝ) ≤ n := by
    exact_mod_cast (counts_retained d r m i).2
  constructor
  · linarith [hl 0,hl 1,hl 2]
  linarith [hu 0,hu 1,hu 2]

theorem histogram_weights (d : Bounds L a E C δ) (u : Profile L a E δ μ)
    (r : Regular L (a-μ)) (hm : Missing (a-μ) m) :
    Weights (frequency L (a-μ) (ordMarks L (a-μ) m E))
      (frequency L (a-μ) (excMarks L (a-μ) m E)) := by
  have hn : 0 < n := by have := d.large; omega
  have he (h) : frequency L (a-μ) (ordMarks L (a-μ) m E) h +
      frequency L (a-μ) (excMarks L (a-μ) m E) h =
      frequency L (a-μ) (retained L (a-μ) m E) h :=
    frequency_split _ _ _ (fun p => p ∈ ordinary L E) h
  refine ⟨frequency_nonneg _ _ _,frequency_nonneg _ _ _,?_,?_,?_,?_,?_,?_⟩
  · exact frequency_zero fun i p hp => mark_nonzero hm (retained_mark (mem_ordMarks.mp hp).1)
  · exact frequency_zero fun i p hp => mark_nonzero hm (retained_mark (mem_excMarks.mp hp).1)
  · simp only [he]
    exact (retained_total d r m).1
  · simp only [he]
    exact (retained_total d r m).2
  · intro h
    exact (frequency_le hn (ordinary_mark_limit d u r hm h)).trans (by norm_num)
  intro h
  rw [he]
  exact (frequency_le hn (local_all r hm h)).trans (by norm_num)

end

end PlexMaximum.Rigidity
