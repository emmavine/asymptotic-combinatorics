module

public import PerfectCovers.Rigidity.Multiple
public import PerfectCovers.Rigidity.Frequency

@[expose] public section

/-! Fixed-defect marks lie on a single star in each marked part. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

variable {m : Fin 3 → G} {i : Fin 3} {p q : Cell n}

def ordMarks (L : Square n) (b : Coord n → G) (m : Fin 3 → G)
    (E : Finset (Coord n)) : Marks n :=
  chooseCells (retained L b m E) (fun p => p ∈ ordinary L E)

def excMarks (L : Square n) (b : Coord n → G) (m : Fin 3 → G)
    (E : Finset (Coord n)) : Marks n :=
  chooseCells (retained L b m E) (fun p => p ∉ ordinary L E)

theorem mem_choice {S : Marks n} {P : Cell n → Prop} :
    p ∈ chooseCells S P i ↔ p ∈ S i ∧ P p := mem_filter

theorem mem_ordMarks : p ∈ ordMarks L b m E i ↔ p ∈ retained L b m E i ∧ p ∈ ordinary L E :=
  mem_choice (P := fun q => q ∈ ordinary L E)

theorem mem_excMarks : p ∈ excMarks L b m E i ↔ p ∈ retained L b m E i ∧ p ∉ ordinary L E :=
  mem_choice (P := fun q => q ∉ ordinary L E)

theorem same_vertex (r : Regular L b) (hp : p ∈ retained L b m E i)
    (hq : q ∈ retained L b m E i) (hd : defect L b p = defect L b q) :
    p ∈ cells L (vertex L q i) := by
  rw [mem_marks.mp (retained_mark hp),mem_marks.mp (retained_mark hq)] at hd
  exact mem_cells.mpr (Prod.ext rfl (label_inj r (sub_left_inj.mp hd)))

theorem local_all (r : Regular L b) (hm : Missing b m) (h : G) (i : Fin 3) :
    (((retained L b m E i).filter fun p => defect L b p = h).card:ℝ) ≤ (1/2)*n := by
  let S := (retained L b m E i).filter fun p => defect L b p = h
  rcases eq_empty_or_nonempty S with hs | ⟨q,hq⟩
  · change (S.card:ℝ) ≤ _
    rw [hs,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hq',hdq⟩ := mem_filter.mp hq
  have he : S ⊆ badStar L b (vertex L q i) := by
    intro p hp
    obtain ⟨hp',hdp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨same_vertex r hp' hq' (hdp.trans hdq.symm),
      mark_nonzero hm (retained_mark hp')⟩
  exact (Nat.cast_le.mpr (card_le_card he)).trans (r.small _)

theorem local_ordinary (d : Data L a E C δ) (u : Majorities L a E δ μ)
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
    rw [← defect_ordinary u hpO]
    exact mark_nonzero hm (retained_mark hp'')
  exact (Nat.cast_le.mpr (card_le_card he)).trans (d.localRate _ (mem_ordinary.mp hqO i))

theorem frequency_bounds (d : Data L a E C δ) (r : Regular L b) (m : Fin 3 → G) :
    297/100 ≤ ∑ h, frequency L b (retained L b m E) h ∧
      ∑ h, frequency L b (retained L b m E) h ≤ 3 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := d.large; omega)
  rw [frequency_total,le_div_iff₀ hn,div_le_iff₀ hn,Fin.sum_univ_three]
  have hl (i) : (99:ℝ)*n ≤ 100*(retained L b m E i).card := by
    exact_mod_cast (retained_bounds d r m i).1
  have hu (i) : ((retained L b m E i).card:ℝ) ≤ n := by
    exact_mod_cast (retained_bounds d r m i).2
  constructor
  · linarith [hl 0,hl 1,hl 2]
  linarith [hu 0,hu 1,hu 2]

theorem mark_weights (d : Data L a E C δ) (u : Majorities L a E δ μ)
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
    exact (frequency_bounds d r m).1
  · simp only [he]
    exact (frequency_bounds d r m).2
  · intro h
    exact (frequency_le hn (local_ordinary d u r hm h)).trans (by norm_num)
  intro h
  rw [he]
  exact (frequency_le hn (local_all r hm h)).trans (by norm_num)

end

end PerfectCovers.Rigidity
