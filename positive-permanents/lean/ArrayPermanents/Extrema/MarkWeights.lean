module

public import ArrayPermanents.Extrema.Frequencies

@[expose] public section

/-! Total mass and pointwise bounds for the two mark histograms. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d} {b : Fin d → G} {I : Finset (Fin d)}

def ordWeight (w : Weights d n) (a : Labels d n G) (b : Fin d → G) (I : Finset (Fin d))
    (E : Finset (Coord d n)) :=
  frequency w a I (ordinaryMarks a b I E)

def rareWeight (w : Weights d n) (a : Labels d n G) (b : Fin d → G) (I : Finset (Fin d))
    (E : Finset (Coord d n)) :=
  frequency w a I (rareMarks a b I E)

theorem mark_weights (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : InjectiveLabels a) (hr : NearlyRegular a 1 D) (hm : Missing a b) (hi : I.card = 3)
    (h : (1+D)*D/n + E.card*((E.card + 3 : ℝ)/n) ≤ 1/100)
    (ho : ∀ p ∉ E, rate w a p ≤ 1/100) (hu : ∀ p, rate w a p ≤ 1/2) :
    PerfectCovers.Rigidity.Weights (ordWeight w a b I E) (rareWeight w a b I E) := by
  unfold ordWeight rareWeight
  refine ⟨frequency_nonneg hw _ _ _,frequency_nonneg hw _ _ _,?_,?_,?_,?_,?_,?_⟩
  · exact frequency_zero w hm I fun i _ hx => retained_sub i (mem_inter.mp hx).1
  · exact frequency_zero w hm I fun i _ hx => retained_sub i (mem_sdiff.mp hx).1
  · simp only [frequency_split,frequency_total]
    refine le_trans ?_ (sum_le_sum (s:=I) fun i _ => retained_lower hd hn hw ha hr b hi h i)
    rw [sum_const,hi,nsmul_eq_mul]
    norm_num
  · simp only [frequency_split,frequency_total]
    have he (i : Fin d) : ∑ x ∈ retained a b I E i, toss w x ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (retained_sub i) (fun x _ _ => toss_nonneg hw x)).trans
        (mark_le_one hd hn hw ha i _)
    refine (sum_le_sum fun i _ => he i).trans_eq ?_
    rw [sum_const,hi,nsmul_eq_mul]
    norm_num
  · intro g
    refine le_trans (local_frequency hw ha hm (r:=1/100) (by norm_num) hi
      (fun i _ hx => retained_sub i (mem_inter.mp hx).1) ?_ g) (by norm_num)
    intro i x hx
    exact ho (vertex x i) fun h => (mem_ordinary _ _).mp (mem_inter.mp hx).2 _ h (vertex_star x i)
  intro g
  rw [frequency_split]
  exact (local_frequency hw ha hm (r:=1/2) (by norm_num) hi retained_sub
    (fun _ _ _ => hu _) g).trans_eq (by norm_num)

end

end ArrayPermanents.Extrema
