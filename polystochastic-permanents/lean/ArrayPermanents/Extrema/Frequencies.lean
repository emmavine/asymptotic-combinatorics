module

public import ArrayPermanents.Extrema.Retained
public import PerfectCovers.Rigidity.Weights

@[expose] public section

/-! Histograms of the retained marks, weighted by the original array. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d} {b : Fin d → G} {I : Finset (Fin d)}

abbrev Selections (d n : ℕ) := Fin d → Finset (Cell d n)

def frequency (w : Weights d n) (a : Labels d n G) (I : Finset (Fin d))
    (S : Selections d n) (g : G) : ℝ :=
  ∑ i ∈ I, ∑ x ∈ (S i).filter (fun x => defect a x = g), toss w x

def ordinaryMarks (a : Labels d n G) (b : Fin d → G) (I : Finset (Fin d))
    (E : Finset (Coord d n)) (i : Fin d) :=
  retained a b I E i ∩ ordinary E

def rareMarks (a : Labels d n G) (b : Fin d → G) (I : Finset (Fin d))
    (E : Finset (Coord d n)) (i : Fin d) :=
  retained a b I E i \ ordinary E

def Missing (a : Labels d n G) (b : Fin d → G) := ∀ i t, a i t ≠ b i

theorem Missing.ne_zero (hm : Missing a b) (hx : x ∈ marked a i (b i)) : defect a x ≠ 0 := by
  rw [mem_marked] at hx
  rw [hx]
  exact sub_ne_zero.mpr (hm i _)

variable {S : Selections d n}

theorem frequency_nonneg (hw : Polystochastic w) (a : Labels d n G) (I : Finset (Fin d))
    (S : Selections d n) (g : G) : 0 ≤ frequency w a I S g :=
  sum_nonneg fun _ _ => sum_nonneg fun x _ => toss_nonneg hw x

theorem frequency_split (w : Weights d n) (a : Labels d n G) (b : Fin d → G)
    (I : Finset (Fin d)) (E : Finset (Coord d n)) (g : G) :
    frequency w a I (ordinaryMarks a b I E) g + frequency w a I (rareMarks a b I E) g =
      frequency w a I (retained a b I E) g := by
  unfold frequency
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : Disjoint ((ordinaryMarks a b I E i).filter (fun x => defect a x = g))
      ((rareMarks a b I E i).filter (fun x => defect a x = g)) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp (mem_filter.mp hv).1).2
      (mem_inter.mp (mem_filter.mp hu).1).2
  rw [← sum_union hd]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [ordinaryMarks,rareMarks,mem_filter,mem_union,mem_inter,mem_sdiff]
  tauto

theorem frequency_zero (w : Weights d n) (hm : Missing a b) (I : Finset (Fin d))
    (hs : ∀ i, S i ⊆ marked a i (b i)) : frequency w a I S 0 = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun x hx => ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp hx
  exact False.elim (hm.ne_zero (hs i hu) hv)

theorem frequency_sum (w : Weights d n) (a : Labels d n G) (I : Finset (Fin d))
    (S : Selections d n) (f : G → ℝ) :
    (∑ g, frequency w a I S g * f g) = ∑ i ∈ I, ∑ x ∈ S i, toss w x * f (defect a x) := by
  simp only [frequency,sum_mul,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp

theorem frequency_total (w : Weights d n) (a : Labels d n G) (I : Finset (Fin d))
    (S : Selections d n) :
    (∑ g, frequency w a I S g) = ∑ i ∈ I, ∑ x ∈ S i, toss w x := by
  simpa using frequency_sum w a I S (fun _ => 1)

theorem local_frequency (hw : Polystochastic w) (ha : InjectiveLabels a) (hm : Missing a b)
    {r : ℝ} (hr : 0 ≤ r) (hi : I.card = 3) (hs : ∀ i, S i ⊆ marked a i (b i))
    (hu : ∀ i, ∀ x ∈ S i, rate w a (vertex x i) ≤ r) (g : G) :
    frequency w a I S g ≤ 3*r := by
  have he (i : Fin d) : ∑ x ∈ (S i).filter (fun x => defect a x = g), toss w x ≤ r := by
    let T := (S i).filter (fun x => defect a x = g)
    rcases T.eq_empty_or_nonempty with h0 | ⟨z,hz⟩
    · change ∑ x ∈ T, toss w x ≤ r
      rw [h0,sum_empty]; exact hr
    obtain ⟨hz',hzg⟩ := mem_filter.mp hz
    refine le_trans ?_ (hu i z hz')
    have hh : T ⊆ star (vertex z i) := by
      intro x hx
      obtain ⟨hx',hxg⟩ := mem_filter.mp hx
      exact (mem_star _ _).mpr ((marked_determines ha b (hs i hx') (hs i hz')).mp
        (hxg.trans hzg.symm))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun x => toss w x * outside a x)
      hh (fun x _ _ => mul_nonneg (toss_nonneg hw x) (outside_nonneg a x)))
    exact sum_le_sum fun x hx => by rw [outside,if_neg (hm.ne_zero (hs i (mem_filter.mp hx).1)),mul_one]
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [sum_const,hi,nsmul_eq_mul,Nat.cast_ofNat]

end

end ArrayPermanents.Extrema
