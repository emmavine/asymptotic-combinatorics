module

public import PerfectCovers.Rigidity.Histograms
public import PerfectCovers.Rigidity.Damping

@[expose] public section

/-! Ordinary marks cost one third of each trial, exceptional marks at most the full star share. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

theorem ordinary_share (u : Majorities L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ) :
    ∑ i, ∑ p ∈ ordMarks L (a-μ) m E i, gap χ (defect L (a-μ) p) ≤ 3 * cellGap L a E χ := by
  have he (i) :
      ∑ p ∈ ordMarks L (a-μ) m E i, gap χ (defect L (a-μ) p) ≤ cellGap L a E χ := by
    calc
      _ = ∑ p ∈ ordMarks L (a-μ) m E i, gap χ (defect L a p) := by
        refine sum_congr rfl fun p hp => ?_
        rw [defect_ordinary u (mem_ordMarks.mp hp).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun p hp => (mem_ordMarks.mp hp).2) (fun _ _ _ => gap_nonneg _ _)
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => he i)

theorem star_share_cell (u : Majorities L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ)
    (p : Cell n) :
    ∑ i, (if p ∈ excMarks L (a-μ) m E i then gap χ (defect L (a-μ) p) else 0) ≤
      ∑ v ∈ E, if p ∈ cells L v then gap χ (defect L a p - μ v) else 0 := by
  let f := fun v => if p ∈ cells L v then gap χ (defect L a p - μ v) else 0
  have hf (v) (_ : v ∈ E) : 0 ≤ f v := by
    unfold f
    split
    · exact gap_nonneg _ _
    exact le_rfl
  by_cases he : ∃ i, p ∈ excMarks L (a-μ) m E i
  · obtain ⟨i,hi⟩ := he
    obtain ⟨hm,hp⟩ := mem_excMarks.mp hi
    obtain ⟨v,hv,hpv⟩ := outside_star hp
    rw [sum_eq_single_of_mem i (mem_univ _),if_pos hi,retained_defect u hm hv hpv]
    · have h := single_le_sum hf hv
      simpa only [f,if_pos hpv] using h
    intro j _ hj
    exact if_neg (fun h => hj (retained_unique (mem_excMarks.mp h).1 hm hv hpv))
  push Not at he
  simp only [he,if_false,sum_const_zero]
  exact sum_nonneg hf

theorem star_share (u : Majorities L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ) :
    ∑ i, ∑ p ∈ excMarks L (a-μ) m E i, gap χ (defect L (a-μ) p) ≤ starGap L a μ E χ := by
  have he := sum_le_sum (s := univ) (fun p _ => star_share_cell u m χ p)
  rw [sum_comm,sum_comm (s := univ) (t := E)] at he
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,starGap] at he ⊢
  exact he

theorem penalty_le (u : Majorities L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ) :
    penalty (weight (frequency L (a-μ) (ordMarks L (a-μ) m E))
      (frequency L (a-μ) (excMarks L (a-μ) m E))) χ ≤
      ((99/100)*cellGap L a E χ + (1/2)*starGap L a μ E χ)/n := by
  simp only [penalty,weight,add_mul,mul_assoc,sum_add_distrib,← mul_sum,frequency_sum,
    ← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [ordinary_share u m χ,star_share u m χ]) (by positivity)

theorem no_excess : NoExcess := by
  intro n G _ _ L a μ E C δ d u r hQ
  obtain ⟨m,hm⟩ := missing_exists (a-μ) hQ
  refine (mark_weights d u r hm).bound fun χ => (term_norm d u χ).trans ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (penalty_le u m χ))

end

end PerfectCovers.Rigidity
