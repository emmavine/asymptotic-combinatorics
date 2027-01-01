module

public import PlexMaximum.Rigidity.Marks
public import PerfectCovers.Rigidity.Damping

@[expose] public section

/-! The missing-label argument bounds every atom of the unpowered law.
Adapted from PerfectCovers.Rigidity.Factors, Damping, Allocation and Weights. -/

namespace PlexMaximum.Rigidity

open Finset
open NearTransversals (Cell Coord Square IsLatin)
open PerfectCovers.Rigidity
open PerfectCovers.Half (card_cells)
open scoped Classical ComplexConjugate

noncomputable section

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

theorem profile_star_norm (d : Bounds L a E C δ) (u : Profile L a E δ μ)
    (χ : AddChar G ℂ) (v : Coord n) (hv : v ∈ E) :
    ‖starFactor L a χ v‖ ≤
      Real.exp (-((1/2)*∑ p ∈ cells L v, gap χ (defect L a p - μ v))/n) := by
  have hn := d.large
  have hc : ((centered L a μ v).card : ℝ) + (1/2)*n ≤ n := by
    linarith [u.small _ hv, mul_nonneg d.pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have he := factor_norm (centered L a μ v) (fun p => defect L a p - μ v) χ
    (by omega : 0 < n) (1/2) hc
  rw [star_eq d.latin (by omega),empirical_center _ _ (μ v),empirical_eq _ _
    (by rw [card_cells d.latin]; omega),card_cells d.latin]
  have hs : ∑ p ∈ centered L a μ v, (χ (defect L a p - μ v) - 1) =
      ∑ p ∈ cells L v, (χ (defect L a p - μ v) - 1) := by
    exact sum_subset (filter_subset _ _) fun p hp hh => by
      have hh' : defect L a p - μ v = 0 := by
        by_contra h
        exact hh (mem_filter.mpr ⟨hp,h⟩)
      simp [hh']
  have ht : ∑ p ∈ centered L a μ v, gap χ (defect L a p - μ v) =
      ∑ p ∈ cells L v, gap χ (defect L a p - μ v) := by
    exact sum_subset (filter_subset _ _) fun p hp hh => by
      have hh' : defect L a p - μ v = 0 := by
        by_contra h
        exact hh (mem_filter.mpr ⟨hp,h⟩)
      simp [hh',gap]
  rwa [hs,ht] at he

theorem profile_term_norm (d : Bounds L a E C δ) (u : Profile L a E δ μ)
    (χ : AddChar G ℂ) : ‖term L a E χ‖ ≤
      Real.exp (-(((99/100)*cellGap L a E χ + (1/2)*starGap L a μ E χ)/n)) := by
  rw [term,norm_mul,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul,norm_prod,norm_prod]
  have hs := prod_le_prod₀ (s := E) (fun v _ => norm_nonneg _)
    (fun v hv => profile_star_norm d u χ v hv)
  have hc := prod_le_prod₀ (s := ordinary L E) (fun p _ => norm_nonneg _)
    (fun p _ => ordinary_norm (L := L) d.large a p χ)
  refine (mul_le_mul hs hc (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add]
  congr 1
  simp only [← sum_div,sum_neg_distrib,← mul_sum,cellGap,starGap]
  ring

theorem ordinary_penalty (u : Profile L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ) :
    ∑ i, ∑ p ∈ ordMarks L (a-μ) m E i, gap χ (defect L (a-μ) p) ≤ 3 * cellGap L a E χ := by
  have he (i) :
      ∑ p ∈ ordMarks L (a-μ) m E i, gap χ (defect L (a-μ) p) ≤ cellGap L a E χ := by
    calc
      _ = ∑ p ∈ ordMarks L (a-μ) m E i, gap χ (defect L a p) := by
        refine sum_congr rfl fun p hp => ?_
        rw [ordinary_after u (mem_ordMarks.mp hp).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun p hp => (mem_ordMarks.mp hp).2) (fun _ _ _ => gap_nonneg _ _)
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => he i)

theorem star_penalty_cell (u : Profile L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ)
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
    rw [sum_eq_single_of_mem i (mem_univ _),if_pos hi,retained_difference u hm hv hpv]
    · have h := single_le_sum hf hv
      simpa only [f,if_pos hpv] using h
    intro j _ hj
    exact if_neg (fun h => hj (retained_unique (mem_excMarks.mp h).1 hm hv hpv))
  push Not at he
  simp only [he,if_false,sum_const_zero]
  exact sum_nonneg hf

theorem star_penalty (u : Profile L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ) :
    ∑ i, ∑ p ∈ excMarks L (a-μ) m E i, gap χ (defect L (a-μ) p) ≤ starGap L a μ E χ := by
  have he := sum_le_sum (s := univ) (fun p _ => star_penalty_cell u m χ p)
  rw [sum_comm,sum_comm (s := univ) (t := E)] at he
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,starGap] at he ⊢
  exact he

theorem profile_penalty_le (u : Profile L a E δ μ) (m : Fin 3 → G) (χ : AddChar G ℂ) :
    penalty (weight (frequency L (a-μ) (ordMarks L (a-μ) m E))
      (frequency L (a-μ) (excMarks L (a-μ) m E))) χ ≤
      ((99/100)*cellGap L a E χ + (1/2)*starGap L a μ E χ)/n := by
  simp only [penalty,weight,add_mul,mul_assoc,sum_add_distrib,← mul_sum,frequency_sum,
    ← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [ordinary_penalty u m χ,star_penalty u m χ]) (by positivity)

/-- The domination applies to every target, independently of the label sum. -/
theorem arbitrary_atom {U V : G → ℝ} (d : Weights U V)
    (ht : ∀ χ, ‖term L a E χ‖ ≤ Real.exp (-penalty (weight U V) χ))
    (x : G) : mass (joint L a (ordinary L E) E) x ≤ 1/2 := by
  have hz : weight U V 0 = 0 := by
    simp [weight,d.uZero,d.vZero]
  unfold mass
  rw [Complex.re_sum,div_le_iff₀ (by positivity : 0 < (Fintype.card G:ℝ)),mul_comm]
  refine le_trans (b := ∑ χ : AddChar G ℂ, majorant
    (penalty (weight U V) χ)) ?_
    ((sum_majorant _ hz).trans (mul_le_mul_of_nonneg_left d.integrated (by positivity)))
  refine sum_le_sum fun χ _ => (Complex.re_le_norm _).trans ?_
  have he : ‖conj (χ x) * joint L a (ordinary L E) E χ‖ = ‖term L a E χ‖ := by
    simp only [term,joint,trials,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul]
  rw [he]
  refine (ht χ).trans (exp_bound _ ?_)
  exact sum_nonneg fun h _ => mul_nonneg (d.nonneg h) (gap_nonneg χ h)

theorem bound_atoms : BoundAtoms := by
  intro n G _ _ L a μ E C δ d u r hQ x
  obtain ⟨m,hm⟩ := missing_exists (a-μ) hQ
  refine arbitrary_atom (histogram_weights d u r hm) (fun χ => (profile_term_norm d u χ).trans ?_) x
  exact Real.exp_le_exp.mpr (neg_le_neg (profile_penalty_le u m χ))

end

end PlexMaximum.Rigidity
