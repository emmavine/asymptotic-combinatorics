module

public import NearTransversals.SingleLaw
public import NearTransversals.MatchOrders
public import NearTransversals.SupportControl
public import NearTransversals.PrincipalComparison

@[expose] public section

/-! Exact singleton and paired masses of the incidence law in one alphabet. -/

namespace NearTransversals.OneBlock

open Finset Function
open scoped Classical

noncomputable section

variable {n : ℕ} {E : System n}

open Reveal

def tripleMeasure (E : System n) := push (probability (incidence E)) (letters univ)

theorem triple_weight (hE : IsSteiner E) {S : Finset (Key n)} (hS : tripleMeasure E S ≠ 0) :
    S.card = 1 ∨ (S.card = 3 ∧ tripleMeasure E S = 6/(n:ℝ)^2) := by
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ v, if letters univ v = S then probability (incidence E) v else 0) ≠ 0 from hS)
  split at hv
  · subst S
    rcases single_active _ hv with hc | ht
    · left
      rw [letters_constant univ_nonempty (fun i _ => hc i),card_singleton]
    · right
      rw [full_letters,label_card,hE.1 _ ht]
      refine ⟨rfl,?_⟩
      simp only [tripleMeasure,push,full_letters,label_injective.eq_iff]
      exact triple_mass hE ht
  · contradiction

/-- The diagonal rows are exactly the constant triples. -/
theorem singleton_probability (E : System n) (hn : 0 < n) :
    ∑ v, probability (incidence E) v * flag ((letters univ v).card = 1) = 1/(n:ℝ) := by
  let c (x : Fin n) : Box n := fun _ => x
  have hi : Injective c := fun x y h => congrFun h 0
  have he (v : Box n) (_ : v ∈ univ) (ho : v ∉ univ.image c) :
      probability (incidence E) v * flag ((letters univ v).card = 1) = 0 := by
    have hh : (letters univ v).card ≠ 1 := by
      intro h
      rw [full_letters,label_card] at h
      apply ho
      refine mem_image.mpr ⟨v 0,mem_univ _,funext fun i => ?_⟩
      exact (card_le_one.mp h.le) _ (mem_image_of_mem v (mem_univ 0)) _
        (mem_image_of_mem v (mem_univ i))
    rw [flag_neg hh,mul_zero]
  have hc (x : Fin n) : (letters univ (c x)).card = 1 := by
    rw [letters_constant univ_nonempty (x := x) (fun _ _ => rfl),card_singleton]
  rw [← sum_subset (subset_univ (univ.image c)) he,sum_image hi.injOn]
  simp only [flag_pos (hc _),mul_one,probability,raw,c,incidence,eq_self_iff_true,true_and,
    true_or,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem triple_diagonal (E : System n) (hn : 0 < n) :
    ∑ S, diagWeight (tripleMeasure E) S = 2/(n:ℝ) := by
  rw [tripleMeasure,diagonal_mass,singleton_probability E hn,mul_one_div]

theorem triple_paired (hE : IsSteiner E) (hn : 0 < n) :
    ∑ S, pairWeight (tripleMeasure E) S = 6/(n:ℝ)^2 * (1-1/n) := by
  have he (S : Finset (Key n)) (_ : S ∈ univ) :
      pairWeight (tripleMeasure E) S =
        6/(n:ℝ)^2 * (tripleMeasure E S - tripleMeasure E S * flag (S.card = 1)) := by
    by_cases hz : tripleMeasure E S = 0
    · simp [pairWeight,hz]
    rcases triple_weight hE hz with hc | ⟨hc,hm⟩
    · rw [pairWeight,if_neg (by omega),flag_pos hc,mul_one,sub_self,mul_zero]
    · rw [pairWeight,if_pos hc,flag_neg (by omega),mul_zero,sub_zero,hm,sq]
  rw [sum_congr rfl he,← mul_sum,sum_sub_distrib,tripleMeasure,push_total,
    (incidence_poly hE).prob_total hn,push_sum _ _ (fun S => flag (S.card = 1)),
    singleton_probability E hn]

theorem triple_source (hE : IsSteiner E) (hn : 0 < n) :
    RowSource n (probability (incidence E)) (letters univ) 2 6 := by
  have h := triple_law hE hn zero_lt_one
  have hd := triple_diagonal E hn
  have hp := triple_paired hE hn
  refine ⟨by simp,by simp; omega,(incidence_poly hE).prob_nonneg,fun _ hr => triple_law hE hn hr,
    h.nonneg,h.controlled_single hn (by norm_num) (by norm_num) hd,?_,hd⟩
  refine h.controlled_double hn (by norm_num) le_rfl ?_ ?_ ?_
  · intro S hs
    by_cases hz : tripleMeasure E S = 0
    · rw [show push _ _ S = 0 from hz]; positivity
    rcases triple_weight hE hz with hc | ⟨_,hm⟩
    · omega
    · exact hm.le
  · refine hp.le.trans (mul_le_of_le_one_right (by positivity) ?_)
    exact sub_le_self _ (by positivity)
  · unfold tripleMeasure at hp
    rw [hp,mul_sub,mul_one,sub_sub_cancel,mul_one_div,div_div]

end

end NearTransversals.OneBlock
