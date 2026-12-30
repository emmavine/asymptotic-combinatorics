module

public import PositivePermanents.Blocks.Risk
public import PositivePermanents.Blocks.Statement

@[expose] public section

/-! The array defect law as a sum of independent finite choices. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open PerfectCovers.Rigidity (series mass)

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {d n : ℕ} {a : Labels d n G} {w : Weights d n} {E F : Finset (Coord d n)}

abbrev Trial (d n : ℕ) := Coord d n ⊕ Cell d n

def indices (E : Finset (Coord d n)) : Finset (Trial d n) := E.disjSum (ordinary E)

def letter (w : Weights d n) (a : Labels d n G) (v : Coord d n) : G → ℝ :=
  imageLaw (star v) (toss w) (defect a)

def trial (w : Weights d n) (a : Labels d n G) : Trial d n → G → ℝ
  | .inl v => letter w a v
  | .inr x => imageLaw univ (coin (toss w x)) (outcome (defect a x))

def totalLaw (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n)) : G → ℝ :=
  block (trial w a) (indices E)

theorem letter_sample (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (v : Coord d n) : Sampling univ (letter w a v) :=
  image_sample (star_sample hd hn hw v) _

theorem trial_sample (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) : ∀ i, Sampling univ (trial w a i) := by
  rintro (v|x)
  · exact letter_sample hd hn hw a v
  exact image_sample (coin_sample hd hn hw x) _

theorem total_sample (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (E : Finset (Coord d n)) : Sampling univ (totalLaw w a E) :=
  block_sample (trial_sample hd hn hw a) _

theorem risk_letter (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (v : Coord d n) :
    risk (trial w a (.inl v)) = rate w a v :=
  image_zero (star_sample hd hn hw v) _

theorem risk_cell (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (x : Cell d n) :
    risk (trial w a (.inr x)) = toss w x * outside a x := by
  rw [risk,trial,image_zero (coin_sample hd hn hw x)]
  simp [miss,Fintype.sum_bool,outcome,coin,outside]

theorem total_eq (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (E : Finset (Coord d n)) :
    law w a E = totalLaw w a E (balance a) := by
  rw [law_mass,totalLaw,block]
  apply congrArg (fun f => mass f (balance a))
  funext χ
  rw [joint,indices,prod_disjSum,trialProduct]
  congr 1
  · exact prod_congr rfl fun v _ => (star_factor hd hn hw a v χ).trans
      (image_series _ _ _ _).symm
  refine prod_congr rfl fun x _ => ?_
  rw [trial,image_series]
  simp [transform,coin,outcome,Fintype.sum_bool,Local.drift,monomial,phase_defect]
  ring

theorem total_risk (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (E : Finset (Coord d n)) :
    ∑ i ∈ indices E, risk (trial w a i) ≤ (d+1:ℝ)*cost w a := by
  rw [indices,sum_disjSum,add_mul,one_mul]
  simp only [risk_letter hd hn hw,risk_cell hd hn hw]
  apply add_le_add
  · rw [← rate_total (by omega) (by omega)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun v _ _ => rate_nonneg hw a v)
  rw [cost_sum (by omega) (by omega)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => mul_nonneg (toss_nonneg hw x) (outside_nonneg _ _))

/-- Relabel all classes, retaining the very same exceptional stars. -/
def project (π : G →+ H) (a : Labels d n G) : Labels d n H :=
  fun i t => π (a i t)

theorem project_defect (π : G →+ H) (a : Labels d n G) (x : Cell d n) :
    defect (project π a) x = π (defect a x) := by simp [project,defect]

theorem project_balance (π : G →+ H) (a : Labels d n G) :
    balance (project π a) = π (balance a) := by simp [project,balance]

theorem project_total (π : G →+ H) (w : Weights d n)
    (a : Labels d n G) (E : Finset (Coord d n)) :
    totalLaw w (project π a) E = imageLaw univ (totalLaw w a E) π := by
  apply block_map
  rintro (v|x) χ
  · simp only [trial,letter,image_series,transform,project_defect,
      AddChar.compAddMonoidHom_apply]
  simp [trial,image_series,transform,project_defect,outcome,Fintype.sum_bool]

theorem project_cost (π : G →+ H) (hw : Polystochastic w) (a : Labels d n G) :
    cost w (project π a) ≤ cost w a := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hw.nonneg x)
  by_cases hx : defect a x = 0
  · simp [outside,project_defect,hx]
  rw [outside,outside,if_neg hx]
  split <;> norm_num

theorem project_coeff (π : G →+ H) (hs : Function.Surjective π) {D : ℝ}
    (hc : ∀ χ ≠ (0 : AddChar G ℂ), ∀ i, ‖coeff a χ i‖ ≤ D) :
    ∀ χ ≠ (0 : AddChar H ℂ), ∀ i, ‖coeff (project π a) χ i‖ ≤ D := by
  intro χ hχ i
  have he : χ.compAddMonoidHom π ≠ 0 := by
    intro h
    apply hχ
    apply AddChar.compAddMonoidHom_injective_left π hs
    exact h
  exact hc _ he i

end

end PositivePermanents.Blocks
