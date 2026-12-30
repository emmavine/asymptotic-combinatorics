module

public import ArrayPermanents.Extrema.Fibres
public import ArrayPermanents.Extrema.Visits

@[expose] public section

/-! Total off-model mass and the impossibility of one defect in a full diagonal. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] {a : Labels d n G} {w : Weights d n}
  {S : Finset (Cell d n)}

def outside (a : Labels d n G) : Weights d n :=
  fun x => if defect a x = 0 then 0 else 1

def leakage (w : Weights d n) (a : Labels d n G) : ℝ :=
  ∑ x, outside a x * w x

def cost (w : Weights d n) (a : Labels d n G) : ℝ := leakage w a / (n:ℝ)^(d-2)

theorem outside_nonneg (a : Labels d n G) (x : Cell d n) : 0 ≤ outside a x := by
  unfold outside
  split <;> norm_num

theorem leakage_nonneg (hw : Polystochastic w) (a : Labels d n G) : 0 ≤ leakage w a :=
  sum_nonneg fun x _ => mul_nonneg (outside_nonneg _ _) (hw.nonneg x)

theorem cost_nonneg (hw : Polystochastic w) (a : Labels d n G) : 0 ≤ cost w a :=
  div_nonneg (leakage_nonneg hw a) (by positivity)

theorem leakage_eq (w : Weights d n) (a : Labels d n G) :
    leakage w a = ∑ x, if defect a x = 0 then 0 else w x := by
  simp [leakage,outside,ite_mul]

theorem leakage_loss (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (ha : Regular a 1) :
    ∑ x, (1-w x) * model a 1 x = leakage w a := by
  have he (x : Cell d n) :
      (1-w x) * model a 1 x = model a 1 x - w x + outside a x * w x := by
    by_cases h : defect a x = 0 <;> simp [h,model,outside]
  rw [sum_congr rfl fun x _ => he x,sum_add_distrib,sum_sub_distrib,
    (model_valid ha one_pos).mass hd hn,hw.mass hd hn,sub_self,zero_add]
  rfl

theorem eq_of_cost_zero (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : Regular a 1) (hz : cost w a = 0) : w = model a 1 := by
  have he : leakage w a = 0 := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  have he' := (leakage_loss hd hn hw ha).trans he
  funext x
  by_cases hx : defect a x = 0
  · have hh := (sum_eq_zero_iff_of_nonneg
      (fun y _ => mul_nonneg (sub_nonneg.mpr (hw.le_one hd y))
        ((model_valid ha one_pos).nonneg y))).mp he' x (mem_univ _)
    simp [model,hx] at hh ⊢
    exact (sub_eq_zero.mp hh).symm
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (outside_nonneg a y) (hw.nonneg y))).mp he x (mem_univ _)
  simpa [model,outside,hx] using hh

theorem sum_defects (a : Labels d n G) (hs : S ∈ diagonals d n n) :
    ∑ x ∈ S, defect a x = balance a := by
  unfold defect balance
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi := (mem_filter.mp hs).2 i
  have hu : S.image (fun x => x i) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hi,diag_card hs,card_univ,Fintype.card_fin])
  simpa only [hu] using (sum_image (f:=a i) (card_image_iff.mp hi)).symm

theorem no_single (hb : balance a = 0) (hs : S ∈ diagonals d n n)
    {x : Cell d n} (hx : x ∈ S) (hx' : defect a x ≠ 0) :
    ∃ y ∈ S, y ≠ x ∧ defect a y ≠ 0 := by
  by_contra he
  push Not at he
  exact hx' ((sum_eq_single_of_mem x hx (fun y hy h => he y hy h)).symm.trans
    ((sum_defects a hs).trans hb))

end

end ArrayPermanents.Extrema
