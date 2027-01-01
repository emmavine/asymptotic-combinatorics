module

public import SpectralFactors.Bias.Marked

@[expose] public section

/-! Cancellation on each side and bounds for the sum at one vertex. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)

lemma torque_split (x : V) :
    f.torque x = (deg f.F x:ℝ)*f.charge x - ∑ y ∈ nbr f.F x, f.charge y := by
  rw [torque]
  simp only [tilt,sum_sub_distrib,sum_const,nsmul_eq_mul,card_nbr f.simpleF]

lemma charge_sum (x : V) :
    0 ≤ (∑ y ∈ nbr f.F x, f.charge y) ∧ (∑ y ∈ nbr f.F x, f.charge y) ≤ tiny R 102*d := by
  refine ⟨sum_nonneg fun y _ => (f.charge_le y).1,?_⟩
  have hh : (∑ y ∈ nbr f.F x, f.charge y) ≤ (∑ y, f.charge y) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => (f.charge_le y).1)
  apply hh.trans
  rw [show (∑ y, f.charge y) = (∑ _y ∈ f.marked, strength R) by
        simp only [charge,← sum_filter,filter_mem_eq_inter,univ_inter],
    sum_const,nsmul_eq_mul]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (strength_le f.scale)).trans f.marked_small

lemma torque_abs (x : V) : |f.torque x| ≤ strength R*deg f.F x := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=nbr f.F x) (fun y _ => f.tilt_abs x y)).trans
  rw [sum_const,nsmul_eq_mul,card_nbr f.simpleF,mul_comm]

lemma torque_high (hx : x ∈ f.marked) :
    |f.torque x - strength R*deg f.F x| ≤ tiny R 102*d := by
  rw [f.torque_split,charge,if_pos hx,mul_comm _ (strength R),sub_right_comm,
    sub_self,zero_sub,abs_neg,abs_of_nonneg (f.charge_sum x).1]
  exact (f.charge_sum x).2

lemma torque_sum (S : Finset V) (hs : S = f.A ∨ S = f.B) :
    ∑ x ∈ S, f.torque x = 0 := by
  let t (x y : V) := if y ∈ nbr f.F x then f.tilt x y else 0
  have he (x : V) (hx : x ∈ S) : f.torque x = ∑ y ∈ S, t x y := by
    have hh : S.filter (· ∈ nbr f.F x) = nbr f.F x := by
      ext y
      exact mem_filter.trans ⟨And.right,fun hy => ⟨f.nbr_side x S hs hx hy,hy⟩⟩
    simp only [t,← sum_filter,hh,torque]
  have ha (x y : V) : t x y = -t y x := by
    unfold t
    by_cases h : x ∈ nbr f.F y
    · rw [if_pos (nbr_symm.mp h),if_pos h]
      exact f.tilt_neg x y
    rw [if_neg (nbr_symm.not.mp h),if_neg h]
    exact neg_zero.symm
  have hh : (∑ x ∈ S, f.torque x) = -(∑ x ∈ S, f.torque x) := by
    rw [sum_congr rfl he, ← sum_neg_distrib]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun y _ => ha y x
  linarith

end Zero.Frame

end

end SpectralFactors
