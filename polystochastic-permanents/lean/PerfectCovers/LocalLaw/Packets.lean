module

public import PerfectCovers.LocalLaw.Telescope

@[expose] public section

/-! Combining finite exponential approximations for different index sets. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

open Real

variable {ι : Type*} {M η : ℝ} {a b d e : ℂ}

/-- A product and the sum of its increments. -/
structure Packet (a b : ℂ) (M η : ℝ) : Prop where
  size : ‖b‖ ≤ M
  bound : ‖a‖ ≤ exp M
  error : ‖a - Complex.exp b‖ ≤ exp M * (η*M)

theorem Packet.of_increments (S : Finset ι) (f : ι → ℂ) (hS : ∑ i ∈ S, ‖f i‖ ≤ M)
    (hp : 0 ≤ η) (hη : η ≤ 1) (hm : ∀ i ∈ S, ‖f i‖ ≤ η) :
    Packet (∏ i ∈ S, (1+f i)) (∑ i ∈ S, f i) M η where
  size := (norm_sum_le _ _).trans hS
  bound := (majorant (b := fun i => ‖f i‖) (fun i _ => one_le_exp_norm _)).trans
    (exp_le_exp.mpr hS)
  error := prod_small _ _ hS hp hη hm

theorem prod_two (a b c d : ℂ) :
    ‖a*b-c*d‖ ≤ ‖a‖*‖b-d‖+‖a-c‖*‖d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a*d) _).trans_eq ?_
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul]

theorem exp_bound (hb : ‖b‖ ≤ M) : ‖Complex.exp b‖ ≤ exp M :=
  (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr hb)

theorem Packet.combine {N : ℝ} (h : Packet a b M η) (j : Packet d e N η) :
    Packet (a*d) (b+e) (M+N) η where
  size := (norm_add_le _ _).trans (add_le_add h.size j.size)
  bound := by
    rw [norm_mul,exp_add]
    exact mul_le_mul h.bound j.bound (norm_nonneg _) (exp_pos _).le
  error := by
    rw [Complex.exp_add,exp_add]
    refine (prod_two _ _ _ _).trans ?_
    have hp := (norm_nonneg _).trans h.error
    exact (add_le_add (mul_le_mul h.bound j.error (norm_nonneg _) (exp_pos _).le)
      (mul_le_mul h.error (exp_bound j.size) (norm_nonneg _) hp)).trans_eq (by ring)

theorem Packet.relax {N : ℝ} (h : Packet a b M η) (hm : M ≤ N) (hp : 0 ≤ η) :
    Packet a b N η where
  size := h.size.trans hm
  bound := h.bound.trans (exp_le_exp.mpr hm)
  error := h.error.trans (mul_le_mul (exp_le_exp.mpr hm)
    (mul_le_mul_of_nonneg_left hm hp)
    (mul_nonneg hp ((norm_nonneg _).trans h.size)) (exp_pos _).le)

theorem exp_difference (he : ‖e‖ ≤ M) (h : ‖b - e‖ ≤ η) (hs : η ≤ 1) :
    ‖Complex.exp b - Complex.exp e‖ ≤ exp M * (2*η) := by
  have ht : Complex.exp b - Complex.exp e = Complex.exp e * (Complex.exp (b-e) - 1) := by
    rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one]
  rw [ht,norm_mul]
  exact mul_le_mul (exp_bound he)
    ((Complex.norm_exp_sub_one_le (h.trans hs)).trans (by linarith)) (norm_nonneg _) (exp_pos _).le

theorem Packet.compare (h : Packet a b M η) (j : Packet d e M η)
    (he : ‖b - e‖ ≤ η) (hs : η ≤ 1) :
    ‖a-d‖ ≤ exp M * (2*M+2)*η := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp b) _).trans ?_
  refine (add_le_add h.error (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp e) _)).trans ?_
  rw [norm_sub_rev _ d]
  exact (add_le_add le_rfl (add_le_add (exp_difference j.size he hs) j.error)).trans_eq (by ring)

end Local

end

end PerfectCovers
