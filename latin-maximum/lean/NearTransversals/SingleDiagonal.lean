module

public import NearTransversals.SingleCenter
public import NearTransversals.SingleProfiles

@[expose] public section

/-! Filling the inactive slots by the common axis gives the mixed product on the diagonal. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n k j : ℕ} {u : Point n}

theorem profile_slots (r : Fin j → Choice3) (h : ℕ) :
    (slots (singleProfile h r)).card = (∑ t, (chosen (r t)).places.card) + h := by
  rw [slots_card,Fintype.sum_sum_type]
  simp [arity,singleProfile]

theorem spare_slots (r : Fin j → Choice3) (hj : j ≤ k) (hk : 3*k ≤ n) :
    n - (slots (singleProfile (n-3*k) r)).card =
      (∑ t, (3-(chosen (r t)).places.card)) + 3*(k-j) := by
  have he : (∑ t, (3-(chosen (r t)).places.card)) + (∑ t, (chosen (r t)).places.card) = 3*j := by
    rw [← sum_add_distrib]
    have hc (t : Fin j) : 3-(chosen (r t)).places.card + (chosen (r t)).places.card = 3 :=
      Nat.sub_add_cancel (by cases r t <;> simp [chosen])
    simp [hc,mul_comm]
  rw [profile_slots]
  omega

theorem Uniform.spare (h : Uniform u) (r : Choice3) (z : Plane n) :
    missed r (overlap u (repeatPoint z)) =
      overlap u (repeatPoint z) 0 ^ (3-(chosen r).places.card) := by
  cases r with
  | none => simp [chosen]
  | some i => simp [chosen,h.overlap_eq (uniform_repeat z) i 0]

theorem axis_powers (h : Uniform u) (r : Fin j → Choice3) (hj : j ≤ k) (hk : 3*k ≤ n)
    (z : Plane n) :
    overlap u (repeatPoint z) 0 ^ (n-(slots (singleProfile (n-3*k) r)).card) =
      (∏ t, missed (r t) (overlap u (repeatPoint z))) *
        (∏ i, overlap u (repeatPoint z) i)^(k-j) := by
  rw [spare_slots r hj hk,pow_add,pow_mul,h.prod_overlap]
  simp only [h.spare,prod_pow_eq_pow_sum]

theorem profile_product (h : Uniform u) (hz : ZeroMeans u) (hn : 0 < n) (w : Array3 n)
    (lam : ℝ) (r : Fin j → Choice3) (hj : j ≤ k) (hk : 3*k ≤ n) (z : Plane n) :
    rowPoly w u lam (singleProfile (n-3*k) r) z =
      (∏ t, oriented w (scaled u) lam (remainder u (repeatPoint z))
        (overlap u (repeatPoint z)) (r t)) *
        (∏ i, overlap u (repeatPoint z) i)^(k-j) * linear z ^ (n-3*k) := by
  rw [row_product h,axis_powers h r hj hk,Fintype.prod_sum_type]
  simp only [singleProfile,Sum.elim_inl,Sum.elim_inr,Kind.eval_free hn,hz.mean_remainder hn,
    prod_const,card_univ,Fintype.card_fin,oriented,prod_mul_distrib,linear]
  ring

end

end NearTransversals.OneBlock
